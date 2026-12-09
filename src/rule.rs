//! One compiled rule: head binding, a decision trie over the tail's variables, and per-cell
//! summaries for each tail leaf.
use crate::dfa::Table;
use crate::{
    Atom, Caps, Cmp, Code, Error, Event, Mode, Op, Path, Re, Rule, Tail, Test, Value, Why,
};
use crate::{ix, wide};
use alloc::{
    boxed::Box,
    collections::{BTreeMap, VecDeque, btree_map::Entry},
    string::String,
    vec,
    vec::Vec,
};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Rhs {
    Const(Value),
    Var(usize),
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct A {
    path: Path,
    cmp: Cmp,
    rhs: Rhs,
}
#[derive(Clone)]
enum Tc {
    Leaf(usize),
    /// Conjunction (`true`) or disjunction.
    Set(bool, Vec<Tc>),
    Not(Box<Tc>),
}
#[derive(Clone)]
enum Leaf {
    Re(Table),
    Count {
        n: usize,
        test: Test<Code>,
        reset: Test<Code>,
        within: Option<u64>,
    },
}
/// A counter's last reset `seq` and recent `(ts, seq)`; boxed, as most cells have none.
type Ring = (Option<u64>, VecDeque<(u64, u64)>);
#[derive(PartialEq)]
/// Per-cell leaf summary: a union-find node, or a counter's ring.
enum St {
    Node(u32),
    Ring(Box<Ring>),
}
/// A copy keeps each ring's capacity: what it holds, what it is charged and when it grows stay
/// those of the original (a checkpoint continues exactly as the live policy would).
impl Clone for St {
    fn clone(&self) -> Self {
        match self {
            St::Node(k) => St::Node(*k),
            St::Ring(g) => {
                let mut r = VecDeque::with_capacity(g.1.capacity());
                r.extend(g.1.iter().copied());
                St::Ring(Box::new((g.0, r)))
            }
        }
    }
}

/// Decision trie. Level `d` branches on variable `ord[d]`; the else branch covers every value
/// without a branch of its own, all of which have seen the same history. A branch exists only
/// while its summaries differ from the else branch, so the trie holds what the history
/// distinguishes rather than every combination of values.
#[derive(Clone)]
enum Node {
    Cell(Box<[St]>),
    /// Branches by value, and the else branch.
    Br(Box<(BTreeMap<Key, Node>, Node)>),
}
/// A trie key: a value ordered by [`ord`], looked up by `&dyn Kv` without cloning the value.
#[derive(Clone)]
pub struct Key(pub Value);
pub trait Kv {
    fn v(&self) -> &Value;
}
impl Kv for Key {
    fn v(&self) -> &Value {
        &self.0
    }
}
impl Kv for Value {
    fn v(&self) -> &Value {
        self
    }
}
impl<'a> core::borrow::Borrow<dyn Kv + 'a> for Key {
    fn borrow(&self) -> &(dyn Kv + 'a) {
        self
    }
}
impl Ord for dyn Kv + '_ {
    fn cmp(&self, o: &Self) -> core::cmp::Ordering {
        ord(self.v(), o.v())
    }
}
impl PartialOrd for dyn Kv + '_ {
    fn partial_cmp(&self, o: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl PartialEq for dyn Kv + '_ {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o).is_eq()
    }
}
impl Eq for dyn Kv + '_ {}
impl Ord for Key {
    fn cmp(&self, o: &Self) -> core::cmp::Ordering {
        ord(&self.0, &o.0)
    }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, o: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl PartialEq for Key {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o).is_eq()
    }
}
impl Eq for Key {}
#[inline(never)]
/// Heap bytes of a ring's buffer (16 per entry of capacity, and the allocation's header).
fn rbytes(g: &Ring) -> usize {
    match g.1.capacity() {
        0 => 0,
        c => c.saturating_mul(16).saturating_add(16),
    }
}
/// The cells under `n`, and the bytes of their rings' buffers.
fn size(n: &Node) -> (usize, usize) {
    match n {
        Node::Cell(st) => (1, st.iter().map(|s| if let St::Ring(g) = s { rbytes(g) } else { 0 }).sum()),
        Node::Br(b) => b.0.values().map(size).fold(size(&b.1), |(c, r), (d, q)| (c.saturating_add(d), r.saturating_add(q))),
    }
}
fn each(n: &mut Node, f: &mut impl FnMut(&mut [St])) {
    match n {
        Node::Cell(s) => f(s),
        Node::Br(b) => {
            b.0.values_mut().for_each(|c| each(c, f));
            each(&mut b.1, f);
        }
    }
}
/// Identical states and rings (witnesses aside) and shape, once this event's bulk advance
/// (class of atom bits `at.0`, event `at.1`) is applied to the cells it did not visit.
#[inline(never)]
/// Whether `a` and `b` summarize the same history from now on: equal states, and equal ring
/// entries still counting at time `now` (expired ones can never matter again).
fn same(a: &Node, b: &Node, ls: &[Leaf], ufs: &mut [Uf], at: (u64, u64), now: u64) -> bool {
    match (a, b) {
        (Node::Cell(x), Node::Cell(y)) => {
            (x.iter().zip(y).zip(ls.iter().zip(ufs.iter_mut()))).all(|(p, (l, u))| match (p, l) {
                ((St::Node(m), St::Node(n)), Leaf::Re(t)) => {
                    u.now(t, *m, at).0 == u.now(t, *n, at).0
                }
                ((St::Ring(p), St::Ring(q)), Leaf::Count { within, .. }) => {
                    counting(p, *within, now).eq(counting(q, *within, now))
                }
                _ => false,
            })
        }
        (Node::Br(a), Node::Br(b)) => {
            let ((m, e), (k, f)) = (&**a, &**b);
            m.len() == k.len()
                && same(e, f, ls, ufs, at, now)
                && (m.iter().zip(k)).all(|((a, x), (b, y))| a == b && same(x, y, ls, ufs, at, now))
        }
        _ => false,
    }
}

/// Automaton state, and the `seq` of the event that last changed it (the denial witness).
type Ws = (u32, Option<u64>);

/// Union-find over one regular leaf's cells: cells with the same state and witness share a root,
/// so an event that distinguishes none of them advances them all with one step per root.
#[derive(Clone, Default)]
struct Uf {
    parent: Vec<u32>,
    state: Vec<Ws>,
    roots: BTreeMap<Ws, u32>,
    /// Nodes stepped individually this event; they join the roots after the bulk advance.
    pending: Vec<u32>,
    /// Nodes from here on were stepped individually this event.
    mark: u32,
}
impl Uf {
    fn find(&mut self, mut x: u32) -> u32 {
        loop {
            let p = self.parent.get(ix(x)).copied().unwrap_or(x);
            if p == x {
                return x;
            }
            let g = self.parent.get(ix(p)).copied().unwrap_or(p);
            if let Some(s) = self.parent.get_mut(ix(x)) {
                *s = g;
            }
            x = p;
        }
    }
    fn get(&mut self, n: u32) -> Ws {
        let r = self.find(n);
        self.state.get(ix(r)).copied().unwrap_or((0, None))
    }
    fn node(&mut self, s: Ws) -> u32 {
        let r = u32::try_from(self.parent.len()).unwrap_or(u32::MAX);
        self.parent.push(r);
        self.state.push(s);
        r
    }
    fn root(&mut self, s: Ws) -> u32 {
        if let Some(&r) = self.roots.get(&s) {
            return r;
        }
        let r = self.node(s);
        self.roots.insert(s, r);
        r
    }
    /// The state of node `n` once this event (atom bits `at.0`, `seq` `at.1`) is applied.
    fn now(&mut self, t: &Table, n: u32, at: (u64, u64)) -> Ws {
        let s = self.get(n);
        if n >= self.mark {
            s
        } else {
            step(t, s, t.class(at.0), at.1)
        }
    }
    fn detach(&mut self, s: Ws) -> u32 {
        let r = self.node(s);
        self.pending.push(r);
        r
    }
    /// Make `r`, now in state `s`, a root, or merge it into the root already there.
    fn join(&mut self, s: Ws, r: u32) {
        match self.roots.entry(s) {
            Entry::Occupied(to) => {
                if let Some(p) = self.parent.get_mut(ix(r)) {
                    *p = *to.get();
                }
            }
            Entry::Vacant(e) => {
                if let Some(x) = self.state.get_mut(ix(r)) {
                    *x = s;
                }
                e.insert(r);
            }
        }
    }
    /// Advance every root by class `c` of event `seq`, then merge the pending nodes in.
    fn advance(&mut self, tb: &Table, c: usize, seq: u64) {
        if !tb.idle(c) {
            // Roots are ordered by state: skip each state `c` keeps, move the rest. All roots of
            // one moved state merge, as they share its new state and witness.
            let (mut moved, mut at) = (Vec::new(), self.roots.keys().next().map(|k| k.0));
            while let Some(s) = at {
                let next = s.checked_add(1).map(|n| (n, None));
                at = next
                    .and_then(|n| self.roots.range(n..).next())
                    .map(|k| k.0.0);
                let t = tb.step(s, c);
                if t != s {
                    let ks: Vec<Ws> = self
                        .roots
                        .range((s, None)..)
                        .map(|k| *k.0)
                        .take_while(|k| k.0 == s)
                        .collect();
                    moved.extend(
                        ks.iter()
                            .filter_map(|k| self.roots.remove(k))
                            .map(|r| (t, r)),
                    );
                }
            }
            for (t, r) in moved {
                self.join((t, Some(seq)), r);
            }
        }
        for r in core::mem::take(&mut self.pending) {
            let s = self.get(r);
            self.join(s, r);
        }
    }
}

/// One transition; a state change makes this event the witness.
/// Let `b` stand for `a` too (they are [`same`]): raise `b`'s witnesses to `a`'s where later.
/// Each held its state since its own witness, so both have held it since the later one.
/// Merge `a` into `b`, which [`same`] found equal at `now`.
fn lift(a: &Node, b: &mut Node, ls: &[Leaf], ufs: &mut [Uf], at: (u64, u64), now: u64) {
    match (a, b) {
        (Node::Cell(x), Node::Cell(y)) => {
            for ((p, q), (l, u)) in x.iter().zip(y).zip(ls.iter().zip(ufs.iter_mut())) {
                match (p, q, l) {
                    (St::Node(m), St::Node(n), Leaf::Re(t)) => {
                        let ((_, v), (s, w)) = (u.now(t, *m, at), u.now(t, *n, at));
                        if v > w {
                            *n = u.detach((s, v));
                        }
                    }
                    (St::Ring(v), St::Ring(w), Leaf::Count { within, .. }) => {
                        w.0 = w.0.max(v.0);
                        // Their expired entries differ: neither explains an expiry any more.
                        if v.1 != w.1 {
                            w.1.retain(|&(ts, _)| within.is_none_or(|d| now.saturating_sub(ts) <= d));
                        }
                    }
                    _ => {}
                }
            }
        }
        (Node::Br(a), Node::Br(b)) => {
            let ((m, e), (k, f)) = (&**a, &mut **b);
            lift(e, f, ls, ufs, at, now);
            for ((_, x), (_, y)) in m.iter().zip(k.iter_mut()) {
                lift(x, y, ls, ufs, at, now);
            }
        }
        _ => {}
    }
}
fn step(tb: &Table, (s, w): Ws, c: usize, seq: u64) -> Ws {
    let t = tb.step(s, c);
    (t, if t == s { w } else { Some(seq) })
}
/// Record an event at `(ts, seq)` that resets and/or counts, keeping the latest `n` entries still
/// in the window (the only ones that can matter from now on).
fn record(g: &mut Ring, n: usize, within: Option<u64>, reset: bool, hit: bool, (ts, seq): (u64, u64)) {
    let (rs, r) = g;
    if reset {
        r.clear();
        *rs = Some(seq);
    }
    // Make room first, so the buffer never holds more than `n` (and is never grown past it).
    let old = |&(t, _): &(u64, u64)| within.is_some_and(|w| ts.saturating_sub(t) > w);
    while (hit && r.len() >= n) || r.front().is_some_and(old) {
        r.pop_front();
    }
    if hit {
        if r.len() == r.capacity() {
            r.reserve_exact(r.len().max(4).min(n.saturating_sub(r.len())));
        }
        r.push_back((ts, seq));
    }
}
/// The entries still counting at time `now`.
fn counting(g: &Ring, within: Option<u64>, now: u64) -> impl Iterator<Item = &(u64, u64)> + Clone {
    (g.1).iter().filter(move |&&(ts, _)| within.is_none_or(|w| now.saturating_sub(ts) <= w))
}
/// The value at `p`, stepping into objects only; missing fields, steps into anything else, and
/// non-finite numbers (NaN compares equal to everything) are absent.
pub fn field<'a>(rec: &'a Value, p: &[Value]) -> Option<&'a Value> {
    let v = p
        .iter()
        .try_fold(rec, |v, k| v.as_object().ok().and_then(|o| o.get(k)))?;
    match v {
        Value::Undefined => None,
        // Integers of any size are finite; `as_f64` alone would drop those beyond 2^53.
        Value::Number(n) if !n.is_integer() && n.as_f64().is_none() => None,
        _ => Some(v),
    }
}
/// Bytes per trie entry or ring beyond its payload: an estimate of allocator and node overhead.
const ENTRY: usize = 64;
/// `n + g - f`, saturating.
fn c_n_sub(n: usize, g: usize, f: usize) -> usize {
    n.saturating_add(g).saturating_sub(f)
}
/// What an event that steps every cell can free: anything.
const ALL: (usize, usize) = (usize::MAX, usize::MAX);
/// Bytes of a summary's own structures, and per distinct atom (measured with a counting allocator:
/// `junco-oracle/tests/accounting.rs`).
const SUM: usize = 2432;
/// Bytes per cell per regular part (4 union-find nodes of 28 bytes), and per counter (its boxed
/// ring header).
const UF: usize = 112;
const RING: usize = 64;
const ATOM: usize = 864;
/// An estimate of the bytes `v` holds, iteratively (values can nest deeply).
#[inline]
pub fn vsize(v: &Value) -> usize {
    // Scalars directly; containers iteratively.
    fn one(v: &Value) -> usize {
        let extra = match v {
            Value::String(s) => s.len().saturating_add(16),
            Value::Number(regorus::Number::BigInt(x)) => usize::try_from(x.bits() / 8).unwrap_or(usize::MAX),
            _ => 0,
        };
        extra.saturating_add(32)
    }
    if !matches!(v, Value::Array(_) | Value::Set(_) | Value::Object(_)) {
        return one(v);
    }
    let (mut todo, mut b) = (vec![v], 0usize);
    while let Some(v) = todo.pop() {
        b = b.saturating_add(one(v));
        match v {
            Value::Array(a) => todo.extend(a.iter()),
            Value::Set(a) => todo.extend(a.iter()),
            Value::Object(o) => o.iter().for_each(|(k, v)| todo.extend([k, v])),
            _ => {}
        }
    }
    b
}
/// Bytes of the tables of `leaves`: the partly built ones only, or the fully built ones only.
fn tables(leaves: &[Leaf], lazy: bool) -> usize {
    leaves.iter().fold(0usize, |b, l| match l {
        Leaf::Re(t) if t.lazy() == lazy => b.saturating_add(t.bytes()),
        _ => b,
    })
}
/// Bytes of a trie's entries and key values (a value shared by copies counts once per entry).
fn keybytes(n: &Node) -> usize {
    match n {
        Node::Cell(_) => 0,
        Node::Br(b) => b.0.iter().fold(keybytes(&b.1), |s, (k, c)| {
            s.saturating_add(ENTRY).saturating_add(vsize(&k.0)).saturating_add(keybytes(c))
        }),
    }
}
/// Each path's value in `rec` (as `field`), into `out` by path id. Single-key paths (`heads`,
/// sorted) are merged against the record's sorted keys in one pass.
pub fn fields<'a>(
    rec: &'a Value,
    paths: &[Path],
    heads: &[(Value, usize)],
    out: &mut [Option<&'a Value>],
) {
    for (o, p) in out.iter_mut().zip(paths).filter(|(_, p)| p.len() != 1) {
        *o = field(rec, p);
    }
    let Ok(obj) = rec.as_object() else {
        return;
    };
    // Merge join.
    let (mut it, mut hs) = (obj.iter_sorted(), heads.iter());
    let (mut a, mut b) = (it.next(), hs.next());
    while let (Some((key, v)), Some((k, i))) = (a, b) {
        match ord(key, k) {
            core::cmp::Ordering::Less => a = it.next(),
            core::cmp::Ordering::Greater => b = hs.next(),
            core::cmp::Ordering::Equal => {
                if let Some(o) = out.get_mut(*i) {
                    *o = field(v, &[]);
                }
                (a, b) = (it.next(), hs.next());
            }
        }
    }
}
/// Relational comparisons hold only between values of the same kind.
fn cmp(c: Cmp, a: &Value, b: &Value) -> bool {
    !clash(c, a, b) && c.holds(ord(a, b))
}
/// An order comparison across types (`"5" < 9`), or of arrays, sets or objects (whose order
/// would depend on their elements' types): neither true nor false, so never decided.
fn clash(c: Cmp, a: &Value, b: &Value) -> bool {
    let scalar = |v: &Value| matches!(v, Value::Number(_) | Value::String(_) | Value::Bool(_) | Value::Null);
    !matches!(c, Cmp::Eq | Cmp::Ne)
        && (core::mem::discriminant(a) != core::mem::discriminant(b) || !scalar(a))
}
/// `Value` order; short strings compare faster byte by byte than through `memcmp`.
#[inline(always)]
fn ord(a: &Value, b: &Value) -> core::cmp::Ordering {
    match (a, b) {
        (Value::String(a), Value::String(b)) => a.as_bytes().cmp(b.as_bytes()),
        // As `Value::cmp` orders them, without its frame stack.
        (Value::Number(a), Value::Number(b)) => a.cmp(b),
        (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
        _ => a.cmp(b),
    }
}

/// Resolve an atom's variable to its index among the head variables.
fn resolve(a: &Atom, vars: &[String]) -> Result<A, Error> {
    let rhs = match &a.op {
        Op::Const(c) => Rhs::Const(c.clone()),
        Op::Var(x) => Rhs::Var(vars.iter().position(|v| v == x).ok_or(Error::Unbound)?),
    };
    Ok(A {
        path: a.path.clone(),
        cmp: a.cmp,
        rhs,
    })
}

/// How many atoms a tail has (repeats included).
pub fn atoms(t: &Tail) -> usize {
    let mut n = 0usize;
    each_atom(t, &mut |_| n = n.saturating_add(1));
    n
}
/// Visit every atom of a tail.
fn each_atom(t: &Tail, f: &mut impl FnMut(&Atom)) {
    fn test(t: &Test, f: &mut impl FnMut(&Atom)) {
        _ = t.map(&mut |a| {
            f(a);
            Ok::<_, ()>(())
        });
    }
    fn re(r: &Re, f: &mut impl FnMut(&Atom)) {
        match r {
            Re::Test(t) => test(t, f),
            Re::Union(rs) | Re::Inter(rs) | Re::Concat(rs) => rs.iter().for_each(|r| re(r, f)),
            Re::Star(r) | Re::Not(r) => re(r, f),
            Re::Empty | Re::All | Re::Eps => {}
        }
    }
    match t {
        Tail::Re(r) => re(r, f),
        Tail::Count { test: t, reset, .. } => {
            test(t, f);
            test(reset, f);
        }
        Tail::And(ts) | Tail::Or(ts) => ts.iter().for_each(|t| each_atom(t, f)),
        Tail::Not(t) => each_atom(t, f),
    }
}
fn tail<'t>(
    t: &'t Tail,
    f: &mut impl FnMut(&Atom) -> Result<Code, Error>,
    ls: &mut Vec<Leaf>,
    seen: &mut BTreeMap<&'t Tail, usize>,
    caps: Caps,
) -> Result<Tc, Error> {
    // Equal parts share one leaf: their state is the same in every cell.
    if let Some(&i) = seen.get(t) {
        return Ok(Tc::Leaf(i));
    }
    // Refuse before building: a refused rule should not cost what an accepted one may.
    if matches!(t, Tail::Re(_) | Tail::Count { .. }) && ls.len() >= caps.leaves {
        return Err(Error::TooBig);
    }
    let leaf = match t {
        Tail::Re(r) => Leaf::Re(Table::new(r, f, caps.states)?),
        Tail::Count {
            n,
            test,
            reset,
            within,
        } if (1..=caps.count).contains(n) => Leaf::Count {
            n: *n,
            test: test.map(f)?,
            reset: reset.map(f)?,
            within: *within,
        },
        Tail::Count { .. } => return Err(Error::BadCount),
        Tail::And(ts) | Tail::Or(ts) => {
            let ts = ts.iter().map(|t| tail(t, f, ls, seen, caps));
            return Ok(Tc::Set(
                matches!(t, Tail::And(_)),
                ts.collect::<Result<_, _>>()?,
            ));
        }
        Tail::Not(t) => return Ok(Tc::Not(Box::new(tail(t, f, ls, seen, caps)?))),
    };
    ls.push(leaf);
    let i = ls.len().saturating_sub(1);
    seen.insert(t, i);
    Ok(Tc::Leaf(i))
}

/// Three-valued tail evaluation; `wit` collects the latest witness among the leaves consulted.
fn eval(t: &Tc, x: &mut Look, st: &[St]) -> Result<bool, Why> {
    match t {
        Tc::Leaf(i) => match (x.leaves.get(*i), x.ufs.get_mut(*i), st.get(*i)) {
            (Some(Leaf::Re(t)), Some(uf), Some(St::Node(n))) => {
                let (s, w) = uf.get(*n);
                x.wit = x.wit.max(w);
                Ok(t.accepts(s))
            }
            (Some(Leaf::Count { n, within, .. }), _, Some(St::Ring(b))) => {
                let live = counting(b, *within, x.now);
                x.wit = x.wit.max(b.0).max(live.clone().map(|&(_, q)| q).max());
                let c = live.clone().count();
                let Some(g) = x.grace.filter(|_| within.is_some()) else {
                    return Ok(c >= *n);
                };
                // As if event `g` still counted: it does here if this ring holds it expired. It
                // cannot if a reset followed it; otherwise only an answer it cannot change is known.
                if b.1.iter().any(|&(_, q)| q == g) {
                    Ok(c.saturating_add(usize::from(!live.clone().any(|&(_, q)| q == g))) >= *n)
                } else if b.0.is_some_and(|r| r > g) || c >= *n || c.saturating_add(1) < *n {
                    Ok(c >= *n)
                } else {
                    Err(Why::Internal)
                }
            }
            _ => Err(Why::Internal),
        },
        Tc::Set(and, ts) => {
            let mut unknown = None;
            for t in ts {
                match eval(t, x, st) {
                    Ok(b) if b != *and => return Ok(b),
                    Err(w) => unknown = Some(w),
                    _ => {}
                }
            }
            unknown.map_or(Ok(*and), Err)
        }
        Tc::Not(t) => eval(t, x, st).map(|b| !b),
    }
}
struct Look<'a> {
    leaves: &'a [Leaf],
    ufs: &'a mut [Uf],
    now: u64,
    wit: Option<u64>,
    /// An expired event (by seq) to evaluate as if it still counted, in every windowed counter.
    grace: Option<u64>,
}

/// Class (regular leaf) or test/reset bits (counter) of a leaf under atom bits `b`.
fn class(l: &Leaf, b: u64) -> usize {
    match l {
        Leaf::Re(t) => t.class(b),
        Leaf::Count { test, reset, .. } => {
            usize::from(test.eval(b)) | usize::from(reset.eval(b)) << 1
        }
    }
}

/// A shape's key (atom bits and per-level sets) and what it derives: bits, diff, blk, c0.
type Shape = (Vec<u64>, Vec<u64>, Vec<u32>, Vec<usize>, Vec<usize>);
/// One event as seen by one rule (scratch, reused across events). A projection says, per trie
/// level, which of the event's values for that level's variable a binding equals (digit `j + 1`
/// for `vals[d][j]`), or none (digit 0); projections are numbered in mixed radix, level 0 most
/// significant.
#[derive(Clone, Default)]
struct Ev {
    /// Whether some atom compares the event across types.
    clash: bool,
    /// Per level, the distinct values the event compares its variable against, as field ids.
    vals: Vec<Vec<usize>>,
    /// Per level and value: atoms true for a binding equal to it.
    set: Vec<Vec<u64>>,
    /// Per level, how many projections share each prefix ending there (`blk[levels]` is 1).
    blk: Vec<usize>,
    /// Per projection, its atom bits; per prefix of projections, how many move some leaf
    /// differently from projection 0 (which is advanced in bulk), counting all when a counter
    /// moves under projection 0.
    bits: Vec<u64>,
    diff: Vec<u32>,
    tmp: Vec<u64>,
    /// Shapes seen lately (atom bits and per-level sets) and what they derive: bits, diff, blk, c0.
    key: Vec<u64>,
    memo: Vec<Shape>,
    next: usize,
    /// The event's `ts` and `seq`; each leaf's class under projection 0.
    at: (u64, u64),
    c0: Vec<usize>,
}
impl Ev {
    /// Whether some projection extending prefix `p` (of `d` levels) differs from projection 0.
    fn live(&self, d: usize, p: usize) -> bool {
        let b = self.blk.get(d).copied().unwrap_or(1);
        let at = |i: usize| self.diff.get(i).copied().unwrap_or(0);
        at(p.saturating_add(1).saturating_mul(b)) > at(p.saturating_mul(b))
    }
    fn radix(&self, d: usize) -> usize {
        self.vals.get(d).map_or(1, |v| v.len().saturating_add(1))
    }
}

/// A rule's head: it binds the variables from the candidate event; `sum` is its tail's summary.
#[derive(Clone)]
pub struct Head {
    pub mode: Mode,
    atoms: Vec<A>,
    vars: usize,
    pub sum: usize,
}
impl Head {
    /// The head, and its variables in binding order. The first occurrence of a variable must be
    /// an `Eq` atom, which binds it.
    pub fn new(r: &Rule) -> Result<(Self, Vec<String>), Error> {
        let mut finite = true;
        let mut look = |a: &Atom| finite &= !matches!(&a.op, Op::Const(c) if field(c, &[]).is_none());
        r.head.iter().for_each(&mut look);
        each_atom(&r.tail, &mut look);
        if !finite {
            return Err(Error::NonFinite);
        }
        let mut vars: Vec<String> = Vec::new();
        for a in &r.head {
            if let Op::Var(x) = &a.op
                && !vars.contains(x)
            {
                if a.cmp != Cmp::Eq {
                    return Err(Error::Unbound);
                }
                vars.push(x.clone());
            }
        }
        let atoms = (r.head.iter().map(|a| resolve(a, &vars))).collect::<Result<_, _>>()?;
        let h = Self {
            mode: r.mode,
            atoms,
            vars: vars.len(),
            sum: 0,
        };
        Ok((h, vars))
    }
    /// The variables' values, if `rec` matches the head.
    pub fn bind<'a>(&self, rec: &'a Value) -> Result<Option<Vec<Option<&'a Value>>>, Why> {
        let (mut bound, mut unsure): (Vec<Option<&Value>>, _) = (vec![None; self.vars], false);
        for a in &self.atoms {
            // An undecided atom (ordering across types) cannot exclude the rule; unless another
            // atom does, the verdict is uncertified.
            let mut known = |v: &Value, w: &Value| {
                let c = clash(a.cmp, v, w);
                unsure |= c;
                c || cmp(a.cmp, v, w)
            };
            let ok = field(rec, &a.path).is_some_and(|v| match &a.rhs {
                Rhs::Const(c) => known(v, c),
                Rhs::Var(x) => match bound.get_mut(*x) {
                    Some(Some(b)) => known(v, b),
                    Some(s) => {
                        *s = Some(v);
                        true
                    }
                    None => false,
                },
            });
            if !ok {
                return Ok(None);
            }
        }
        if unsure {
            Err(Why::Type)
        } else {
            Ok(Some(bound))
        }
    }
}

#[derive(Clone)]
pub struct Compiled {
    atoms: Vec<A>,
    /// Per level, the mask of its variable atoms.
    lmask: Vec<u64>,
    /// Per atom, its signature code. Per path with `Eq`/`Ne` constants `(field id, offset,
    /// index of each constant, value when none matches)`; order constants `(bit, field id, cmp, value)`; `Ne` variable
    /// atoms `(bit, field id)`; per level, its variable atoms `(bit, field id, is Eq)`.
    codes: Vec<Code>,
    groups: Vec<(usize, u8, BTreeMap<Key, u64>, u64)>,
    rels: Vec<(u64, usize, Cmp, Value)>,
    nes: Vec<(u64, usize)>,
    lv: Vec<Vec<(u64, usize, bool)>>,
    ev: Option<Box<Ev>>,
    /// The variable of each trie level.
    ord: Vec<usize>,
    /// Upper bound on how many cells one event can split a cell into.
    fan: usize,
    /// Whether some table is partly explored.
    lazy: bool,
    tail: Tc,
    leaves: Vec<Leaf>,
    ufs: Vec<Uf>,
    root: Node,
    n: usize,
    /// Cells right after the last [`Self::compact`], and when one of the ring entries it kept
    /// stops counting: compacting again before either changes is futile.
    packed: usize,
    due: u64,
    /// Whether the union-finds hold no stale roots: rebuilt since the last commit.
    fresh: bool,
    /// Bytes per cell besides its rings' buffers (its states, union-find nodes, ring headers,
    /// trie entries); the bytes of key values inserted (recounted at [`Self::compact`]), and that
    /// count after it.
    cell: usize,
    /// Bytes of the cells' ring buffers, by their capacity (kept exact as rings change).
    rb: usize,
    /// Distinct counters, and bytes of a ring's buffer at most (capacity `n`), summed over them.
    counters: usize,
    rfull: usize,
    kb: usize,
    kpacked: usize,
    /// Bytes fixed once loaded (fully built tables, the summary's own structures), and of the
    /// partly built tables as of
    /// the last [`Self::fits`] (only it grows or shrinks them).
    tb: usize,
    lb: usize,
}

impl Compiled {
    /// The summary of `tail`, whose variables `vars` the head binds.
    pub fn new(
        t: &Tail,
        vars: &[String],
        caps: Caps,
        paths: &mut Vec<Path>,
    ) -> Result<Self, Error> {
        // Distinct atoms in first-seen order, and their index (rules may have many constants).
        let (mut atoms, mut index): (Vec<A>, BTreeMap<A, usize>) = (Vec::new(), BTreeMap::new());
        // Per variable, its `Eq` and other occurrences in the tail.
        let mut occ = vec![(0usize, 0usize); vars.len()];
        let mut err = None;
        each_atom(t, &mut |a: &Atom| {
            if matches!(a.op, Op::Var(_)) && !matches!(a.cmp, Cmp::Eq | Cmp::Ne) {
                err = Some(Error::VarRelational);
            }
            match resolve(a, vars) {
                Ok(a) => {
                    if let Rhs::Var(x) = &a.rhs
                        && let Some(o) = occ.get_mut(*x)
                    {
                        let o = if a.cmp == Cmp::Eq { &mut o.0 } else { &mut o.1 };
                        *o = o.saturating_add(1);
                    }
                    index.entry(a).or_insert_with_key(|a| {
                        atoms.push(a.clone());
                        atoms.len().saturating_sub(1)
                    });
                }
                Err(e) => err = Some(e),
            }
        });
        if let Some(e) = err {
            return Err(e);
        }
        let pid: Vec<usize> = atoms
            .iter()
            .map(|a| crate::intern(paths, a.path.clone()))
            .collect();
        // Signature layout: per path, one field for which of its `Eq`/`Ne` constants the value is
        // (0: none); one bit per other atom.
        // Signature layout: per path, one field for which of its `Eq`/`Ne` constants the value is
        // (1..=k; 0 when absent, and when none matches unless `Ne` needs `k + 1` for that); one
        // bit per other atom.
        let konst = |a: &A| matches!((&a.rhs, a.cmp), (Rhs::Const(_), Cmp::Eq | Cmp::Ne));
        let (mut codes, mut groups, mut off) = (
            Vec::new(),
            Vec::<(usize, u8, BTreeMap<Key, u64>, u64)>::new(),
            0u32,
        );
        for (a, &p) in atoms.iter().zip(&pid) {
            let code = match &a.rhs {
                Rhs::Const(c) if konst(a) => {
                    if !groups.iter().any(|g| g.0 == p) {
                        let (mut m, mut ne) = (BTreeMap::new(), false);
                        for b in atoms
                            .iter()
                            .zip(&pid)
                            .filter(|b| *b.1 == p && konst(b.0))
                            .map(|b| b.0)
                        {
                            if let Rhs::Const(c) = &b.rhs {
                                let k = wide(m.len()).saturating_add(1);
                                m.entry(Key(c.clone())).or_insert(k);
                                ne |= b.cmp == Cmp::Ne;
                            }
                        }
                        let none = if ne {
                            wide(m.len()).saturating_add(1)
                        } else {
                            0
                        };
                        let w = 64u32.saturating_sub(none.max(wide(m.len())).leading_zeros());
                        groups.push((p, u8::try_from(off).unwrap_or(u8::MAX), m, none));
                        off = off.saturating_add(w);
                    }
                    let g = groups.iter().find(|g| g.0 == p);
                    let v = g.and_then(|g| g.2.get::<dyn Kv>(c)).copied().unwrap_or(0);
                    let w = g.map_or(0, |g| {
                        64u32.saturating_sub(g.3.max(wide(g.2.len())).leading_zeros())
                    });
                    Code {
                        off: g.map_or(0, |g| g.1),
                        // Both fit once `off <= 64` and `atoms.len() <= u16::MAX`, checked below.
                        w: u8::try_from(w).unwrap_or(u8::MAX),
                        v: u16::try_from(v).unwrap_or(u16::MAX),
                        ne: a.cmp == Cmp::Ne,
                    }
                }
                _ => {
                    let o = off;
                    off = off.saturating_add(1);
                    Code {
                        off: u8::try_from(o).unwrap_or(u8::MAX),
                        w: 1,
                        v: 1,
                        ne: false,
                    }
                }
            };
            codes.push(code);
        }
        if off > 64 || atoms.len() > usize::from(u16::MAX) {
            return Err(Error::TooManyAtoms);
        }
        let mut intern = |a: &Atom| {
            let a = resolve(a, vars)?;
            let i = index.get(&a);
            i.and_then(|&i| codes.get(i)).copied().ok_or(Error::TooBig)
        };
        let mut leaves = Vec::new();
        let tail = tail(t, &mut intern, &mut leaves, &mut BTreeMap::new(), caps)?;
        // Trie levels: the tail's variables, most `Eq` occurrences first. A variable shared by
        // several tests splits the cells before those that only one test names.
        let mut ord: Vec<usize> = (0..vars.len())
            .filter(|&x| occ.get(x).is_some_and(|o| o.0.saturating_add(o.1) > 0))
            .collect();
        ord.sort_by_key(|&x| occ.get(x).map(|&(e, n)| (usize::MAX.saturating_sub(e), n)));
        let level = |x: &usize| ord.iter().position(|y| y == x);
        let vat: Vec<_> = (atoms.iter().enumerate())
            .filter_map(|(i, a)| match &a.rhs {
                Rhs::Var(x) => level(x).map(|l| (i, l)),
                Rhs::Const(_) => None,
            })
            .collect();
        let fan = (0..ord.len()).fold(1usize, |p, l| {
            let mut paths: Vec<&Path> = Vec::new();
            for (i, _) in vat.iter().filter(|v| v.1 == l) {
                if let Some(a) = atoms.get(*i) {
                    crate::intern(&mut paths, &a.path);
                }
            }
            p.saturating_mul(paths.len().saturating_add(1))
        });
        // Every event is examined under up to `fan` projections: work per event, like leaves.
        if fan > caps.leaves.saturating_mul(4) {
            return Err(Error::TooBig);
        }
        let at = |i: usize| {
            let bit = codes.get(i).map_or(0, |c| 1u64 << c.off);
            (bit, pid.get(i).copied().unwrap_or(0))
        };
        let (mut rels, mut nes, mut lv) = (Vec::new(), Vec::new(), vec![Vec::new(); ord.len()]);
        for (i, a) in atoms.iter().enumerate() {
            let (bit, p) = at(i);
            match &a.rhs {
                Rhs::Const(_) if matches!(a.cmp, Cmp::Eq | Cmp::Ne) => {}
                Rhs::Const(c) => rels.push((bit, p, a.cmp, c.clone())),
                Rhs::Var(x) => {
                    if a.cmp == Cmp::Ne {
                        nes.push((bit, p));
                    }
                    if let Some(l) = level(x).and_then(|l| lv.get_mut(l)) {
                        l.push((bit, p, a.cmp == Cmp::Eq));
                    }
                }
            }
        }
        let lmask = (0..ord.len())
            .map(|l| {
                vat.iter()
                    .filter(|v| v.1 == l)
                    .fold(0u64, |m, &(i, _)| m | at(i).0)
            })
            .collect();
        let mut ufs: Vec<Uf> = leaves.iter().map(|_| Uf::default()).collect();
        let st = (leaves.iter().zip(&mut ufs))
            .map(|(l, u)| match l {
                Leaf::Re(_) => St::Node(u.root((0, None))),
                Leaf::Count { .. } => St::Ring(Box::default()),
            })
            .collect();
        // Per cell: its states, each regular part's union-find nodes (at most
        // 4: `rebuild` caps them at 2n + 64, and their vectors at twice that), and each counter's
        // ring header; the rings' buffers are counted as they grow (`rb`).
        let sts = leaves.len().saturating_mul(core::mem::size_of::<St>()).saturating_add(16);
        let (mut cell, mut counters, mut rfull) = (sts, 0usize, 0usize);
        for l in &leaves {
            cell = cell.saturating_add(match l {
                Leaf::Count { n, .. } => {
                    counters = counters.saturating_add(1);
                    rfull = rfull.saturating_add(n.saturating_mul(16).saturating_add(16));
                    RING
                }
                Leaf::Re(_) => UF,
            });
        }
        // The summary's own structures (codes, groups, scratch), measured per atom.
        // The scratch remembers 4 event shapes: projections (at most `fan`) by bits, diff and key,
        // plus levels and leaves.
        let shape = fan.saturating_mul(28).saturating_add(ord.len().saturating_mul(16)).saturating_add(leaves.len().saturating_mul(8));
        let memo = shape.saturating_add(5 * 32).saturating_mul(4);
        let own = SUM.saturating_add(atoms.len().saturating_mul(ATOM)).saturating_add(memo);
        let (tb, lb) = (tables(&leaves, false).saturating_add(own), tables(&leaves, true));
        let root = ord.iter().fold(Node::Cell(st), |n, _| {
            Node::Br(Box::new((BTreeMap::new(), n)))
        });
        Ok(Self {
            atoms,
            codes,
            lmask,
            groups,
            rels,
            nes,
            lv,
            ev: None,
            ord,
            fan,
            lazy: leaves.iter().any(|l| matches!(l, Leaf::Re(t) if t.lazy())),
            tail,
            leaves,
            ufs,
            root,
            n: 1,
            packed: 0,
            due: u64::MAX,
            fresh: false,
            cell,
            rb: 0,
            counters,
            rfull,
            kb: 0,
            kpacked: 0,
            tb,
            lb,
        })
    }

    fn prep(&self, x: &mut Ev, fs: &[Option<&Value>]) {
        let g = |p: usize| fs.get(p).copied().flatten();
        let mut b0 = 0;
        x.clash = false;
        for (p, off, m, none) in &self.groups {
            if let Some(v) = g(*p) {
                b0 |= m.get::<dyn Kv>(v).copied().unwrap_or(*none) << off;
            }
        }
        for (bit, p, c, k) in &self.rels {
            if let Some(v) = g(*p) {
                x.clash |= clash(*c, v, k);
                b0 |= if cmp(*c, v, k) { *bit } else { 0 };
            }
        }
        for &(bit, p) in &self.nes {
            if g(p).is_some() {
                b0 |= bit;
            }
        }
        // Inert: no projection can move any leaf differently from projection 0 (checked over every
        // setting of the level bits, a superset of the projections), and no counter moves. Every
        // key then moves alike: projection 0 alone, and no walk.
        let m = self.lmask.iter().fold(0u64, |a, &b| a | b);
        if !self.lazy && m.count_ones() <= 6 {
            let base = b0 & !m;
            let inert = self.leaves.iter().all(|l| {
                let c = class(l, b0);
                let mut t = 0u64;
                !(matches!(l, Leaf::Count { .. }) && c != 0)
                    && loop {
                        if class(l, base | t) != c {
                            break false;
                        }
                        t = t.wrapping_sub(m) & m;
                        if t == 0 {
                            break true;
                        }
                    }
            });
            if inert {
                x.vals.iter_mut().for_each(Vec::clear);
                x.blk.clear();
                x.blk.push(1);
                x.bits.clear();
                x.bits.push(b0);
                x.c0.clear();
                x.c0.extend(self.leaves.iter().map(|l| class(l, b0)));
                x.diff.clear();
                x.diff.extend([0, 0]);
                return;
            }
        }
        let levels = self.ord.len();
        x.vals.resize_with(levels, Vec::new);
        x.set.resize_with(levels, Vec::new);
        for ((vs, st), ats) in x.vals.iter_mut().zip(&mut x.set).zip(&self.lv) {
            vs.clear();
            st.clear();
            for &(_, p, _) in ats {
                let Some(v) = g(p) else { continue };
                // Values read from the same path are equal without comparing them.
                let same = |q: usize| q == p || g(q).is_some_and(|w| cmp(Cmp::Eq, w, v));
                if !vs.iter().any(|&q| same(q)) {
                    vs.push(p);
                    let on = ats
                        .iter()
                        .filter(|&&(_, q, eq)| g(q).is_some() && same(q) == eq);
                    st.push(on.fold(0, |m, &(bit, ..)| m | bit));
                }
            }
        }
        // Everything below depends only on the event's shape: reuse it when seen lately.
        x.key.clear();
        x.key.push(b0);
        for st in &x.set {
            x.key.push(u64::try_from(st.len()).unwrap_or(u64::MAX));
            x.key.extend(st);
        }
        if let Some(i) = x.memo.iter().position(|m| m.0 == x.key) {
            if let Some((_, b, d, k, c)) = x.memo.get(i) {
                x.bits.clone_from(b);
                x.diff.clone_from(d);
                x.blk.clone_from(k);
                x.c0.clone_from(c);
            }
            return;
        }
        x.blk.clear();
        x.blk.resize(levels.saturating_add(1), 1);
        for d in (0..levels).rev() {
            let r = x.vals.get(d).map_or(1, |v| v.len().saturating_add(1));
            let below = x.blk.get(d.saturating_add(1)).copied().unwrap_or(1);
            if let Some(b) = x.blk.get_mut(d) {
                *b = below.saturating_mul(r);
            }
        }
        // Projection bits, level by level (level 0 most significant): no division needed.
        x.bits.clear();
        x.bits.push(b0);
        for (st, &m) in x.set.iter().zip(&self.lmask) {
            // Entry `i` becomes entries `i * r ..= i * r + st.len()`.
            if st.is_empty() {
                continue;
            }
            x.tmp.clear();
            for &b in &x.bits {
                x.tmp.push(b);
                x.tmp.extend(st.iter().map(|&t| (b & !m) | t));
            }
            core::mem::swap(&mut x.bits, &mut x.tmp);
        }
        let all =
            (self.leaves.iter()).any(|l| matches!(l, Leaf::Count { .. }) && class(l, b0) != 0);
        x.c0.clear();
        x.c0.extend(self.leaves.iter().map(|l| class(l, b0)));
        x.diff.clear();
        x.diff.push(0);
        let mut k = 0u32;
        for &b in &x.bits {
            // Equal bits move every leaf alike: no class lookups.
            let moved = all || (b != b0 && self.leaves.iter().zip(&x.c0).any(|(l, &c)| class(l, b) != c));
            k = k.saturating_add(u32::from(moved));
            x.diff.push(k);
        }
        let m = (x.key.clone(), x.bits.clone(), x.diff.clone(), x.blk.clone(), x.c0.clone());
        if x.memo.len() < 4 {
            x.memo.push(m);
        } else if let Some(o) = x.memo.get_mut(x.next % 4) {
            *o = m;
        }
        x.next = x.next.wrapping_add(1);
    }

    /// The `(path, value)` equalities of which an event must satisfy one to affect this rule, if
    /// the rule ignores every event that satisfies none.
    pub fn wake(&self) -> Option<Vec<(&Path, &Value)>> {
        let eqs = self
            .atoms
            .iter()
            .enumerate()
            .filter_map(|(i, a)| match &a.rhs {
                Rhs::Const(c) if a.cmp == Cmp::Eq => Some((i, (&a.path, c))),
                _ => None,
            });
        let w: Vec<Code> = eqs
            .clone()
            .filter_map(|(i, _)| self.codes.get(i).copied())
            .collect();
        let f = |c: &Code| w.contains(c);
        let quiet = self.leaves.iter().all(|l| match l {
            Leaf::Re(t) => t.quiet(&f),
            Leaf::Count { test, reset, .. } => test.falsy(&f) && reset.falsy(&f),
        });
        (!w.is_empty() && quiet).then(|| eqs.map(|(_, e)| e).collect())
    }

    pub fn len(&self) -> usize {
        self.n
    }
    /// Bytes this summary holds (an upper estimate): cells, key values and tables.
    pub fn bytes(&self) -> usize {
        let t = self.tb.saturating_add(self.lb);
        self.n.saturating_mul(self.cell).saturating_add(self.rb).saturating_add(self.kb).saturating_add(t)
    }
    #[cfg(test)]
    pub fn leaves(&self) -> usize {
        self.leaves.len()
    }

    /// Prepare the event for [`Self::commit`]; why committing it would not be exact, if so.
    /// Whether `e` fits within `cap` cells. `Some`: only a copy compacted at `e.ts` and with `e`
    /// committed fits; it replaces this summary if every rule fits, so a refused commit changes
    /// nothing a later decision can see (compaction at `e.ts` forgets what earlier times need).
    /// The tables' own growth and pruning here keep their meaning and are kept either way.
    pub fn fits(
        &mut self,
        e: &crate::Event,
        fs: &[Option<&Value>],
        cap: usize,
        room: usize,
    ) -> Result<(Option<Box<Self>>, usize), Why> {
        let mut x = self.ev.take().unwrap_or_default();
        self.prep(&mut x, fs);
        // Explore the transitions this event takes from every held state of a partial table.
        let mut full = false;
        let n = if self.lazy { self.leaves.len() } else { 0 };
        for i in 0..n {
            let mut retried = false;
            while let (Some(Leaf::Re(t)), Some(u)) = (self.leaves.get_mut(i), self.ufs.get(i))
                && t.lazy()
            {
                let ok = x.bits.iter().all(|&b| {
                    let c = t.class(b);
                    u.roots.keys().all(|&(s, _)| t.fill(s, c).is_ok())
                });
                if ok || retried || !self.forget(i) {
                    full |= !ok;
                    break;
                }
                retried = true;
            }
        }
        if self.lazy {
            self.lb = tables(&self.leaves, true);
        }
        let r = if x.clash {
            Err(Why::Type)
        } else if full {
            Err(Why::States)
        } else {
            let grow = |c: &mut Self| {
                let root = core::mem::replace(&mut c.root, Node::Cell(Box::default()));
                let g = if x.live(0, 0) { c.growth(&x, fs, &root, 0, 0) } else { (0, 0, (0, 0)) };
                c.root = root;
                g
            };
            // Fast path: no event can split a cell into more than `fan`; a new cell brings its own
            // bytes, rings of at most `n` entries and at most one new key, a value of this event;
            // each entry is copied at most `fan - 1` times; and a hit grows a ring's buffer by at
            // most its size, or to 4 entries.
            let fan = x.bits.len().min(self.fan);
            let most = self.n.saturating_mul(fan.saturating_sub(1));
            let rings = self.rb.saturating_add(self.n.saturating_mul(self.counters).saturating_mul(80));
            let per = || {
                let mut vmax = 0;
                for l in &x.vals {
                    for &q in l {
                        if let Some(Some(v)) = fs.get(q) {
                            vmax = vmax.max(vsize(v));
                        }
                    }
                }
                self.cell.saturating_add(ENTRY).saturating_add(vmax)
            };
            if self.n.saturating_add(most) <= cap {
                let copies = self.kb.saturating_mul(fan.saturating_sub(1));
                let new = if most == 0 { 0 } else { most.saturating_mul(per().saturating_add(self.rfull)).saturating_add(copies) };
                let b = self.bytes().saturating_add(rings).saturating_add(new);
                if b <= room {
                    self.ev = Some(x);
                    return Ok((None, b));
                }
            }
            type Grow = (usize, usize, (usize, usize));
            let want = |c: &Self, (g, r, _): Grow| c.bytes().saturating_add(g.saturating_mul(c.cell)).saturating_add(r);
            let mut g = grow(self);
            let fit = |c: &Self, g: Grow| c.n.saturating_add(g.0) <= cap && want(c, g) <= room;
            // A refused commit still moves the policy's clock to `e.ts`, so compacting at `e.ts`
            // keeps every answer that can still be asked: safe in place, committed or not.
            if !fit(self, g) && (self.n > self.packed || e.ts >= self.due || self.kb > self.kpacked) {
                self.compact(e.ts);
                g = grow(self);
            }
            let free = g.2;
            let why = |c: &Self, g: Grow| if c.n.saturating_add(g.0) > cap { Why::KeyCap } else { Why::Memory };
            if fit(self, g) {
                Ok((None, want(self, g)))
            } else if c_n_sub(self.n, g.0, free.0) > cap || want(self, g).saturating_sub(free.1) > room {
                // Not even freeing all it can would make room.
                Err(why(self, g))
            } else if self.bytes().saturating_add(want(self, g)) > room {
                // The copy that would tell needs room beside this summary.
                Err(Why::Memory)
            } else {
                // Try it: the event itself can retire keys.
                let mut t = Box::new(self.clone());
                t.ev = Some(x.clone());
                t.commit(e, fs);
                t.compact(e.ts);
                let b = t.bytes();
                let none = (0, 0, (0, 0));
                if fit(&t, none) && self.bytes().saturating_add(b) <= room { Ok((Some(t), b)) } else { Err(why(&t, none)) }
            }
        };
        self.ev = Some(x);
        r
    }

    /// Commit `e`, whose fields by id are `fs`, as just prepared by [`Self::fits`].
    pub fn commit(&mut self, e: &Event, fs: &[Option<&Value>]) {
        let mut x = self.ev.take().unwrap_or_default();
        x.at = (e.ts, e.seq);
        self.fresh = false;
        let live = x.live(0, 0);
        let mut root = core::mem::replace(&mut self.root, Node::Cell(Box::default()));
        for u in &mut self.ufs {
            u.mark = u32::try_from(u.parent.len()).unwrap_or(u32::MAX);
        }
        if live {
            self.walk(&x, fs, &mut root, 0, 0);
        }
        let b0 = x.bits.first().copied().unwrap_or(0);
        for (l, u) in self.leaves.iter().zip(&mut self.ufs) {
            if let Leaf::Re(t) = l {
                u.advance(t, t.class(b0), e.seq);
            }
        }
        self.root = root;
        // Entries this event added may stop counting before those compaction last saw.
        for l in &self.leaves {
            if let Leaf::Count { within: Some(w), .. } = l {
                self.due = self.due.min(e.ts.saturating_add(*w).saturating_add(1));
            }
        }
        self.ev = Some(x);
        if self
            .ufs
            .iter()
            .any(|u| u.parent.len() > self.n.saturating_mul(2).saturating_add(64))
        {
            self.rebuild();
        }
    }

    /// Fresh union-finds holding only the states cells are in (between commits).
    fn rebuild(&mut self) {
        let mut fresh: Vec<Uf> = self.leaves.iter().map(|_| Uf::default()).collect();
        let ufs = &mut self.ufs;
        each(&mut self.root, &mut |st| {
            for ((s, u), f) in st.iter_mut().zip(ufs.iter_mut()).zip(fresh.iter_mut()) {
                if let St::Node(k) = s {
                    *k = f.root(u.get(*k));
                }
            }
        });
        self.ufs = fresh;
        self.fresh = true;
    }

    /// Drop the states of leaf `i`'s table that no cell holds, after dropping stale roots (at most
    /// once between commits); whether either changed anything. Between commits.
    fn forget(&mut self, i: usize) -> bool {
        let rebuilt = !self.fresh;
        if rebuilt {
            self.rebuild();
        }
        let (Some(Leaf::Re(t)), Some(u)) = (self.leaves.get_mut(i), self.ufs.get_mut(i)) else {
            return rebuilt;
        };
        let mut held: Vec<u32> = core::iter::once(0).chain(u.roots.keys().map(|k| k.0)).collect();
        held.dedup();
        let Some(map) = t.retain(&held) else {
            return rebuilt;
        };
        let to = |s: u32| map.get(&s).copied().unwrap_or(s);
        for s in &mut u.state {
            s.0 = to(s.0);
        }
        u.roots = core::mem::take(&mut u.roots)
            .into_iter()
            .map(|((s, w), r)| ((to(s), w), r))
            .collect();
        true
    }

    /// Drop every branch identical to its else branch (between commits). O(cells).
    fn compact(&mut self, now: u64) {
        fn prune(n: &mut Node, ls: &[Leaf], ufs: &mut [Uf], now: u64) {
            if let Node::Br(b) = n {
                let (m, e) = &mut **b;
                prune(e, ls, ufs, now);
                m.retain(|_, c| {
                    prune(c, ls, ufs, now);
                    // Fresh union-finds have no pending advance (`mark` 0): `at` is unused.
                    let drop = same(c, e, ls, ufs, (0, 0), now);
                    if drop {
                        lift(c, e, ls, ufs, (0, 0), now);
                    }
                    !drop
                });
            }
        }
        self.rebuild();
        prune(&mut self.root, &self.leaves, &mut self.ufs, now);
        // `lift` may detach witness-raised nodes: settle them now, not after the next advance.
        for u in &mut self.ufs {
            for r in core::mem::take(&mut u.pending) {
                let s = u.get(r);
                u.join(s, r);
            }
        }
        (self.n, self.rb) = size(&self.root);
        self.packed = self.n;
        self.kb = keybytes(&self.root);
        self.kpacked = self.kb;
        let (ls, mut due) = (&self.leaves, u64::MAX);
        each(&mut self.root, &mut |st| {
            for (s, l) in st.iter().zip(ls) {
                if let (St::Ring(g), Leaf::Count { within: Some(w), .. }) = (s, l)
                    && let Some(&(ts, _)) = counting(g, Some(*w), now).next()
                {
                    due = due.min(ts.saturating_add(*w).saturating_add(1));
                }
            }
        });
        self.due = due;
    }

    /// Upper bounds on the cells [`Self::walk`] adds, on the bytes its rings' buffers and new
    /// keys grow by, and on the cells and bytes it can free: branches it steps can end equal to
    /// their else branch (everything can, when it steps the else branch).
    fn growth(&mut self, x: &Ev, fs: &[Option<&Value>], node: &Node, d: usize, p: usize) -> (usize, usize, (usize, usize)) {
        let b = match node {
            Node::Br(b) => b,
            Node::Cell(st) => {
                // A ring grows only when hit while its buffer is full and shorter than `n`.
                let b = x.bits.get(p).copied().unwrap_or(0);
                let grow = |(l, s): (&Leaf, &St)| match (l, s) {
                    (Leaf::Count { n, test, reset, .. }, St::Ring(g)) => {
                        let len = if reset.eval(b) { 0 } else { g.1.len() };
                        let cap = g.1.capacity();
                        let more = len.max(4).min(n.saturating_sub(len));
                        if test.eval(b) && len == cap && more > 0 { more.saturating_mul(16).saturating_add(if cap == 0 { 16 } else { 0 }) } else { 0 }
                    }
                    _ => 0,
                };
                return (0, self.leaves.iter().zip(st.iter()).map(grow).sum(), (0, 0));
            }
        };
        let (m, els) = (&b.0, &b.1);
        let vs: &[usize] = x.vals.get(d).map_or(&[], |v| v);
        let val = |q: &usize| fs.get(*q).copied().flatten();
        let p0 = p.saturating_mul(x.radix(d));
        let rest = x.live(d.saturating_add(1), p0);
        let (mut g, mut rg, mut free) = (0usize, 0usize, if rest { ALL } else { (0, 0) });
        let add = |(a, b): (usize, usize), (c, e): (usize, usize)| (a.saturating_add(c), b.saturating_add(e));
        for (j, v) in vs.iter().filter_map(val).enumerate() {
            let pj = p0.saturating_add(j).saturating_add(1);
            let live = x.live(d.saturating_add(1), pj);
            if !live && !rest {
                continue;
            }
            let key = ENTRY.saturating_add(vsize(v));
            let (h, q, f) = match m.get::<dyn Kv>(v) {
                Some(c) => {
                    // Stepped, it may end equal to the else branch: all of it is freed.
                    let (h, q, _) = self.growth(x, fs, c, d.saturating_add(1), pj);
                    let (k, r) = size(c);
                    let all = k.saturating_mul(self.cell).saturating_add(r).saturating_add(keybytes(c)).saturating_add(key);
                    (h, q, (k.saturating_add(h), all.saturating_add(q)))
                }
                None if self.split(x, fs, els, d.saturating_add(1), pj, p0) => {
                    // A copy's buffers are its source's; a hit may then grow each one by as much
                    // again, or to 4 entries. A copy steps differently from its source, so
                    // it ends equal to it only through a counter (a reset of an empty ring).
                    let (h, _, _) = self.growth(x, fs, els, d.saturating_add(1), pj);
                    let (k, q) = size(els);
                    let empty = k.saturating_mul(self.counters).saturating_mul(80);
                    let q = q.saturating_mul(2).saturating_add(empty).saturating_add(keybytes(els)).saturating_add(key);
                    let k = k.saturating_add(h);
                    let f = if self.counters > 0 { (k, k.saturating_mul(self.cell).saturating_add(q)) } else { (0, 0) };
                    (k, q, f)
                }
                None => (0, 0, (0, 0)),
            };
            g = g.saturating_add(h);
            rg = rg.saturating_add(q);
            free = add(free, f);
        }
        if rest {
            let (h, q, _) = self.growth(x, fs, els, d.saturating_add(1), p0);
            (g, rg) = (g.saturating_add(h), rg.saturating_add(q));
            for (k, c) in m {
                if !vs.iter().any(|q| val(q) == Some(&k.0)) {
                    let (h, q, _) = self.growth(x, fs, c, d.saturating_add(1), p0);
                    (g, rg) = (g.saturating_add(h), rg.saturating_add(q));
                }
            }
        }
        (g, rg, free)
    }

    /// Visit the cells this event can distinguish: step them (`gc` false), or afterwards drop
    /// branches that ended identical to their else branch (`gc` true).
    /// Step the cells this event distinguishes from the bulk, splitting off values it treats
    /// differently and dropping branches that ended identical to their else branch. Returns
    /// whether anything under `node` stopped following the bulk advance.
    fn walk(&mut self, x: &Ev, fs: &[Option<&Value>], node: &mut Node, d: usize, p: usize) -> bool {
        let at = (x.bits.first().copied().unwrap_or(0), x.at.1);
        let (m, els) = match node {
            Node::Br(b) => (&mut b.0, &mut b.1),
            Node::Cell(st) => {
                let b = x.bits.get(p).copied().unwrap_or(0);
                let mut changed = false;
                for ((l, u), s) in self.leaves.iter().zip(&mut self.ufs).zip(st) {
                    match (l, s) {
                        (Leaf::Re(t), St::Node(k)) => {
                            let o = u.get(*k);
                            let s = step(t, o, t.class(b), at.1);
                            // Unchanged, and the bulk advance leaves it alone: keep sharing.
                            if s != o || step(t, o, t.class(at.0), at.1) != o {
                                *k = u.detach(s);
                                changed = true;
                            }
                        }
                        (
                            Leaf::Count {
                                n,
                                test,
                                reset,
                                within,
                            },
                            St::Ring(g),
                        ) => {
                            let b0 = rbytes(g);
                            record(g, *n, *within, reset.eval(b), test.eval(b), (x.at.0, at.1));
                            self.rb = self.rb.saturating_sub(b0).saturating_add(rbytes(g));
                            changed = true;
                        }
                        _ => {}
                    }
                }
                return changed;
            }
        };
        let vs: &[usize] = x.vals.get(d).map_or(&[], |v| v);
        let val = |q: &usize| fs.get(*q).copied().flatten();
        let p0 = p.saturating_mul(x.radix(d));
        // Bindings equal to no event value at this level: if they change, every value the event
        // names here must split off, changed or not.
        let rest = x.live(d.saturating_add(1), p0);
        let mut changed = false;
        for (j, v) in vs.iter().filter_map(val).enumerate() {
            let live = x.live(d.saturating_add(1), p0.saturating_add(j).saturating_add(1));
            if !live && !rest {
                continue;
            }
            match m.entry(Key(v.clone())) {
                Entry::Occupied(mut o) if live => {
                    let c = o.get_mut();
                    // Without `rest` the else branch is not walked: compare now, while at hand.
                    let cc = self.walk(
                        x,
                        fs,
                        c,
                        d.saturating_add(1),
                        p0.saturating_add(j).saturating_add(1),
                    );
                    changed |= cc;
                    if !rest && cc && same(c, els, &self.leaves, &mut self.ufs, at, x.at.0) {
                        lift(c, els, &self.leaves, &mut self.ufs, at, x.at.0);
                        let (k, r) = size(c);
                        (self.n, self.rb) = (self.n.saturating_sub(k), self.rb.saturating_sub(r));
                        o.remove();
                    }
                }
                Entry::Vacant(e)
                    if (live || rest)
                        && self.split(
                            x,
                            fs,
                            els,
                            d.saturating_add(1),
                            p0.saturating_add(j).saturating_add(1),
                            p0,
                        ) =>
                {
                    let mut c = els.clone();
                    let (k, r) = size(&c);
                    (self.n, self.rb) = (self.n.saturating_add(k), self.rb.saturating_add(r));
                    // The copy's entries, and the new key's.
                    let kc = keybytes(&c).saturating_add(ENTRY).saturating_add(vsize(v));
                    self.kb = self.kb.saturating_add(kc);
                    if live {
                        self.walk(
                            x,
                            fs,
                            &mut c,
                            d.saturating_add(1),
                            p0.saturating_add(j).saturating_add(1),
                        );
                    }
                    e.insert(c);
                    changed = true;
                }
                _ => {}
            }
        }
        if rest {
            let ec = self.walk(x, fs, els, d.saturating_add(1), p0);
            // Only branches that changed (or whose else branch did) can have converged with it.
            if !m.is_empty() {
                m.retain(|k, c| {
                    let named = vs.iter().any(|q| val(q).is_some_and(|w| ord(w, &k.0).is_eq()));
                    let cc = named || self.walk(x, fs, c, d.saturating_add(1), p0);
                    let drop = (cc || ec) && same(c, els, &self.leaves, &mut self.ufs, at, x.at.0);
                    if drop {
                        lift(c, els, &self.leaves, &mut self.ufs, at, x.at.0);
                        let (k, r) = size(c);
                        (self.n, self.rb) = (self.n.saturating_sub(k), self.rb.saturating_sub(r));
                    }
                    changed |= cc || drop;
                    !drop
                });
            }
            changed |= ec;
        }
        changed
    }

    /// Whether cells under `node` would step differently under projections extending `pv` than
    /// under those extending `pe` (same digits below): only then must a value split off.
    #[inline(never)]
    fn split(
        &mut self,
        x: &Ev,
        fs: &[Option<&Value>],
        node: &Node,
        d: usize,
        pv: usize,
        pe: usize,
    ) -> bool {
        match node {
            Node::Cell(st) => {
                let bv = x.bits.get(pv).copied().unwrap_or(0);
                let be = x.bits.get(pe).copied().unwrap_or(0);
                (self.leaves.iter().zip(&mut self.ufs).zip(st)).any(|((l, u), s)| match (l, s) {
                    (Leaf::Re(t), St::Node(k)) => {
                        let o = u.get(*k);
                        step(t, o, t.class(bv), 0).0 != step(t, o, t.class(be), 0).0
                    }
                    _ => class(l, bv) != class(l, be),
                })
            }
            Node::Br(b) => {
                let (m, els) = &**b;
                let vs: &[usize] = x.vals.get(d).map_or(&[], |v| v);
                let r = x.radix(d);
                let val = |q: &usize| fs.get(*q).copied().flatten();
                let named = |k: &Key| vs.iter().any(|q| val(q) == Some(&k.0));
                (vs.iter().enumerate()).any(|(j, q)| {
                    let c = val(q).and_then(|v| m.get::<dyn Kv>(v)).unwrap_or(els);
                    self.split(
                        x,
                        fs,
                        c,
                        d.saturating_add(1),
                        pv.saturating_mul(r).saturating_add(j).saturating_add(1),
                        pe.saturating_mul(r).saturating_add(j).saturating_add(1),
                    )
                }) || (m
                    .iter()
                    .filter(|(k, _)| !named(k))
                    .map(|(_, c)| c)
                    .chain([els]))
                .any(|c| {
                    self.split(
                        x,
                        fs,
                        c,
                        d.saturating_add(1),
                        pv.saturating_mul(r),
                        pe.saturating_mul(r),
                    )
                })
            }
        }
    }

    /// Whether the tail holds for the binding `bound` (by variable) at time `now`, with the
    /// witness; `Err` when the summary cannot certify either way. When it holds as `deny`
    /// (or fails as `!deny`), also the newest expired counted event `(seq, ts + window)` that
    /// would reverse that had it still counted, if one is still held.
    #[allow(clippy::type_complexity)]
    pub fn decide(
        &mut self,
        bound: &[Option<&Value>],
        now: u64,
        deny: bool,
    ) -> Result<(bool, Option<u64>, Option<(u64, u64)>), Why> {
        let (mut node, mut d) = (&self.root, 0);
        let st = loop {
            match node {
                Node::Cell(st) => break st,
                Node::Br(b) => {
                    let v = self
                        .ord
                        .get(d)
                        .and_then(|&x| bound.get(x).copied().flatten());
                    node = v.and_then(|v| b.0.get::<dyn Kv>(v)).unwrap_or(&b.1);
                    d = d.saturating_add(1);
                }
            }
        };
        let mut x = Look {
            leaves: &self.leaves,
            ufs: &mut self.ufs,
            now,
            wit: None,
            grace: None,
        };
        let held = eval(&self.tail, &mut x, st)?;
        let wit = x.wit;
        if held == deny {
            // Candidates: the latest expired entry of each windowed counter. One is the cause only
            // if keeping it fresh in every counter at once certainly changes the answer.
            fn expired<'a>((l, s): (&Leaf, &'a St)) -> Option<(u64, &'a Ring)> {
                match (l, s) {
                    (Leaf::Count { within: Some(w), .. }, St::Ring(b)) => Some((*w, b)),
                    _ => None,
                }
            }
            let windows = || self.leaves.iter().zip(st).filter_map(expired);
            let mut seen: Vec<u64> = Vec::new();
            for (w, b) in windows() {
                let Some(&(_, q)) = b.1.iter().rev().find(|e| now.saturating_sub(e.0) > w) else {
                    continue;
                };
                if seen.contains(&q) {
                    continue;
                }
                seen.push(q);
                x.grace = Some(q);
                if eval(&self.tail, &mut x, st) == Ok(!held) {
                    // A saturated ring may have forgotten this event and a later expiry deadline.
                    if windows().any(|(_, b)| !b.1.iter().any(|e| e.1 == q)) {
                        continue;
                    }
                    // The latest deadline it has already passed, excluding still-live windows.
                    let at = windows()
                        .filter_map(|(w, b)| {
                            b.1.iter()
                                .find(|e| e.1 == q && now.saturating_sub(e.0) > w)
                                .map(|e| e.0.saturating_add(w))
                        })
                        .max();
                    return Ok((held, wit, at.map(|at| (q, at))));
                }
            }
        }
        Ok((held, wit, None))
    }
}
