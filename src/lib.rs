//! TL;DR (Too Long; Didn't Retain): junco-style history rules, decided from bounded
//! per-binding summaries instead of stored events.
#![no_std]
extern crate alloc;
mod dfa;
mod rule;
#[cfg(kani)]
mod proofs;
use alloc::{boxed::Box, collections::BTreeMap, string::String, vec, vec::Vec};
pub use regorus::Value;

/// Index of `x` in `v`, appending it if absent.
fn intern<T: PartialEq>(v: &mut Vec<T>, x: T) -> usize {
    v.iter().position(|y| *y == x).unwrap_or_else(|| {
        v.push(x);
        v.len().saturating_sub(1)
    })
}
/// A `u32` id as an index: lossless where `usize` has 32+ bits, else out of range.
#[inline]
fn ix(i: u32) -> usize {
    usize::try_from(i).unwrap_or(usize::MAX)
}
/// A length as `u64`: lossless where `usize` has at most 64 bits, else saturated.
#[inline]
fn wide(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

/// Field path into an event record, e.g. `path("resource.owner")`.
pub type Path = Vec<Value>;
pub fn path(s: &str) -> Path {
    s.split('.').map(Value::from).collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
impl Cmp {
    fn holds(self, o: core::cmp::Ordering) -> bool {
        use core::cmp::Ordering::*;
        match self {
            Self::Eq => o == Equal,
            Self::Ne => o != Equal,
            Self::Lt => o == Less,
            Self::Le => o != Greater,
            Self::Gt => o == Greater,
            Self::Ge => o != Less,
        }
    }
}

/// Right-hand side of a comparison: a constant, or a variable bound by the rule head.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Op {
    Const(Value),
    Var(String),
}
pub fn var(name: &str) -> Op {
    Op::Var(name.into())
}
pub fn val(v: impl Into<Value>) -> Op {
    Op::Const(v.into())
}

/// `record[path] cmp op`. A missing field makes every atom on it false.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Atom {
    pub path: Path,
    pub cmp: Cmp,
    pub op: Op,
}
pub fn atom(p: &str, cmp: Cmp, op: Op) -> Atom {
    Atom {
        path: path(p),
        cmp,
        op,
    }
}

/// Boolean test over one event (junco's `TestExpr`, plus relational atoms).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Test<A = Atom> {
    True,
    False,
    Atom(A),
    And(Vec<Test<A>>),
    Or(Vec<Test<A>>),
}
impl<A> Test<A> {
    fn map<B, E>(&self, f: &mut impl FnMut(&A) -> Result<B, E>) -> Result<Test<B>, E> {
        let all = |ts: &[Self], f: &mut _| ts.iter().map(|t| t.map(f)).collect::<Result<_, _>>();
        Ok(match self {
            Self::True => Test::True,
            Self::False => Test::False,
            Self::Atom(a) => Test::Atom(f(a)?),
            Self::And(ts) => Test::And(all(ts, f)?),
            Self::Or(ts) => Test::Or(all(ts, f)?),
        })
    }
}
/// A compiled atom: bits `off..off + w` of an event's signature equal `v` (differ, but are not
/// 0, if `ne`). Constant `Eq`/`Ne` atoms on one path share a field holding which constant the
/// value is (0: the field is absent; one past the last: none of them).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Code {
    pub off: u8,
    pub w: u8,
    pub v: u16,
    pub ne: bool,
}
impl Test<Code> {
    fn eval(&self, bits: u64) -> bool {
        match self {
            Self::True => true,
            Self::False => false,
            Self::Atom(c) => {
                let f = bits >> c.off & (1u64 << c.w).wrapping_sub(1);
                if c.ne {
                    f != u64::from(c.v) && f != 0
                } else {
                    f == u64::from(c.v)
                }
            }
            Self::And(ts) => ts.iter().all(|t| t.eval(bits)),
            Self::Or(ts) => ts.iter().any(|t| t.eval(bits)),
        }
    }
    /// False whatever the other atoms are, given every atom `f` names is false.
    fn falsy(&self, f: &impl Fn(&Code) -> bool) -> bool {
        match self {
            Self::True => false,
            Self::False => true,
            Self::Atom(c) => f(c),
            Self::And(ts) => ts.iter().any(|t| t.falsy(f)),
            Self::Or(ts) => ts.iter().all(|t| t.falsy(f)),
        }
    }
    /// The signature bits it reads.
    fn mask(&self) -> u64 {
        match self {
            Self::True | Self::False => 0,
            Self::Atom(c) => (1u64 << c.w).wrapping_sub(1) << c.off,
            Self::And(ts) | Self::Or(ts) => ts.iter().fold(0, |m, t| m | t.mask()),
        }
    }
}

/// Regular expression over the committed history (junco's `RegexExpr`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Re {
    Empty,
    All,
    Eps,
    Test(Test),
    Union(Vec<Re>),
    Concat(Vec<Re>),
    Star(Box<Re>),
    Inter(Vec<Re>),
    Not(Box<Re>),
}
impl Re {
    /// Some event satisfied `t`.
    pub fn ever(t: Test) -> Self {
        Self::Concat(vec![Self::All, Self::Test(t), Self::All])
    }
    /// Some event satisfied `set` and every later one satisfied `keep`.
    pub fn last_state_change(set: Test, keep: Test) -> Self {
        Self::Concat(vec![
            Self::All,
            Self::Test(set),
            Self::Star(Box::new(Self::Test(keep))),
        ])
    }
}

/// Rule tail: regular parts and time-windowed counters, joined only by boolean connectives.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tail {
    Re(Re),
    /// At least `n` events satisfying `test` since the last `reset` and with `now - ts <= within`.
    /// An event satisfying both resets first, then counts.
    Count {
        n: usize,
        test: Test,
        reset: Test,
        within: Option<u64>,
    },
    And(Vec<Tail>),
    Or(Vec<Tail>),
    Not(Box<Tail>),
}
impl From<Re> for Tail {
    fn from(r: Re) -> Self {
        Self::Re(r)
    }
}
impl Tail {
    /// Some event satisfying `t` happened within `w` time units.
    pub fn within(t: Test, w: u64) -> Self {
        Self::Count {
            n: 1,
            test: t,
            reset: Test::False,
            within: Some(w),
        }
    }
}

/// `Forbid`: deny when the tail holds. `Require`: deny when it does not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Mode {
    Forbid,
    Require,
}

/// A rule fires on candidates matching every head atom; `Eq` against a variable binds it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Rule {
    pub mode: Mode,
    pub head: Vec<Atom>,
    pub tail: Tail,
}

/// Budgets per rule: keys, transition-table cells per regular part, `n` per counter, the nesting
/// depth of its expressions (loading and stepping recurse: about 512 bytes of stack each), and
/// leaves (distinct regular parts and counters of its tail; each costs work per key per event).
/// Budgets per policy: `rules` (each rule loaded, duplicates included, is visited per decision)
/// and `bytes` (the policy's estimated memory, checked when a rule loads and before every commit).
/// The defaults suit one of many small policies in a process, such as a gateway's per tenant.
#[derive(Clone, Copy, Debug)]
pub struct Caps {
    pub keys: usize,
    pub states: usize,
    pub count: usize,
    pub depth: usize,
    pub leaves: usize,
    pub rules: usize,
    pub bytes: usize,
}
impl Default for Caps {
    fn default() -> Self {
        Self {
            keys: 1 << 14,
            states: 1 << 12,
            count: 1 << 10,
            depth: 1 << 7,
            leaves: 1 << 4,
            rules: 1 << 6,
            bytes: 1 << 24,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Event {
    pub ts: u64,
    pub seq: u64,
    pub rec: Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    KeyCap,
    /// A rule orders values of different types (`"5" > 3`).
    Type,
    /// A rule's automaton would outgrow its state cap.
    States,
    /// The policy's summaries would outgrow `Caps::bytes`.
    Memory,
    Internal,
}

/// `Deny(rule, witness, expired)`: the witness is the `seq` of the latest committed event the
/// denial depends on (`None`: it holds of the empty history). `expired` is `(seq, at)` when the
/// denial is due to event `seq` no longer counting after time `at` (its `ts` plus the window):
/// had it still counted, the event would be allowed. `Uncertified` is returned instead of ever
/// guessing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Allow,
    Deny(usize, Option<u64>, Option<(u64, u64)>),
    Uncertified(usize, Why),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// `TooBig`: over a table budget or nested deeper than [`Caps::depth`]. `Late`: rules must precede commits.
/// `Full(rule, why)`: the commit was refused, unrecorded, as it would leave `rule` inexact; the
/// clock still moves to its `ts`, so earlier events are `OutOfOrder` from then on.
/// `NonFinite`: a constant is NaN or infinite (such fields are absent, and NaN has no order).
pub enum Error {
    OutOfOrder,
    Unbound,
    VarRelational,
    TooManyAtoms,
    TooBig,
    BadCount,
    Late,
    Full(usize, Why),
    NonFinite,
}

fn deep_t(t: &Test, d: usize) -> bool {
    d == 0
        || matches!(t, Test::And(v) | Test::Or(v) if v.iter().any(|t| deep_t(t, d.saturating_sub(1))))
}
fn deep_r(r: &Re, d: usize) -> bool {
    d == 0
        || match r {
            Re::Test(t) => deep_t(t, d.saturating_sub(1)),
            Re::Union(v) | Re::Inter(v) => v.iter().any(|r| deep_r(r, d.saturating_sub(1))),
            // A concatenation is a chain: its parts nest `len` deep.
            Re::Concat(v) => v.len() >= d || v.iter().any(|r| deep_r(r, d.saturating_sub(v.len()))),
            Re::Star(r) | Re::Not(r) => deep_r(r, d.saturating_sub(1)),
            Re::Empty | Re::All | Re::Eps => false,
        }
}
/// Whether `t` has more than `cap` distinct leaves (regular parts and counters; equal ones share
/// a leaf), stopping as soon as it does: a refused rule costs little more than reading it.
fn many<'t>(t: &'t Tail, cap: usize, seen: &mut alloc::collections::BTreeSet<&'t Tail>) -> bool {
    match t {
        Tail::And(v) | Tail::Or(v) => v.iter().any(|t| many(t, cap, seen)),
        Tail::Not(t) => many(t, cap, seen),
        _ => seen.insert(t) && seen.len() > cap,
    }
}
/// Bytes per distinct rule and per atom of its copy, per interned path and path segment, and per wake
/// entry beyond its value (measured with a counting allocator: `junco-oracle/tests/accounting.rs`).
const RULE: usize = 1024;
const HEAD: usize = 128;
const PATH: usize = 512;
const SEG: usize = 160;
const WAKE: usize = 64;
fn deep(t: &Tail, d: usize) -> bool {
    d == 0
        || match t {
            Tail::Re(r) => deep_r(r, d.saturating_sub(1)),
            Tail::Count { test, reset, .. } => {
                deep_t(test, d.saturating_sub(1)) || deep_t(reset, d.saturating_sub(1))
            }
            Tail::And(v) | Tail::Or(v) => v.iter().any(|t| deep(t, d.saturating_sub(1))),
            Tail::Not(t) => deep(t, d.saturating_sub(1)),
        }
}

#[derive(Clone, Default)]
pub struct Policy {
    caps: Caps,
    /// Tail summaries, shared by rules with the same tail and variables.
    sums: Vec<rule::Compiled>,
    /// Indexes of `rules` and `sums`, so loading many rules is not quadratic. Kept after loading
    /// (and charged): freeing them would stall the first commit.
    index: BTreeMap<Rule, usize>,
    sumix: BTreeMap<(Tail, Vec<String>), usize>,
    /// Distinct rules with their heads, and each added rule's index among them.
    rules: Vec<rule::Head>,
    of: Vec<usize>,
    /// Rules an event can affect only through one of their constant equalities, by path and
    /// value; and the rest.
    wake: BTreeMap<usize, BTreeMap<rule::Key, Vec<usize>>>,
    always: Vec<usize>,
    /// Every path a tail reads; an event's fields are looked up once, by id.
    paths: Vec<Path>,
    /// The single-key paths, sorted by key, with their ids.
    heads: Vec<(Value, usize)>,
    /// Scratch: the summaries an event wakes.
    woke: Vec<usize>,
    last: Option<(u64, u64)>,
    /// The latest time a commit was attempted at, accepted or refused: nothing earlier can be
    /// decided or committed, which lets summaries compact at it.
    floor: u64,
    /// Bytes the summaries hold, as [`rule::Compiled::bytes`] estimates them.
    used: usize,
}

impl Policy {
    pub fn new(caps: Caps) -> Self {
        Self {
            caps,
            ..Self::default()
        }
    }
    /// Add a rule. Refused once anything is committed: a summary cannot be rebuilt from history.
    pub fn rule(&mut self, r: &Rule) -> Result<(), Error> {
        if self.last.is_some() {
            return Err(Error::Late);
        }
        if deep(&r.tail, self.caps.depth) || r.head.len() > self.caps.depth || self.of.len() >= self.caps.rules
            || many(&r.tail, self.caps.leaves, &mut Default::default())
        {
            return Err(Error::TooBig);
        }
        if let Some(&i) = self.index.get(r) {
            self.of.push(i);
            return Ok(());
        }
        let (mut h, vars) = rule::Head::new(r)?;
        let found = self.sumix.get(&(r.tail.clone(), vars.clone())).copied();
        // The rule's own bytes: its head, its entries in `rules` and `of`, and its copy in `index`.
        let atoms = r.head.len().saturating_add(rule::atoms(&r.tail));
        let own = RULE.saturating_add(atoms.saturating_mul(HEAD));
        h.sum = match found {
            Some(_) if self.used.saturating_add(own) > self.caps.bytes => return Err(Error::TooBig),
            Some(k) => k,
            None => {
                // A refused tail must not leave its paths behind: every event looks them up.
                let n = self.paths.len();
                let path = |p: &Path| PATH.saturating_add(p.len().saturating_mul(SEG));
                let c = rule::Compiled::new(&r.tail, &vars, self.caps, &mut self.paths)
                    .and_then(|c| {
                        // The summary, the paths it adds, and its wake entries (with theirs).
                        let new = self.paths.get(n..).unwrap_or_default().iter().map(path);
                        let wake = c.wake().unwrap_or_default().into_iter().map(|(p, v)| {
                            let p = if self.paths.contains(p) { 0 } else { path(p) };
                            WAKE.saturating_add(rule::vsize(v)).saturating_add(p)
                        });
                        let add = new.chain(wake).fold(c.bytes(), usize::saturating_add);
                        let used = self.used.saturating_add(add).saturating_add(own);
                        if used > self.caps.bytes { Err(Error::TooBig) } else { Ok((c, add)) }
                    })
                    .inspect_err(|_| self.paths.truncate(n));
                let (c, add) = c?;
                self.used = self.used.saturating_add(add);
                let k = self.sums.len();
                match c.wake() {
                    Some(w) => w.into_iter().for_each(|(p, v)| {
                        let at = self
                            .wake
                            .entry(intern(&mut self.paths, p.clone()))
                            .or_default();
                        at.entry(rule::Key(v.clone())).or_default().push(k);
                    }),
                    None => self.always.push(k),
                }
                self.sumix.insert((r.tail.clone(), vars.clone()), k);
                self.sums.push(c);
                // Add the new single-key paths to the sorted `heads`.
                for (i, p) in self.paths.iter().enumerate().skip(n) {
                    if let (Some(k), 1) = (p.first(), p.len()) {
                        let e = (k.clone(), i);
                        let at = self.heads.partition_point(|x| *x < e);
                        self.heads.insert(at, e);
                    }
                }
                k
            }
        };
        self.used = self.used.saturating_add(own);
        self.index.insert(r.clone(), self.rules.len());
        self.of.push(self.rules.len());
        self.rules.push(h);
        Ok(())
    }
    fn order(&self, e: &Event, commit: bool) -> Result<(), Error> {
        let late = self.last.is_some_and(|(ts, seq)| e.ts < ts || (commit && e.seq <= seq));
        if late || e.ts < self.floor { Err(Error::OutOfOrder) } else { Ok(()) }
    }
    /// Decide `e` against the committed history without committing it.
    pub fn decide(&mut self, e: &Event) -> Result<Verdict, Error> {
        self.order(e, false)?;
        let mut v = Verdict::Allow;
        let mut seen = vec![false; self.rules.len()];
        for (i, &k) in self.of.iter().enumerate() {
            let (Some(s), Some(h)) = (seen.get_mut(k), self.rules.get(k)) else {
                continue;
            };
            if core::mem::replace(s, true) {
                continue;
            }
            let b = match h.bind(&e.rec) {
                Ok(Some(b)) => b,
                Ok(None) => continue,
                Err(w) => {
                    v = if v == Verdict::Allow {
                        Verdict::Uncertified(i, w)
                    } else {
                        v
                    };
                    continue;
                }
            };
            let Some(c) = self.sums.get_mut(h.sum) else {
                continue;
            };
            let forbid = h.mode == Mode::Forbid;
            match c.decide(&b, e.ts, forbid) {
                Ok((held, w, x)) if held == forbid => {
                    // Restoring this rule's counter does not certify other applicable rules.
                    let x = x.filter(|_| self.rules.iter().enumerate().all(|(j, other)| {
                        j == k || matches!(other.bind(&e.rec), Ok(None))
                    }));
                    return Ok(Verdict::Deny(i, w, x));
                }
                Err(w) if v == Verdict::Allow => v = Verdict::Uncertified(i, w),
                _ => {}
            }
        }
        Ok(v)
    }
    /// Summary cells held across all rules (the quantity `Caps::keys` bounds per rule).
    pub fn cells(&self) -> usize {
        self.sums.iter().map(rule::Compiled::len).sum()
    }
    /// The policy's estimated bytes, the quantity `Caps::bytes` bounds.
    pub fn bytes(&self) -> usize {
        self.used
    }

    /// Append `e` to the history. All-or-nothing: refused when any rule's key budget would overflow.
    pub fn commit(&mut self, e: &Event) -> Result<(), Error> {
        self.order(e, true)?;
        // Field values by path id, on the stack for small policies.
        let n = self.paths.len();
        let (mut small, mut heap) = ([None; 16], Vec::new());
        let fs: &mut [Option<&Value>] = match small.get_mut(..n) {
            Some(f) => f,
            None => {
                heap.resize(n, None);
                &mut heap
            }
        };
        rule::fields(&e.rec, &self.paths, &self.heads, fs);
        let fs = &*fs;
        let mut woke = core::mem::take(&mut self.woke);
        woke.clear();
        woke.extend(&self.always);
        for (&p, at) in &self.wake {
            if let Some(rs) = fs
                .get(p)
                .copied()
                .flatten()
                .and_then(|v| at.get::<dyn rule::Kv>(v))
            {
                woke.extend(rs);
            }
        }
        woke.sort_unstable();
        woke.dedup();
        // All or nothing: no summary changes meaning until every woken one is known to fit.
        // Copies tried (rare): an empty `Vec` does not allocate.
        let mut tried = Vec::new();
        // Bytes the woken summaries held before, and the growth claimed so far (conservatively,
        // ignoring shrinkage): each may grow into what the others leave of the budget.
        let (mut before, mut claimed) = (0usize, 0usize);
        for (j, &k) in woke.iter().enumerate() {
            if let Some(r) = self.sums.get_mut(k) {
                let b0 = r.bytes();
                before = before.saturating_add(b0);
                let other = self.used.saturating_add(claimed).saturating_sub(b0);
                match r.fits(e, fs, self.caps.keys, self.caps.bytes.saturating_sub(other)) {
                    Ok((t, b)) => {
                        // A copy is held beside its summary until applied: all of it is claimed.
                        claimed = claimed.saturating_add(if t.is_some() { b } else { b.saturating_sub(b0) });
                        tried.extend(t.map(|t| (k, t)));
                    }
                    Err(w) => {
                        // The clock still moves to `e.ts`: summaries may have compacted there.
                        self.floor = self.floor.max(e.ts);
                        // Tables and in-place compaction may have changed what they hold.
                        self.settle(woke.get(..=j).unwrap_or(&woke), before);
                        // Reported as rules are numbered in verdicts: the first added rule on it.
                        let d = self.rules.iter().position(|h| h.sum == k);
                        let i = self.of.iter().position(|&x| Some(x) == d).unwrap_or(k);
                        self.woke = woke;
                        return Err(Error::Full(i, w));
                    }
                }
            }
        }
        let mut now = 0usize;
        for &k in &woke {
            if let Some(r) = self.sums.get_mut(k) {
                if let Some(i) = tried.iter().position(|(j, _)| *j == k) {
                    let (_, t) = tried.swap_remove(i);
                    *r = *t;
                } else {
                    r.commit(e, fs);
                }
                now = now.saturating_add(r.bytes());
            }
        }
        self.used = self.used.saturating_sub(before).saturating_add(now);
        self.woke = woke;
        self.last = Some((e.ts, e.seq));
        Ok(())
    }
    /// Recount the bytes of summaries `ks`, which held `before` together.
    fn settle(&mut self, ks: &[usize], before: usize) {
        let now = ks.iter().filter_map(|&k| self.sums.get(k)).map(rule::Compiled::bytes).sum::<usize>();
        self.used = self.used.saturating_sub(before).saturating_add(now);
    }
    /// Decide, and commit when allowed. A refused commit becomes `Uncertified`.
    pub fn check(&mut self, e: &Event) -> Result<Verdict, Error> {
        self.order(e, true)?;
        match self.decide(e)? {
            Verdict::Allow => match self.commit(e) {
                Err(Error::Full(i, w)) => Ok(Verdict::Uncertified(i, w)),
                r => r.map(|()| Verdict::Allow),
            },
            v => Ok(v),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A refused rule leaves no paths behind for every later event to look up.
    #[test]
    fn refused_loads_keep_no_paths() {
        let count = |i: usize| Tail::Count {
            n: 1,
            test: Test::Atom(atom(&alloc::format!("f{i}"), Cmp::Gt, val(0u64))),
            reset: Test::False,
            within: None,
        };
        let wide = Rule { mode: Mode::Forbid, head: vec![], tail: Tail::Or((0..65).map(count).collect()) };
        let mut p = Policy::new(Caps { leaves: 128, ..Caps::default() });
        assert_eq!(p.rule(&wide), Err(Error::TooManyAtoms));
        assert_eq!(p.paths.len(), 0);
    }

    fn ev(ts: u64, j: &str) -> Event {
        Event { ts, seq: ts, rec: Value::from_json_str(j).unwrap_or(Value::Null) }
    }

    /// Distinct windowed counters reserve their rings per key: the byte budget refuses keys past it
    /// (they once grew to the kernel's OOM kill), the estimate stays within it, and expired keys
    /// free their room again.
    #[test]
    fn the_byte_budget_bounds_counters_and_recovers() {
        let me = || Test::And(vec![Test::Atom(atom("u", Cmp::Eq, var("u")))]);
        let c = |w: u64| Tail::Count { n: 1024, test: me(), reset: Test::False, within: Some(w) };
        let tail = Tail::And((1..=64).map(|w| c(10 + w)).collect());
        let mut p = Policy::new(Caps { bytes: 1 << 17, leaves: 64, ..Caps::default() });
        let head = vec![atom("u", Cmp::Eq, var("u"))];
        assert_eq!(p.rule(&Rule { mode: Mode::Forbid, head, tail }), Ok(()));
        let mut refused = 0;
        for i in 0..100u64 {
            match p.commit(&ev(i, &alloc::format!(r#"{{"u":{i}}}"#))) {
                Ok(()) => {}
                e => {
                    assert_eq!(e, Err(Error::Full(0, Why::Memory)));
                    refused += 1;
                }
            }
            assert!(p.used <= p.caps.bytes, "{} over {}", p.used, p.caps.bytes);
        }
        assert!(refused > 50, "refused {refused}");
        // Keys whose windows have all expired merge back, so keys arriving further apart than the
        // windows always fit.
        for i in 0..20u64 {
            let at = 10_000 + 100 * i;
            assert_eq!(p.commit(&ev(at, &alloc::format!(r#"{{"u":{}}}"#, 1000 + i))), Ok(()));
        }
    }

    /// Key values count against the budget (they were once held without any bound in bytes).
    #[test]
    fn the_byte_budget_counts_key_values() {
        let me = Test::Atom(atom("u", Cmp::Eq, var("u")));
        let mut p = Policy::new(Caps { bytes: 1 << 20, ..Caps::default() });
        let head = vec![atom("u", Cmp::Eq, var("u"))];
        assert_eq!(p.rule(&Rule { mode: Mode::Forbid, head, tail: Re::ever(me).into() }), Ok(()));
        let big = "z".repeat(16 << 10);
        let mut kept = 0;
        for i in 0..200u64 {
            if p.commit(&ev(i, &alloc::format!(r#"{{"u":"{big}{i}"}}"#))).is_ok() {
                kept += 1;
            }
            assert!(p.used <= p.caps.bytes);
        }
        assert!((30..64).contains(&kept), "kept {kept}");
        // What was kept is still exact.
        let v = p.decide(&ev(300, &alloc::format!(r#"{{"u":"{big}0"}}"#)));
        assert!(matches!(v, Ok(Verdict::Deny(0, Some(0), None))), "{v:?}");
    }

    /// Rules that would not fit the budget are refused at load.
    #[test]
    fn the_byte_budget_refuses_rules_at_load() {
        let mut p = Policy::new(Caps { bytes: 1 << 16, ..Caps::default() });
        let mut loaded = 0;
        for i in 0..1000u64 {
            let t = Test::Atom(atom(&alloc::format!("f{i}"), Cmp::Eq, val(i)));
            let tail = Tail::Count { n: 64, test: t, reset: Test::False, within: Some(5) };
            match p.rule(&Rule { mode: Mode::Forbid, head: vec![], tail }) {
                Ok(()) => loaded += 1,
                Err(e) => assert_eq!(e, Error::TooBig),
            }
        }
        assert!(loaded > 0 && loaded < 1000, "loaded {loaded}");
        assert!(p.used <= p.caps.bytes);
    }

    /// Equal tail parts share one leaf, so `And` of L copies of a counter keeps one ring per cell,
    /// not L (they once multiplied memory by L with no cap seeing it).
    #[test]
    fn equal_tail_parts_share_a_leaf() {
        let c = Tail::within(Test::Atom(atom("x", Cmp::Eq, val("a"))), 10);
        let r = Re::ever(Test::Atom(atom("y", Cmp::Eq, val(1u64))));
        let tail = Tail::And((0..100).map(|i| if i % 2 == 0 { c.clone() } else { r.clone().into() }).collect());
        let mut p = Policy::default();
        assert_eq!(p.rule(&Rule { mode: Mode::Forbid, head: vec![], tail }), Ok(()));
        assert_eq!(p.sums.first().map(rule::Compiled::leaves), Some(2));
    }
}
