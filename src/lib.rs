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
#[derive(Clone, Debug, PartialEq, Eq)]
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
#[derive(Clone, Debug, PartialEq, Eq)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Forbid,
    Require,
}

/// A rule fires on candidates matching every head atom; `Eq` against a variable binds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub mode: Mode,
    pub head: Vec<Atom>,
    pub tail: Tail,
}

/// Budgets per rule: keys, transition-table cells per regular part, `n` per counter, and the
/// nesting depth of its expressions (loading and stepping recurse: about 512 bytes of stack each).
#[derive(Clone, Copy, Debug)]
pub struct Caps {
    pub keys: usize,
    pub states: usize,
    pub count: usize,
    pub depth: usize,
}
impl Default for Caps {
    fn default() -> Self {
        Self {
            keys: 1 << 20,
            states: 1 << 16,
            count: 1 << 10,
            depth: 1 << 10,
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
/// `Full(rule, why)`: the commit was refused, unrecorded, as it would leave `rule` inexact.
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
    sums: Vec<(Tail, Vec<String>, rule::Compiled)>,
    /// Distinct rules with their heads, and each added rule's index among them.
    rules: Vec<(Rule, rule::Head)>,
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
        if deep(&r.tail, self.caps.depth) || r.head.len() > self.caps.depth {
            return Err(Error::TooBig);
        }
        if let Some(i) = self.rules.iter().position(|(x, _)| x == r) {
            self.of.push(i);
            return Ok(());
        }
        let (mut h, vars) = rule::Head::new(r)?;
        let found = self
            .sums
            .iter()
            .position(|(t, v, _)| *t == r.tail && *v == vars);
        h.sum = match found {
            Some(k) => k,
            None => {
                // A refused tail must not leave its paths behind: every event looks them up.
                let n = self.paths.len();
                let c = rule::Compiled::new(&r.tail, &vars, self.caps, &mut self.paths)
                    .inspect_err(|_| self.paths.truncate(n))?;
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
                self.sums.push((r.tail.clone(), vars, c));
                let heads = self.paths.iter().enumerate();
                self.heads = heads
                    .filter_map(|(i, p)| p.first().filter(|_| p.len() == 1).map(|k| (k.clone(), i)))
                    .collect();
                self.heads.sort();
                k
            }
        };
        self.of.push(self.rules.len());
        self.rules.push((r.clone(), h));
        Ok(())
    }
    fn order(&self, e: &Event, commit: bool) -> Result<(), Error> {
        match self.last {
            Some((ts, seq)) if e.ts < ts || (commit && e.seq <= seq) => Err(Error::OutOfOrder),
            _ => Ok(()),
        }
    }
    /// Decide `e` against the committed history without committing it.
    pub fn decide(&mut self, e: &Event) -> Result<Verdict, Error> {
        self.order(e, false)?;
        let mut v = Verdict::Allow;
        let mut seen = vec![false; self.rules.len()];
        for (i, &k) in self.of.iter().enumerate() {
            let (Some(s), Some((_, h))) = (seen.get_mut(k), self.rules.get(k)) else {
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
            let Some((.., c)) = self.sums.get_mut(h.sum) else {
                continue;
            };
            let forbid = h.mode == Mode::Forbid;
            match c.decide(&b, e.ts, forbid) {
                Ok((held, w, x)) if held == forbid => {
                    // Restoring this rule's counter does not certify other applicable rules.
                    let x = x.filter(|_| self.rules.iter().enumerate().all(|(j, (_, other))| {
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
        self.sums.iter().map(|(.., c)| c.len()).sum()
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
        let last = self.last.map_or(0, |l| l.0);
        // Copies tried (rare): an empty `Vec` does not allocate.
        let mut tried = Vec::new();
        for &k in &woke {
            if let Some((.., r)) = self.sums.get_mut(k) {
                match r.fits(e, fs, self.caps.keys, last) {
                    Ok(t) => tried.extend(t.map(|t| (k, t))),
                    Err(w) => {
                        // Reported as rules are numbered in verdicts: the first added rule on it.
                        let d = self.rules.iter().position(|(_, h)| h.sum == k);
                        let i = self.of.iter().position(|&x| Some(x) == d).unwrap_or(k);
                        self.woke = woke;
                        return Err(Error::Full(i, w));
                    }
                }
            }
        }
        for &k in &woke {
            if let Some((.., r)) = self.sums.get_mut(k)
                && !tried.iter().any(|(j, _)| *j == k)
            {
                r.commit(e, fs);
            }
        }
        for (k, t) in tried {
            if let Some((.., r)) = self.sums.get_mut(k) {
                *r = *t;
            }
        }
        self.woke = woke;
        self.last = Some((e.ts, e.seq));
        Ok(())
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
        let mut p = Policy::default();
        assert_eq!(p.rule(&wide), Err(Error::TooManyAtoms));
        assert_eq!(p.paths.len(), 0);
    }
}
