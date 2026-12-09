//! DFA built when a rule loads: Brzozowski derivatives over classes (which of the part's tests hold).
use crate::{Atom, Code, Error, Re, Test, ix, wide};
use alloc::{boxed::Box, collections::BTreeMap, vec, vec::Vec};

const EMPTY: u32 = 0;
const EPS: u32 = 1;
const ALL: u32 = 2;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum N {
    Empty,
    Eps,
    All,
    Test(u16),
    Cat(u32, u32),
    Star(u32),
    /// Union (`true`) or intersection, sorted and deduplicated.
    Set(bool, Vec<u32>),
    Not(u32),
}

/// Interned expressions are the states; union and intersection are kept sorted and deduplicated,
/// which bounds the number of distinct derivatives.
#[derive(Clone)]
struct Dfa {
    nodes: Vec<(N, bool)>,
    ids: BTreeMap<N, u32>,
    tests: Vec<Test<Code>>,
    /// Derivative work done, and where it stops: past `limit`, `deriv` returns at once and the
    /// result is discarded (the transition is refused).
    work: usize,
    limit: usize,
    /// Derivatives by the current signature: shared subterms are derived once.
    /// By term: the derivation it was memoized in, and its derivative.
    memo: Vec<(u32, u32)>,
    pass: u32,
}

impl Dfa {
    fn new() -> Self {
        let mut d = Self {
            nodes: Vec::new(),
            ids: BTreeMap::new(),
            tests: Vec::new(),
            work: 0,
            limit: usize::MAX,
            memo: Vec::new(),
            pass: 0,
        };
        for n in [N::Empty, N::Eps, N::All] {
            d.mk(n);
        }
        d
    }
    fn node(&self, i: u32) -> N {
        self.nodes.get(ix(i)).map_or(N::Empty, |n| n.0.clone())
    }
    /// Whether the history read so far is in the language.
    fn nullable(&self, i: u32) -> bool {
        self.nodes.get(ix(i)).is_some_and(|n| n.1)
    }
    fn mk(&mut self, n: N) -> u32 {
        self.work = self.work.saturating_add(1);
        if let Some(&i) = self.ids.get(&n) {
            return i;
        }
        let null = match &n {
            N::Empty | N::Test(_) => false,
            N::Eps | N::All | N::Star(_) => true,
            N::Cat(a, b) => self.nullable(*a) && self.nullable(*b),
            N::Set(true, v) => v.iter().any(|&x| self.nullable(x)),
            N::Set(false, v) => v.iter().all(|&x| self.nullable(x)),
            N::Not(a) => !self.nullable(*a),
        };
        let i = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push((n.clone(), null));
        self.ids.insert(n, i);
        i
    }
    /// Intern term `i` of `self` into `to`; `m` maps terms already copied.
    fn copy(&self, to: &mut Self, i: u32, m: &mut BTreeMap<u32, u32>) -> u32 {
        if let Some(&j) = m.get(&i) {
            return j;
        }
        let n = match self.node(i) {
            N::Cat(a, b) => N::Cat(self.copy(to, a, m), self.copy(to, b, m)),
            N::Star(a) => N::Star(self.copy(to, a, m)),
            N::Not(a) => N::Not(self.copy(to, a, m)),
            N::Set(or, v) => {
                let mut v: Vec<u32> = v.iter().map(|&x| self.copy(to, x, m)).collect();
                v.sort_unstable();
                v.dedup();
                N::Set(or, v)
            }
            n => n,
        };
        let j = to.mk(n);
        m.insert(i, j);
        j
    }
    fn cat(&mut self, a: u32, b: u32) -> u32 {
        if a == EMPTY || b == EMPTY {
            return EMPTY;
        }
        if a == EPS {
            return b;
        }
        if b == EPS {
            return a;
        }
        // `a*·a*` is `a*`.
        let star = a == ALL || matches!(self.node(a), N::Star(_));
        if star && (b == a || matches!(self.node(b), N::Cat(x, _) if x == a)) {
            return b;
        }
        match self.node(a) {
            N::Cat(x, y) => {
                let r = self.cat(y, b);
                self.cat(x, r)
            }
            _ => self.mk(N::Cat(a, b)),
        }
    }
    /// Union (`or`) or intersection, flattened, sorted and deduplicated.
    fn set(&mut self, or: bool, xs: Vec<u32>) -> u32 {
        let (unit, zero) = if or { (EMPTY, ALL) } else { (ALL, EMPTY) };
        let mut v = Vec::new();
        for x in xs {
            match self.node(x) {
                N::Set(o, ys) if o == or => v.extend(ys),
                _ => v.push(x),
            }
        }
        // Sorting and interning cost about the flattened size.
        self.work = self.work.saturating_add(v.len());
        if v.contains(&zero) {
            return zero;
        }
        v.retain(|&x| x != unit);
        v.sort_unstable();
        v.dedup();
        match v.as_slice() {
            [] => unit,
            [x] => *x,
            _ => self.mk(N::Set(or, v)),
        }
    }
    fn star(&mut self, a: u32) -> u32 {
        match (a, self.node(a)) {
            (EMPTY | EPS, _) => EPS,
            (ALL, _) | (_, N::Star(_)) => a,
            _ => self.mk(N::Star(a)),
        }
    }
    fn not(&mut self, a: u32) -> u32 {
        match (a, self.node(a)) {
            (EMPTY, _) => ALL,
            (ALL, _) => EMPTY,
            (_, N::Not(x)) => x,
            _ => self.mk(N::Not(a)),
        }
    }
    /// The derivative of `i` by an event with signature `s`.
    fn derive(&mut self, i: u32, s: u64) -> u32 {
        self.pass = self.pass.wrapping_add(1);
        if self.pass == 0 {
            self.memo.clear();
            self.pass = 1;
        }
        self.deriv(i, s)
    }
    fn deriv(&mut self, i: u32, s: u64) -> u32 {
        if let Some(&(g, d)) = self.memo.get(ix(i))
            && g == self.pass
        {
            return d;
        }
        self.work = self.work.saturating_add(1);
        if self.work > self.limit {
            return EMPTY;
        }
        let d = self.deriv1(i, s);
        if self.memo.len() <= ix(i) {
            self.memo.resize(self.nodes.len().max(ix(i).saturating_add(1)), (0, 0));
        }
        if let Some(m) = self.memo.get_mut(ix(i)) {
            *m = (self.pass, d);
        }
        d
    }
    fn deriv1(&mut self, i: u32, s: u64) -> u32 {
        match self.node(i) {
            N::Empty | N::Eps => EMPTY,
            N::All => ALL,
            N::Test(j) => {
                if self.tests.get(usize::from(j)).is_some_and(|t| t.eval(s)) {
                    EPS
                } else {
                    EMPTY
                }
            }
            N::Cat(a, b) => {
                let da = self.deriv(a, s);
                let x = self.cat(da, b);
                if !self.nullable(a) {
                    return x;
                }
                let db = self.deriv(b, s);
                self.set(true, vec![x, db])
            }
            N::Star(a) => {
                let da = self.deriv(a, s);
                self.cat(da, i)
            }
            N::Not(a) => {
                let da = self.deriv(a, s);
                self.not(da)
            }
            N::Set(or, v) => {
                let ds = v.into_iter().map(|x| self.deriv(x, s)).collect();
                self.set(or, ds)
            }
        }
    }
    fn re(
        &mut self,
        r: &Re,
        f: &mut impl FnMut(&Atom) -> Result<Code, Error>,
    ) -> Result<u32, Error> {
        Ok(match r {
            Re::Empty => EMPTY,
            Re::All => ALL,
            Re::Eps => EPS,
            Re::Test(t) => {
                let t = t.map(f)?;
                let j = crate::intern(&mut self.tests, t);
                self.mk(N::Test(u16::try_from(j).map_err(|_| Error::TooBig)?))
            }
            Re::Union(rs) | Re::Inter(rs) => {
                let v = rs.iter().map(|r| self.re(r, f)).collect::<Result<_, _>>()?;
                self.set(matches!(r, Re::Union(_)), v)
            }
            Re::Concat(rs) => rs.iter().rev().try_fold(EPS, |acc, r| {
                let x = self.re(r, f)?;
                Ok(self.cat(x, acc))
            })?,
            Re::Star(r) => {
                let x = self.re(r, f)?;
                self.star(x)
            }
            Re::Not(r) => {
                let x = self.re(r, f)?;
                self.not(x)
            }
        })
    }
}

/// Unexplored transition.
const UNSET: u32 = u32::MAX;
/// The most states explored before the history needs them.
const EAGER: usize = 1 << 10;
/// Derivative work (steps and set elements) allowed for one transition, and for the eager build.
const STEP_WORK: usize = 1 << 20;
const EAGER_WORK: usize = 1 << 22;

/// A regular part as a transition table over classes. State 0 is the start. Explored whole when
/// small; else grown, up to `cap` cells, as the history reaches states ([`Self::fill`]).
#[derive(Clone)]
pub struct Table {
    tests: Vec<Test<Code>>,
    next: Vec<u32>,
    accept: Vec<bool>,
    idle: Vec<bool>,
    /// The signature bits the tests read, and the class of each of their values: indexed by the
    /// low bits when they all are below 12, else looked up.
    mask: u64,
    lut: Vec<u32>,
    map: BTreeMap<u64, u32>,
    /// The class in which every test is false, if any.
    zero: Option<usize>,
    /// While partly explored: the automaton, each state's term and the reverse, a signature per
    /// class, and the cap.
    lazy: Option<Box<Lazy>>,
}

#[derive(Clone)]
struct Lazy {
    d: Dfa,
    states: Vec<u32>,
    ids: BTreeMap<u32, u32>,
    reps: Vec<u64>,
    cap: usize,
}

impl Table {
    pub fn new(
        r: &Re,
        f: &mut impl FnMut(&Atom) -> Result<Code, Error>,
        cap: usize,
    ) -> Result<Self, Error> {
        let mut t = Self::start(r, f, cap)?;
        let mut s = 0;
        while s < t.accept.len() {
            for c in 0..t.idle.len() {
                let work = t.lazy.as_ref().map_or(0, |z| z.d.work);
                if t.fill(u32::try_from(s).unwrap_or(u32::MAX), c).is_err()
                    || t.accept.len() > EAGER
                    || work > EAGER_WORK
                {
                    // Keep what was explored: a partial table is a valid lazy one, if it can hold
                    // a working set: the start, a held state and room to forget into (else every
                    // key would be stuck after a few steps).
                    if t.idle.len().saturating_mul(4) > cap {
                        return Err(Error::TooBig);
                    }
                    return Ok(t);
                }
            }
            s = s.saturating_add(1);
        }
        t.lazy = None;
        let w = t.idle.len();
        let next = &t.next;
        for (c, i) in t.idle.iter_mut().enumerate() {
            *i = (0..t.accept.len()).all(|s| {
                next.get(s.saturating_mul(w).saturating_add(c))
                    .is_some_and(|&n| ix(n) == s)
            });
        }
        Ok(t)
    }
    /// Classes and the start state; refuse rules over `cap` classes.
    fn start(
        r: &Re,
        f: &mut impl FnMut(&Atom) -> Result<Code, Error>,
        cap: usize,
    ) -> Result<Self, Error> {
        let mut d = Dfa::new();
        let start = d.re(r, f)?;
        // Classes: signatures that satisfy the same tests. Enumerate the values of the bits read.
        let mask = d.tests.iter().fold(0, |m, t| m | t.mask());
        // Enumerating classes evaluates every test on every signature value: bound that work too.
        let sigs = 1u64.checked_shl(mask.count_ones());
        // Class ids are `u32`: past that many signatures, classes would alias.
        let (c64, tn) = (wide(cap), wide(d.tests.len()));
        if sigs.is_none_or(|n| {
            n > c64 || n > u64::from(u32::MAX) || n.saturating_mul(tn) > c64.saturating_mul(1 << 12)
        }) {
            return Err(Error::TooBig);
        }
        let (mut map, mut ids, mut reps) = (BTreeMap::new(), BTreeMap::new(), Vec::new());
        let mut sig = 0u64;
        loop {
            let tv: Vec<bool> = d.tests.iter().map(|t| t.eval(sig)).collect();
            let c = *ids.entry(tv).or_insert_with(|| {
                reps.push(sig);
                u32::try_from(reps.len().saturating_sub(1)).unwrap_or(u32::MAX)
            });
            map.insert(sig, c);
            sig = sig.wrapping_sub(mask) & mask;
            if sig == 0 {
                break;
            }
        }
        let width = reps.len();
        let zero = ids
            .iter()
            .find(|(tv, _)| !tv.contains(&true))
            .map(|(_, &c)| ix(c));
        let k = 64u32.saturating_sub(mask.leading_zeros());
        let lut = if k <= 12 {
            (0..1u64 << k)
                .map(|b| map.get(&(b & mask)).copied().unwrap_or(0))
                .collect()
        } else {
            Vec::new()
        };
        if !lut.is_empty() {
            map.clear();
        }
        Ok(Self {
            tests: d.tests.clone(),
            next: vec![UNSET; width],
            accept: vec![d.nullable(start)],
            idle: vec![false; width],
            mask,
            lut,
            map,
            zero,
            lazy: Some(Box::new(Lazy {
                d,
                states: vec![start],
                ids: BTreeMap::from([(start, 0)]),
                reps,
                cap,
            })),
        })
    }
    /// Whether some transition is unexplored.
    pub fn lazy(&self) -> bool {
        self.lazy.is_some()
    }
    /// Forget every state but `keep` (sorted, deduplicated, starting with the start state 0) and
    /// the terms only they used, so a history that passed through many states does not exhaust
    /// the cap. Each kept state's new id, or `None` if not partial or it would not halve.
    pub fn retain(&mut self, keep: &[u32]) -> Option<BTreeMap<u32, u32>> {
        let w = self.idle.len();
        let z = self.lazy.as_mut()?;
        if keep.first() != Some(&0) || keep.len().saturating_mul(2) > z.states.len() {
            return None;
        }
        let map: BTreeMap<u32, u32> = keep.iter().zip(0..).map(|(&s, j)| (s, j)).collect();
        let mut d = Dfa::new();
        d.tests = core::mem::take(&mut z.d.tests);
        let (mut terms, mut states, mut accept, mut next) =
            (BTreeMap::new(), Vec::new(), Vec::new(), Vec::new());
        for &s in keep {
            let t = z.states.get(ix(s)).copied().unwrap_or(EMPTY);
            states.push(z.d.copy(&mut d, t, &mut terms));
            accept.push(self.accept.get(ix(s)).copied().unwrap_or(false));
            let row = ix(s).saturating_mul(w);
            next.extend((row..row.saturating_add(w)).map(|i| {
                self.next.get(i).and_then(|n| map.get(n)).copied().unwrap_or(UNSET)
            }));
        }
        z.ids = states.iter().zip(0..).map(|(&m, j)| (m, j)).collect();
        z.d = d;
        z.states = states;
        self.accept = accept;
        self.next = next;
        Some(map)
    }
    /// Bytes held (estimate): transitions, classes and the lazy state index. The derivative arena
    /// is not counted: it is bounded by the state cap and the work per step, and reclaimed by
    /// [`Self::retain`].
    pub fn bytes(&self) -> usize {
        use core::mem::size_of_val;
        let lazy = self.lazy.as_ref().map_or(0, |z| {
            size_of_val(&*z.states).saturating_add(size_of_val(&*z.reps)).saturating_add(z.ids.len().saturating_mul(32))
        });
        size_of_val(&*self.next)
            .saturating_add(size_of_val(&*self.accept))
            .saturating_add(size_of_val(&*self.idle))
            .saturating_add(size_of_val(&*self.lut))
            .saturating_add(self.map.len().saturating_mul(32))
            .saturating_add(lazy)
    }
    /// Explore the transition from `s` by class `c`; `Err` past the cap.
    pub fn fill(&mut self, s: u32, c: usize) -> Result<(), ()> {
        let w = self.idle.len();
        let i = ix(s).saturating_mul(w).saturating_add(c);
        let (Some(z), Some(&UNSET)) = (self.lazy.as_mut(), self.next.get(i)) else {
            return Ok(());
        };
        let (Some(&n), Some(&sig)) = (z.states.get(ix(s)), z.reps.get(c)) else {
            return Err(());
        };
        // A transition may take work linear in the rule's size, and at least `STEP_WORK`.
        let step = STEP_WORK.max(z.d.nodes.len().saturating_mul(4));
        z.d.limit = z.d.work.saturating_add(step);
        let m = z.d.derive(n, sig);
        if z.d.work > z.d.limit {
            return Err(());
        }
        let id = match z.ids.get(&m) {
            Some(&id) => id,
            None => {
                let id = u32::try_from(z.states.len()).map_err(|_| ())?;
                if z.states.len().saturating_add(1).saturating_mul(w) > z.cap {
                    return Err(());
                }
                z.states.push(m);
                z.ids.insert(m, id);
                self.accept.push(z.d.nullable(m));
                self.next.extend(core::iter::repeat_n(UNSET, w));
                id
            }
        };
        if let Some(x) = self.next.get_mut(i) {
            *x = id;
        }
        Ok(())
    }
    /// The class of an event with signature `bits`.
    pub fn class(&self, bits: u64) -> usize {
        match self
            .lut
            .get(usize::try_from(bits & wide(self.lut.len()).wrapping_sub(1)).unwrap_or(usize::MAX))
        {
            Some(&c) => ix(c),
            None => self.map.get(&(bits & self.mask)).map_or(0, |&c| ix(c)),
        }
    }
    /// Whether every event with the atoms `w` names false leaves every state unchanged.
    pub fn quiet(&self, w: &impl Fn(&Code) -> bool) -> bool {
        self.tests.iter().all(|t| t.falsy(w)) && self.zero.is_some_and(|z| self.idle(z))
    }
    pub fn step(&self, s: u32, c: usize) -> u32 {
        self.next
            .get(ix(s).saturating_mul(self.idle.len()).saturating_add(c))
            .copied()
            .unwrap_or(s)
    }
    pub fn accepts(&self, s: u32) -> bool {
        self.accept.get(ix(s)).copied().unwrap_or(false)
    }
    /// Whether class `c` leaves every state unchanged.
    pub fn idle(&self, c: usize) -> bool {
        self.idle.get(c).copied().unwrap_or(false)
    }
}
