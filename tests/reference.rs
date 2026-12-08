//! Differential test: the summary engine against a naive evaluator that keeps the whole history.
#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::std_instead_of_core,
    clippy::std_instead_of_alloc,
    clippy::collapsible_if
)]
use tldr::*;
use std::collections::BTreeMap;

struct Rng(u64);
impl Rng {
    /// SplitMix64: well mixed from any seed, including 0.
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const ACTIONS: [&str; 6] = ["read", "send", "remove", "approve", "lock", "unlock"];

fn event(rng: &mut Rng, ts: u64, seq: u64) -> Event {
    let mut m = BTreeMap::new();
    m.insert(
        Value::from("principal"),
        Value::from(format!("p{}", rng.below(3))),
    );
    m.insert(
        Value::from("action"),
        Value::from(ACTIONS[rng.below(6) as usize]),
    );
    m.insert(
        Value::from("resource"),
        Value::from(format!("r{}", rng.below(3))),
    );
    if rng.below(5) != 0 {
        m.insert(Value::from("amount"), number(rng));
    }
    if rng.below(3) == 0 {
        m.insert(Value::from("lim"), number(rng));
    }
    match rng.below(4) {
        0 => {
            let lvl: BTreeMap<Value, Value> =
                [(Value::from("lvl"), Value::from(rng.below(3)))].into();
            m.insert(Value::from("meta"), Value::from(lvl));
        }
        1 => {
            m.insert(Value::from("meta"), Value::from(7u64));
        }
        _ => {}
    }
    if rng.below(4) != 0 {
        m.insert(
            Value::from("owner"),
            Value::from(format!("p{}", rng.below(3))),
        );
    }
    Event {
        ts,
        seq,
        rec: Value::from(m),
    }
}

/// Mostly small integers; sometimes the same number as a float, a fraction, a string, null, a
/// boolean, or a non-finite number (absent).
fn number(rng: &mut Rng) -> Value {
    let n = rng.below(6);
    match rng.below(16) {
        0 => Value::from(f64::NAN),
        1 => Value::from(f64::INFINITY),
        2 => Value::Null,
        3 => Value::Bool(n.is_multiple_of(2)),
        4 => Value::from(n.to_string()),
        5 => Value::from(n as f64),
        6 => Value::from(n as f64 + 0.5),
        _ => Value::from(n),
    }
}

/// A rule constant: any kind of value `number` yields, but finite (others are refused at load).
fn constant(rng: &mut Rng) -> Value {
    loop {
        let v = number(rng);
        if !absent(&v) {
            return v;
        }
    }
}

// ---- reference semantics -------------------------------------------------------------------
type Env = BTreeMap<String, Value>;
fn get<'a>(e: &'a Event, p: &[Value]) -> &'a Value {
    p.iter().fold(&e.rec, |v, k| &v[k])
}
/// Missing, and non-finite numbers (which have no consistent order).
fn absent(v: &Value) -> bool {
    match v {
        Value::Undefined => true,
        Value::Number(n) => !n.as_f64().is_some_and(f64::is_finite),
        _ => false,
    }
}
/// `None`: undecided (an order comparison across types).
fn holds(a: &Atom, e: &Event, env: &Env) -> Option<bool> {
    let v = get(e, &a.path);
    let rhs = match &a.op {
        Op::Const(c) => c,
        Op::Var(x) => &env[x],
    };
    if absent(v) {
        return Some(false);
    }
    let same = std::mem::discriminant(v) == std::mem::discriminant(rhs);
    let o = v.cmp(rhs);
    Some(match a.cmp {
        Cmp::Eq => o.is_eq(),
        Cmp::Ne => o.is_ne(),
        _ if !same => return None,
        Cmp::Lt => o.is_lt(),
        Cmp::Le => o.is_le(),
        Cmp::Gt => o.is_gt(),
        Cmp::Ge => o.is_ge(),
    })
}
/// Kleene logic: an undecided part matters only if it can change the result.
fn test3(t: &Test, e: &Event, env: &Env) -> Option<bool> {
    let set = |ts: &[Test], and: bool| {
        let mut unknown = false;
        for t in ts {
            match test3(t, e, env) {
                Some(b) if b != and => return Some(b),
                None => unknown = true,
                _ => {}
            }
        }
        if unknown { None } else { Some(and) }
    };
    match t {
        Test::True => Some(true),
        Test::False => Some(false),
        Test::Atom(a) => holds(a, e, env),
        Test::And(ts) => set(ts, true),
        Test::Or(ts) => set(ts, false),
    }
}
/// A test over a committed event: the engine must never have recorded an undecided one.
fn test(t: &Test, e: &Event, env: &Env) -> bool {
    test3(t, e, env).unwrap_or_else(|| panic!("history holds an event undecided for {t:?}: {e:?}"))
}
fn matches(r: &Re, h: &[Event], env: &Env) -> bool {
    match r {
        Re::Empty => false,
        Re::Eps => h.is_empty(),
        Re::All => true,
        Re::Test(t) => h.len() == 1 && test(t, &h[0], env),
        Re::Union(rs) => rs.iter().any(|r| matches(r, h, env)),
        Re::Inter(rs) => rs.iter().all(|r| matches(r, h, env)),
        Re::Not(r) => !matches(r, h, env),
        Re::Concat(rs) => match rs.split_first() {
            None => h.is_empty(),
            Some((r, rest)) => (0..=h.len()).any(|i| {
                matches(r, &h[..i], env) && matches(&Re::Concat(rest.to_vec()), &h[i..], env)
            }),
        },
        Re::Star(r) => {
            h.is_empty()
                || (1..=h.len()).any(|i| {
                    matches(r, &h[..i], env) && matches(&Re::Star(r.clone()), &h[i..], env)
                })
        }
    }
}
fn tail(t: &Tail, h: &[Event], env: &Env, now: u64) -> bool {
    match t {
        Tail::Re(r) => matches(r, h, env),
        Tail::Count {
            n,
            test: t,
            reset,
            within,
        } => {
            let start = h.iter().rposition(|e| test(reset, e, env)).unwrap_or(0);
            h[start..]
                .iter()
                .filter(|e| test(t, e, env) && within.is_none_or(|w| now - e.ts <= w))
                .count()
                >= *n
        }
        Tail::And(ts) => ts.iter().all(|t| tail(t, h, env, now)),
        Tail::Or(ts) => ts.iter().any(|t| tail(t, h, env, now)),
        Tail::Not(t) => !tail(t, h, env, now),
    }
}
/// Whether `r` denies `c` after history `h`; `None` when an undecided head atom leaves it open.
fn denies(r: &Rule, h: &[Event], c: &Event) -> Option<bool> {
    let (mut env, mut unsure) = (Env::new(), false);
    for a in &r.head {
        if let (Op::Var(x), Cmp::Eq) = (&a.op, a.cmp) {
            if !env.contains_key(x) {
                let v = get(c, &a.path);
                if absent(v) {
                    return Some(false);
                }
                env.insert(x.clone(), v.clone());
                continue;
            }
        }
        match holds(a, c, &env) {
            Some(false) => return Some(false),
            None => unsure = true,
            Some(true) => {}
        }
    }
    if unsure {
        return None;
    }
    Some(tail(&r.tail, h, &env, c.ts) == (r.mode == Mode::Forbid))
}

// ---- rules --------------------------------------------------------------------------------
fn is(f: &str, v: &str) -> Test {
    Test::Atom(atom(f, Cmp::Eq, val(v)))
}
fn me(f: &str, x: &str) -> Test {
    Test::Atom(atom(f, Cmp::Eq, var(x)))
}
fn not_me(f: &str, x: &str) -> Test {
    Test::Atom(atom(f, Cmp::Ne, var(x)))
}

fn packs() -> Vec<Rule> {
    let p = || atom("principal", Cmp::Eq, var("p"));
    vec![
        // no_contact_after_read
        Rule {
            mode: Mode::Forbid,
            head: vec![p(), atom("action", Cmp::Eq, val("send"))],
            tail: Re::ever(Test::And(vec![
                me("principal", "p"),
                is("action", "read"),
                is("resource", "r0"),
            ]))
            .into(),
        },
        // deletion_budget(2, approve), unscoped reset
        Rule {
            mode: Mode::Forbid,
            head: vec![p(), atom("action", Cmp::Eq, val("remove"))],
            tail: Tail::Count {
                n: 2,
                test: Test::And(vec![me("principal", "p"), is("action", "remove")]),
                reset: is("action", "approve"),
                within: None,
            },
        },
        // lock held by another principal on this resource
        Rule {
            mode: Mode::Forbid,
            head: vec![
                p(),
                atom("resource", Cmp::Eq, var("r")),
                atom("action", Cmp::Eq, val("read")),
            ],
            tail: Re::last_state_change(
                Test::And(vec![
                    is("action", "lock"),
                    me("resource", "r"),
                    not_me("principal", "p"),
                ]),
                Test::Or(vec![
                    Test::Atom(atom("action", Cmp::Ne, val("unlock"))),
                    not_me("resource", "r"),
                ]),
            )
            .into(),
        },
        // sent within 3 time units of a read by the same principal
        Rule {
            mode: Mode::Forbid,
            head: vec![p(), atom("action", Cmp::Eq, val("send"))],
            tail: Tail::within(
                Test::And(vec![me("principal", "p"), is("action", "read")]),
                3,
            ),
        },
        // big removals need some approval, and a relational head
        Rule {
            mode: Mode::Require,
            head: vec![
                atom("action", Cmp::Eq, val("remove")),
                atom("amount", Cmp::Gt, val(3u64)),
            ],
            tail: Re::ever(is("action", "approve")).into(),
        },
    ]
}

fn rand_test(g: &mut Rng) -> Test {
    // Variables also meet other fields (`owner` shares the principals' values), so rules join
    // values across fields and events, as in the refund rule.
    match g.below(13) {
        10 => Test::Atom(atom("amount", rand_cmp(g), val(constant(g)))),
        11 => Test::Atom(atom("meta.lvl", rand_cmp(g), val(g.below(3)))),
        12 => Test::Atom(atom("lim", Cmp::Eq, val(constant(g)))),
        0 => me("principal", "p"),
        1 => not_me("resource", "r"),
        2 => is("action", ACTIONS[g.below(6) as usize]),
        3 => Test::Atom(atom("amount", Cmp::Le, val(g.below(6)))),
        4 => Test::And(vec![rand_test(g), rand_test(g)]),
        5 => Test::Or(vec![rand_test(g), rand_test(g)]),
        6 => me("owner", "p"),
        7 => me("principal", "o"),
        8 => me("owner", "o"),
        _ => not_me("principal", "o"),
    }
}
fn rand_cmp(g: &mut Rng) -> Cmp {
    [Cmp::Eq, Cmp::Ne, Cmp::Lt, Cmp::Le, Cmp::Gt, Cmp::Ge][g.below(6) as usize]
}
fn rand_re(g: &mut Rng, d: u32) -> Re {
    if d == 0 {
        return if g.below(4) == 0 {
            Re::All
        } else {
            Re::Test(rand_test(g))
        };
    }
    let two = |g: &mut Rng| vec![rand_re(g, d - 1), rand_re(g, d - 1)];
    match g.below(6) {
        0 => Re::Union(two(g)),
        1 => Re::Concat(two(g)),
        2 => Re::Inter(two(g)),
        3 => Re::Star(Box::new(rand_re(g, d - 1))),
        4 => Re::Not(Box::new(rand_re(g, d - 1))),
        _ => Re::Concat(vec![Re::All, rand_re(g, d - 1)]),
    }
}
fn rand_rule(g: &mut Rng) -> Rule {
    let t = match g.below(3) {
        0 => Tail::Count {
            n: 1 + g.below(3) as usize,
            test: rand_test(g),
            reset: rand_test(g),
            within: Some(g.below(6)),
        },
        1 => Tail::And(vec![
            rand_re(g, 3).into(),
            Tail::Not(Box::new(Tail::within(rand_test(g), g.below(4)))),
        ]),
        _ => rand_re(g, 3).into(),
    };
    Rule {
        mode: if g.below(2) == 0 {
            Mode::Forbid
        } else {
            Mode::Require
        },
        head: rand_head(g),
        tail: t,
    }
}
/// The three bindings the tails use, then sometimes: a constant, an order comparison against a
/// constant of any kind, a repeated variable, and an order comparison against a variable.
fn rand_head(g: &mut Rng) -> Vec<Atom> {
    let mut h = vec![
        atom("principal", Cmp::Eq, var("p")),
        atom("resource", Cmp::Eq, var("r")),
        atom("owner", Cmp::Eq, var("o")),
    ];
    if g.below(4) == 0 {
        h.push(atom("action", Cmp::Eq, val(ACTIONS[g.below(6) as usize])));
    }
    if g.below(4) == 0 {
        h.push(atom("amount", rand_cmp(g), val(constant(g))));
    }
    if g.below(4) == 0 {
        h.push(atom("owner", Cmp::Ne, var("p")));
    }
    if g.below(4) == 0 {
        h.push(atom("lim", Cmp::Eq, var("l")));
        h.push(atom("amount", rand_cmp(g), var("l")));
    }
    if g.below(2) == 0 {
        let i = g.below(h.len() as u64) as usize;
        let a = h.remove(i);
        // Keep each variable's first occurrence an `Eq`: move bindings only to the front.
        if matches!(a.op, Op::Var(_)) && a.cmp == Cmp::Eq { h.insert(0, a) } else { h.push(a) }
    }
    h
}

/// Each rule runs in its own policy with its own history, so every rule is checked on every event;
/// all of a stream's rules (and a duplicate) also run together in one policy, checking how rule
/// verdicts combine. With `check`, only allowed events are recorded and refusals do not stop the
/// stream. Returns `[decisions, unexpected uncertified, refused at load, witnesses, earlier
/// witnesses, expired, undecided heads]`; with default caps the only uncertified verdicts must be
/// the undecided heads.
fn run(seed: u64, streams: usize, len: u64, caps: Caps, check: bool) -> [usize; 7] {
    let mut n = [0usize; 7];
    let exact = !check && caps.keys == Caps::default().keys;
    let mut g = Rng(seed);
    for _ in 0..streams {
        let mut rules = packs();
        rules.push(rand_rule(&mut g));
        rules.push(rand_rule(&mut g));
        let mut cases = Vec::new();
        for r in rules {
            let mut pol = Policy::new(caps);
            match pol.rule(&r) {
                Ok(()) => cases.push((r, pol, Vec::new())),
                Err(Error::TooBig) => {
                    if std::env::var("WHY").is_ok() {
                        println!("TooBig: {r:?}");
                    }
                    n[2] += 1
                }
                Err(e) => panic!("{e:?}"),
            }
        }
        // All rules in one policy, one of them twice (it shares the first copy's summary).
        let mut all: Vec<Rule> = cases.iter().map(|c| c.0.clone()).collect();
        if !all.is_empty() {
            let i = g.below(all.len() as u64) as usize;
            all.insert(g.below(all.len() as u64 + 1) as usize, all[i].clone());
        }
        let mut joint = Policy::new(caps);
        all.iter().for_each(|r| joint.rule(r).unwrap());
        let mut hj: Vec<Event> = Vec::new();
        let mut ts = 0;
        for seq in 0..len {
            ts += g.below(3);
            let e = event(&mut g, ts, seq);
            for (rule, pol, h) in &mut cases {
                let want = denies(rule, h, &e);
                let got = if check {
                    pol.check(&e).unwrap()
                } else {
                    pol.decide(&e).unwrap()
                };
                match got {
                    Verdict::Allow => {
                        assert_eq!(want, Some(false), "seed {seed} seq {seq}: allowed\n{rule:?}\n{e:?}")
                    }
                    Verdict::Deny(_, w, x) => {
                        assert_eq!(
                            want,
                            Some(true),
                            "seed {seed} seq {seq}: denied wrongly\n{rule:?}\n{h:?}\n{e:?}"
                        );
                        // The witness is exact: history up to and including it already yields the denial.
                        let upto = w.map_or(0, |q| {
                            h.iter().position(|x: &Event| x.seq == q).unwrap() + 1
                        });
                        assert_eq!(
                            denies(rule, &h[..upto], &e),
                            Some(true),
                            "seed {seed} seq {seq}: witness {w:?} too early\n{rule:?}"
                        );
                        n[3] += 1;
                        n[4] += usize::from(upto < h.len());
                        // An expired cause is exact: had that event not expired, it is allowed.
                        if let Some((q, at)) = x {
                            let i = h.iter().position(|x| x.seq == q).unwrap();
                            assert!(h[i].ts <= at && at < e.ts, "seed {seed} seq {seq}: {x:?}");
                            let mut fresh = h.clone();
                            fresh[i].ts = e.ts;
                            assert_eq!(
                                denies(rule, &fresh, &e),
                                Some(false),
                                "seed {seed} seq {seq}: not expired {x:?}\n{rule:?}\n{h:?}\n{e:?}"
                            );
                            n[5] += 1;
                        }
                    }
                    Verdict::Uncertified(_, why) if want.is_none() => {
                        assert_eq!(why, Why::Type, "seed {seed} seq {seq}: {rule:?}");
                        n[6] += 1;
                    }
                    Verdict::Uncertified(..) => n[1] += 1,
                }
                n[0] += 1;
                let keep = if check {
                    got == Verdict::Allow
                } else {
                    pol.commit(&e).is_ok()
                };
                if keep {
                    h.push(e.clone());
                }
            }
            // The joint verdict: the first certain denial, else the first undecided rule, else allow.
            let wants: Vec<Option<bool>> = all.iter().map(|r| denies(r, &hj, &e)).collect();
            let deny = wants.iter().position(|w| *w == Some(true));
            let open = wants.iter().position(Option::is_none);
            let got = if check { joint.check(&e).unwrap() } else { joint.decide(&e).unwrap() };
            let ctx = || format!("seed {seed} seq {seq}: joint {got:?}, want {wants:?}\n{all:?}\n{e:?}");
            match got {
                Verdict::Allow => assert!(deny.is_none() && open.is_none(), "{}", ctx()),
                Verdict::Deny(i, ..) => {
                    assert_eq!(wants.get(i), Some(&Some(true)), "{}", ctx());
                    assert!(!exact || deny == Some(i), "{}", ctx());
                }
                Verdict::Uncertified(i, why) => {
                    assert!(!exact || (deny.is_none() && open == Some(i) && why == Why::Type), "{}", ctx());
                    // Outside `check`, a type uncertainty is the head's (in `check` it may be a
                    // refused commit, reported as uncertified).
                    assert!(check || why != Why::Type || wants.get(i) == Some(&None), "{}", ctx());
                }
            }
            let keep = if check { got == Verdict::Allow } else { joint.commit(&e).is_ok() };
            if keep {
                hj.push(e.clone());
            }
        }
    }
    println!(
        "{} decisions, {} unexpected uncertified, {} rules refused at load, {} witnesses ({} before the latest event, {} expired), {} undecided heads",
        n[0], n[1], n[2], n[3], n[4], n[5], n[6]
    );
    n
}

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

#[test]
fn agrees_with_full_history() {
    let [_, u, r, w, earlier, expired, undecided] = run(
        env("SEED", 0x9e37_79b9_7f4a_7c15),
        env("STREAMS", 3000) as usize,
        env("LEN", 9),
        Caps::default(),
        false,
    );
    assert_eq!((u, r), (0, 0));
    assert!(
        earlier > 0 && earlier < w,
        "witnesses should sometimes, not always, precede the latest event"
    );
    assert!(expired > 0, "some denials should be due to expiry");
    assert!(undecided > 0, "some heads should be undecided (orders across types)");
}

#[test]
fn tight_budgets_only_add_uncertified() {
    let [_, u, ..] = run(
        env("SEED", 7),
        env("STREAMS", 2000) as usize,
        12,
        Caps {
            keys: 6,
            states: 64,
            count: 4,
            depth: 64,
        },
        true,
    );
    assert!(u > 0, "tight key budgets should produce some Uncertified");
}
