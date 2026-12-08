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
        m.insert(Value::from("amount"), Value::from(rng.below(6)));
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

// ---- reference semantics -------------------------------------------------------------------
type Env = BTreeMap<String, Value>;
fn get<'a>(e: &'a Event, p: &[Value]) -> &'a Value {
    p.iter().fold(&e.rec, |v, k| &v[k])
}
fn holds(a: &Atom, e: &Event, env: &Env) -> bool {
    let v = get(e, &a.path);
    let rhs = match &a.op {
        Op::Const(c) => c,
        Op::Var(x) => &env[x],
    };
    if *v == Value::Undefined {
        return false;
    }
    let same = std::mem::discriminant(v) == std::mem::discriminant(rhs);
    let o = v.cmp(rhs);
    match a.cmp {
        Cmp::Eq => o.is_eq(),
        Cmp::Ne => o.is_ne(),
        Cmp::Lt => same && o.is_lt(),
        Cmp::Le => same && o.is_le(),
        Cmp::Gt => same && o.is_gt(),
        Cmp::Ge => same && o.is_ge(),
    }
}
fn test(t: &Test, e: &Event, env: &Env) -> bool {
    match t {
        Test::True => true,
        Test::False => false,
        Test::Atom(a) => holds(a, e, env),
        Test::And(ts) => ts.iter().all(|t| test(t, e, env)),
        Test::Or(ts) => ts.iter().any(|t| test(t, e, env)),
    }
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
fn denies(r: &Rule, h: &[Event], c: &Event) -> bool {
    let mut env = Env::new();
    for a in &r.head {
        if let (Op::Var(x), Cmp::Eq) = (&a.op, a.cmp) {
            if !env.contains_key(x) {
                let v = get(c, &a.path);
                if *v == Value::Undefined {
                    return false;
                }
                env.insert(x.clone(), v.clone());
                continue;
            }
        }
        if !holds(a, c, &env) {
            return false;
        }
    }
    tail(&r.tail, h, &env, c.ts) == (r.mode == Mode::Forbid)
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
    match g.below(10) {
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
        head: vec![
            atom("principal", Cmp::Eq, var("p")),
            atom("resource", Cmp::Eq, var("r")),
            atom("owner", Cmp::Eq, var("o")),
        ],
        tail: t,
    }
}

/// Each rule runs in its own policy with its own history, so every rule is checked on every event.
/// With `check`, only allowed events are recorded and refusals do not stop the stream.
fn run(seed: u64, streams: usize, len: u64, caps: Caps, check: bool) -> [usize; 6] {
    let [
        mut decisions,
        mut uncertified,
        mut refused,
        mut witnessed,
        mut earlier,
        mut expired,
    ] = [0; 6];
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
                Err(Error::TooBig) => refused += 1,
                Err(e) => panic!("{e:?}"),
            }
        }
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
                        assert!(!want, "seed {seed} seq {seq}: allowed, want deny\n{rule:?}")
                    }
                    Verdict::Deny(_, w, x) => {
                        assert!(
                            want,
                            "seed {seed} seq {seq}: denied wrongly\n{rule:?}\n{h:?}\n{e:?}"
                        );
                        // The witness is exact: history up to and including it already yields the denial.
                        let upto = w.map_or(0, |q| {
                            h.iter().position(|x: &Event| x.seq == q).unwrap() + 1
                        });
                        assert!(
                            denies(rule, &h[..upto], &e),
                            "seed {seed} seq {seq}: witness {w:?} too early\n{rule:?}"
                        );
                        witnessed += 1;
                        earlier += usize::from(upto < h.len());
                        // An expired cause is exact: had that event not expired, it is allowed.
                        if let Some((q, at)) = x {
                            let i = h.iter().position(|x| x.seq == q).unwrap();
                            assert!(h[i].ts <= at && at < e.ts, "seed {seed} seq {seq}: {x:?}");
                            let mut fresh = h.clone();
                            fresh[i].ts = e.ts;
                            assert!(
                                !denies(rule, &fresh, &e),
                                "seed {seed} seq {seq}: not expired {x:?}\n{rule:?}\n{h:?}\n{e:?}"
                            );
                            expired += 1;
                        }
                    }
                    Verdict::Uncertified(..) => uncertified += 1,
                }
                decisions += 1;
                let keep = if check {
                    got == Verdict::Allow
                } else {
                    pol.commit(&e).is_ok()
                };
                if keep {
                    h.push(e.clone());
                }
            }
        }
    }
    println!(
        "{decisions} decisions, {uncertified} uncertified, {refused} rules refused at load, {witnessed} witnesses ({earlier} before the latest event, {expired} expired)"
    );
    [decisions, uncertified, refused, witnessed, earlier, expired]
}

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

#[test]
fn agrees_with_full_history() {
    let [_, u, r, w, earlier, expired] = run(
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
