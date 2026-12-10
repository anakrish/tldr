//! Adversarial rules and inputs: each is built to blow up time, memory or stack. Every one must
//! end in a refusal at load, a refused commit, or `Uncertified`, quickly, never a hang, a crash
//! or a wrong answer.
#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::std_instead_of_core,
    clippy::std_instead_of_alloc
)]
use std::time::{Duration, Instant};
use tldr::*;

fn is(f: &str, v: &str) -> Test {
    Test::Atom(atom(f, Cmp::Eq, val(v)))
}
fn forbid(head: Vec<Atom>, tail: impl Into<Tail>) -> Rule {
    Rule { mode: Mode::Forbid, head, tail: tail.into() }
}
fn ev(seq: u64, j: &str) -> Event {
    Event { ts: seq, seq, rec: Value::from_json_str(j).unwrap() }
}
/// Runs `f`, which must finish within `limit`.
fn fast<T>(what: &str, limit: Duration, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let r = f();
    assert!(t.elapsed() < limit, "{what}: took {:?}", t.elapsed());
    r
}

/// "An `a` exactly k events from the end" needs 2^k automaton states.
fn kth_from_end(k: usize) -> Re {
    let mut v = vec![Re::All, Re::Test(is("x", "a"))];
    v.extend((0..k).map(|_| Re::Test(Test::True)));
    Re::Concat(v)
}

#[test]
fn exponential_automata_are_bounded() {
    for k in [8, 16, 24, 40] {
        let mut p = Policy::new(Caps { states: 1 << 12, ..Caps::default() });
        let loaded = fast("load", Duration::from_secs(2), || p.rule(&forbid(vec![], kth_from_end(k))));
        if loaded.is_err() {
            assert_eq!(loaded, Err(Error::TooBig), "k={k}");
            continue;
        }
        // Lazily built: drive it through many states; each step is bounded, and past the cap
        // states no cell holds are forgotten (never a wrong verdict, never unbounded growth).
        let (mut refused, mut seq) = (0, 0);
        fast("stream", Duration::from_secs(5), || {
            for i in 0..20_000u64 {
                seq += 1;
                // SplitMix64's top bit: a well-mixed stream, so the automaton visits ~all states.
                let z = i.wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                let z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
                let x = if (z ^ z >> 31) >> 63 == 0 { "a" } else { "b" };
                let e = ev(seq, &format!(r#"{{"x":"{x}"}}"#));
                if let Ok(Verdict::Uncertified(..)) | Err(_) = p.decide(&e) {}
                if p.commit(&e).is_err() {
                    refused += 1;
                }
            }
        });
        // One key holds one state at a time: states the history has left are reclaimed, so the
        // cap never fills, though 2^k states could never fit it at once.
        assert_eq!(refused, 0, "k={k}");
    }
}

/// Circuit breaker: no call to a tool once `m` of the agent's last `k` results from it were
/// errors. The window counts results, not time, so it is a regular part and not a `Count`: an
/// error, then at most `k - 1` more results, `m - 1` of them errors.
fn breaker(k: usize, m: usize) -> Rule {
    let on = |a: Atom| {
        Re::Test(Test::And(vec![
            Test::Atom(atom("agent", Cmp::Eq, var("a"))),
            Test::Atom(atom("tool", Cmp::Eq, var("t"))),
            Test::Atom(a),
        ]))
    };
    let result = || on(atom("action", Cmp::Ne, val("call")));
    let failed = || on(atom("action", Cmp::Eq, val("error")));
    let skip = || {
        Re::Star(Box::new(Re::Test(Test::Or(vec![
            Test::Atom(atom("agent", Cmp::Ne, var("a"))),
            Test::Atom(atom("tool", Cmp::Ne, var("t"))),
            is("action", "call"),
        ]))))
    };
    let window = (1..k).flat_map(|_| [Re::Union(vec![result(), Re::Eps]), skip()]);
    let enough = (1..m).flat_map(|_| [Re::All, failed()]);
    let tail = Re::Concat(vec![
        Re::All,
        failed(),
        Re::Inter(vec![
            Re::Concat(std::iter::once(skip()).chain(window).collect()),
            Re::Concat(enough.chain([Re::All]).collect()),
        ]),
    ]);
    forbid(vec![atom("action", Cmp::Eq, val("call")), atom("agent", Cmp::Eq, var("a")), atom("tool", Cmp::Eq, var("t"))], tail)
}

/// Breakers for 5 agents with 50 tools each.
const PAIRS: usize = 250;
/// A result of breaker `pair`, or with `call` the candidate that asks to use it.
fn result(seq: u64, pair: usize, action: &str) -> Event {
    ev(seq, &format!(r#"{{"agent":"a{}","tool":"t{}","action":"{action}"}}"#, pair / 50, pair % 50))
}
/// Twelve rounds of results, 15% of them errors, under a small state cap: the policy, its last
/// `seq`, and how many results of the last round were refused as `States`.
fn breakers_past_the_state_cap() -> (Policy, u64, usize) {
    let mut p = Policy::new(Caps { states: 1 << 10, ..Caps::default() });
    p.rule(&breaker(20, 5)).unwrap();
    let (mut seq, mut rng, mut refused) = (0u64, 1u64, 0);
    fast("results", Duration::from_secs(5), || {
        for _ in 0..12 {
            refused = (0..PAIRS)
                .filter(|&pair| {
                    seq = seq.saturating_add(1);
                    rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                    let action = if (rng >> 33) % 100 < 15 { "error" } else { "ok" };
                    p.commit(&result(seq, pair, action)) == Err(Error::Full(0, Why::States))
                })
                .count();
        }
    });
    (p, seq, refused)
}

#[test]
fn circuit_breakers_exhaust_the_state_cap() {
    // An ordinary breaker: it opens at 5 errors and closes once one of them leaves the window.
    let mut p = Policy::default();
    p.rule(&breaker(20, 5)).unwrap();
    (1..=5).for_each(|seq| p.commit(&result(seq, 0, "error")).unwrap());
    assert!(matches!(p.decide(&result(6, 0, "call")), Ok(Verdict::Deny(..))));
    (6..=21).for_each(|seq| p.commit(&result(seq, 0, "ok")).unwrap());
    assert_eq!(p.decide(&result(22, 0, "call")), Ok(Verdict::Allow));

    // One key holds one state at a time (above), but each breaker holds the state of its own
    // recent errors: about 250 at once. By the twelfth round every result is refused, with 250
    // of the default 2^20 keys in use.
    let (p, _, refused) = breakers_past_the_state_cap();
    assert_eq!(refused, PAIRS);
    assert!(p.cells() <= PAIRS + 1, "cells {}", p.cells());
}

#[test]
fn refused_results_leave_open_breakers_allowed() {
    // Past the cap no result is recorded, so `decide` answers for a history that stopped growing:
    // a harness that keeps deciding after a refused commit lets failing tools through.
    let (mut p, mut seq, _) = breakers_past_the_state_cap();
    let closed: Vec<usize> = (0..PAIRS).filter(|&pair| p.decide(&result(seq + 1, pair, "call")) == Ok(Verdict::Allow)).collect();
    assert!(closed.len() > PAIRS / 2, "closed {}", closed.len());
    // Twenty straight errors open a breaker four times over, but every one of them is refused.
    for &pair in &closed {
        for _ in 0..20 {
            seq += 1;
            assert_eq!(p.commit(&result(seq, pair, "error")), Err(Error::Full(0, Why::States)));
        }
    }
    assert!(closed.iter().all(|&pair| p.decide(&result(seq + 1, pair, "call")) == Ok(Verdict::Allow)));
    // `check` reports the refusal.
    assert_eq!(p.check(&result(seq + 1, closed[0], "error")), Ok(Verdict::Uncertified(0, Why::States)));
    // The refusal is not about the breaker's own state: a result of a breaker never seen before
    // is refused too, while a call, which the rule skips, still commits.
    assert_eq!(p.commit(&ev(seq + 2, r#"{"agent":"new","tool":"new","action":"ok"}"#)), Err(Error::Full(0, Why::States)));
    assert_eq!(p.commit(&result(seq + 3, closed[0], "call")), Ok(()));
}

#[test]
fn deep_and_wide_rules_are_refused_or_cheap() {
    // Deep: over the depth cap is refused before any recursion.
    let mut t = Re::Test(is("x", "a"));
    for _ in 0..100_000 {
        t = Re::Not(Box::new(t));
    }
    let mut p = Policy::default();
    let deep = forbid(vec![], t);
    assert_eq!(fast("deep", Duration::from_secs(2), || p.rule(&deep)), Err(Error::TooBig));
    std::mem::forget(deep); // `Re`'s own (derived) drop recurses; the engine does not.
    // Wide: 100k alternatives over one field's constants.
    let alts: Vec<Re> = (0..100_000).map(|i| Re::Test(is("x", &format!("v{i}")))).collect();
    let r = fast("wide", Duration::from_secs(10), || p.rule(&forbid(vec![], Re::Concat(vec![Re::All, Re::Union(alts), Re::All]))));
    assert!(matches!(r, Ok(()) | Err(Error::TooBig | Error::TooManyAtoms)), "{r:?}");
    // Many distinct fields: more atoms than a signature holds.
    let fields: Vec<Test> = (0..200).map(|i| Test::Atom(atom(&format!("f{i}"), Cmp::Gt, val(1u64)))).collect();
    let r = p.rule(&forbid(vec![], Re::Concat(vec![Re::All, Re::Test(Test::Or(fields)), Re::All])));
    assert!(matches!(r, Err(Error::TooManyAtoms | Error::TooBig)), "{r:?}");
}

#[test]
fn key_floods_are_refused_at_the_cap() {
    // Each distinct principal must be remembered; past `keys` cells commits are refused.
    let keyed = Re::Concat(vec![Re::All, Re::Test(Test::Atom(atom("p", Cmp::Eq, var("p")))), Re::All]);
    let mut p = Policy::new(Caps { keys: 1000, ..Caps::default() });
    p.rule(&forbid(vec![atom("p", Cmp::Eq, var("p"))], keyed)).unwrap();
    let mut refused = 0;
    fast("flood", Duration::from_secs(5), || {
        for i in 0..50_000u64 {
            if p.commit(&ev(i + 1, &format!(r#"{{"p":"u{i}"}}"#))).is_err() {
                refused += 1;
            }
        }
    });
    assert!(p.cells() <= 1000, "cells {} over the cap", p.cells());
    assert!(refused >= 49_000, "refused {refused}");
    // Remembered keys still answer exactly; unseen ones too (they share the else branch).
    assert!(matches!(p.decide(&ev(60_000, r#"{"p":"u0"}"#)), Ok(Verdict::Deny(..))));
    assert_eq!(p.decide(&ev(60_000, r#"{"p":"never"}"#)), Ok(Verdict::Allow));
}

#[test]
fn refund_approvals_need_cells_for_every_account() {
    // junco's `policies/refund.junco`: a refund needs its account authorized for its customer,
    // then an approval of the same refund, customer and amount. An authorization names no refund
    // and an approval names no account, so each approval adds cells for every account its
    // customer has authorized.
    const ACCOUNTS: usize = 16;
    let on = |action: &str, vars: &[(&str, &str)]| {
        let binds = vars.iter().map(|&(field, v)| Test::Atom(atom(field, Cmp::Eq, var(v))));
        Re::Test(Test::And(std::iter::once(is("action", action)).chain(binds).collect()))
    };
    let tail = Re::Concat(vec![
        Re::All,
        on("authorize", &[("customer_id", "c"), ("account_id", "acc")]),
        Re::All,
        on("approve", &[("refund_id", "r"), ("customer_id", "c"), ("approved_amount", "a")]),
        Re::All,
    ]);
    let head = vec![
        atom("action", Cmp::Eq, val("refund")),
        atom("refund_id", Cmp::Eq, var("r")),
        atom("account_id", Cmp::Eq, var("acc")),
        atom("customer_id", Cmp::Eq, var("c")),
        atom("approved_amount", Cmp::Eq, var("a")),
    ];
    let mut p = Policy::new(Caps { keys: 1 << 12, ..Caps::default() });
    p.rule(&Rule { mode: Mode::Require, head, tail: tail.into() }).unwrap();
    let mut seq = 0;
    let mut send = |p: &mut Policy, fields: String| {
        seq += 1;
        p.commit(&ev(seq, &format!(r#"{{"customer_id":"shop",{fields}}}"#)))
    };
    let approve = |j: usize| format!(r#""action":"approve","refund_id":"r{j}","approved_amount":100"#);
    let approved = fast("refunds", Duration::from_secs(5), || {
        (0..ACCOUNTS).for_each(|i| send(&mut p, format!(r#""action":"authorize","account_id":"acc{i}""#)).unwrap());
        (0..1000).take_while(|&j| send(&mut p, approve(j)).is_ok()).count()
    });
    // One shop with 16 accounts: each approval costs two cells per account, so `1 << 12` cells
    // hold at most 128 approvals.
    assert!(approved <= 128 && p.cells() >= 2 * ACCOUNTS * approved, "approved {approved}, cells {}", p.cells());
    assert_eq!(send(&mut p, approve(approved)), Err(Error::Full(0, Why::KeyCap)));
    // A refused approval is not part of the history: its refund is denied, an earlier one allowed.
    let refund = |j: usize| {
        ev(1 << 20, &format!(r#"{{"action":"refund","refund_id":"r{j}","account_id":"acc0","customer_id":"shop","approved_amount":100}}"#))
    };
    assert_eq!(p.decide(&refund(0)), Ok(Verdict::Allow));
    assert!(matches!(p.decide(&refund(approved)), Ok(Verdict::Deny(..))));
}

#[test]
fn huge_values_and_records_are_fine() {
    let mut p = Policy::default();
    p.rule(&forbid(vec![atom("p", Cmp::Eq, var("p"))], Re::Concat(vec![Re::All, Re::Test(Test::Atom(atom("p", Cmp::Eq, var("p")))), Re::All]))).unwrap();
    let big = "z".repeat(1 << 20);
    let wide: String = (0..10_000).map(|i| format!(r#""k{i}":{i},"#)).collect();
    fast("huge", Duration::from_secs(5), || {
        p.commit(&ev(1, &format!(r#"{{"p":"{big}"}}"#))).unwrap();
        p.commit(&ev(2, &format!(r#"{{{wide}"p":"q"}}"#))).unwrap();
        assert!(matches!(p.decide(&ev(3, &format!(r#"{{"p":"{big}"}}"#))), Ok(Verdict::Deny(_, Some(1), _))));
        assert!(matches!(p.decide(&ev(3, r#"{"p":"q"}"#)), Ok(Verdict::Deny(_, Some(2), _))));
    });
}

#[test]
fn extreme_times_and_windows() {
    // Windows at the edges of u64: no overflow, no wrap-around.
    let t = Test::Atom(atom("x", Cmp::Eq, val("a")));
    for w in [0, 1, u64::MAX - 1, u64::MAX] {
        let mut p = Policy::default();
        p.rule(&forbid(vec![], Tail::within(t.clone(), w))).unwrap();
        let e = |ts, seq| Event { ts, seq, rec: Value::from_json_str(r#"{"x":"a"}"#).unwrap() };
        p.commit(&e(0, 0)).unwrap();
        let near = p.decide(&e(0, 1)).unwrap();
        let far = p.decide(&e(u64::MAX, 1)).unwrap();
        assert!(matches!(near, Verdict::Deny(..)), "w={w}: {near:?}");
        // u64::MAX - 0 <= w only for w == u64::MAX.
        assert_eq!(matches!(far, Verdict::Deny(..)), w == u64::MAX, "w={w}: {far:?}");
        p.commit(&e(u64::MAX, u64::MAX)).unwrap();
        assert_eq!(p.commit(&e(u64::MAX, u64::MAX)), Err(Error::OutOfOrder));
    }
}
