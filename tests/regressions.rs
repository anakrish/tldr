//! Reproducers from review: each once gave a wrong answer, a crash, or unbounded work.
#![allow(
    clippy::unwrap_used,
    clippy::std_instead_of_core,
    clippy::std_instead_of_alloc,
    clippy::arithmetic_side_effects
)]
use tldr::*;

fn ev(seq: u64, j: &str) -> Event {
    Event {
        ts: seq,
        seq,
        rec: Value::from_json_str(j).unwrap(),
    }
}
fn is(f: &str, c: Cmp, o: Op) -> Test {
    Test::Atom(atom(f, c, o))
}
fn forbid(head: Vec<Atom>, tail: impl Into<Tail>) -> Rule {
    Rule {
        mode: Mode::Forbid,
        head,
        tail: tail.into(),
    }
}

#[test]
fn rules_cannot_be_added_after_commits() {
    let mut p = Policy::default();
    p.commit(&ev(0, r#"{"x":1}"#)).unwrap();
    assert_eq!(
        p.rule(&forbid(vec![], Re::ever(is("x", Cmp::Eq, val(1u64))))),
        Err(Error::Late)
    );
}

#[test]
fn nan_is_an_absent_field() {
    let mut p = Policy::default();
    p.rule(&forbid(
        vec![atom("f", Cmp::Eq, var("x"))],
        Re::ever(is("g", Cmp::Eq, var("x"))),
    ))
    .unwrap();
    let mut rec = ev(1, "{}");
    rec.rec = Value::from(std::collections::BTreeMap::from([(
        Value::from("g"),
        Value::Number(f64::NAN.into()),
    )]));
    p.commit(&ev(0, r#"{"g":3}"#)).unwrap();
    p.commit(&rec).unwrap();
    assert_eq!(p.decide(&ev(2, r#"{"f":7}"#)).unwrap(), Verdict::Allow);
    assert!(matches!(
        p.decide(&ev(2, r#"{"f":3}"#)).unwrap(),
        Verdict::Deny(0, Some(0), None)
    ));
}

#[test]
fn deep_nesting_is_refused_not_a_stack_overflow() {
    let mut r = Re::Test(Test::True);
    for _ in 0..5000 {
        r = Re::Star(Box::new(Re::Not(Box::new(r))));
    }
    assert_eq!(
        Policy::default().rule(&forbid(vec![], r.clone())),
        Err(Error::TooBig)
    );
    std::mem::forget(r); // `Re`'s own drop recurses too
}

#[test]
fn depth_within_caps_runs_on_a_small_stack() {
    let run = || {
        let leaf = Re::Test(is("n", Cmp::Eq, val(0)));
        let r = (0..1000).fold(leaf, |e, k| match k % 2 {
            0 => Re::Star(Box::new(e)),
            _ => Re::Not(Box::new(e)),
        });
        let mut p = Policy::new(Caps { depth: 1 << 10, ..Caps::default() });
        p.rule(&forbid(vec![], r)).unwrap();
        for i in 0..200 {
            p.commit(&ev(i, &format!(r#"{{"n":{}}}"#, i % 3))).unwrap();
        }
        p.decide(&ev(200, "{}")).unwrap();
    };
    let h = std::thread::Builder::new().stack_size(512 << 10).spawn(run);
    h.unwrap().join().unwrap();
}

#[test]
fn many_tests_are_refused_before_exploring() {
    // 40 constants of one field are 41 signatures; 40 fields are 2^40, refused up front.
    let one = (0..40u64)
        .map(|i| Re::Test(is("n", Cmp::Eq, val(i))))
        .collect();
    let mut p = Policy::default();
    p.rule(&forbid(
        vec![],
        Re::Concat(vec![Re::All, Re::Union(one), Re::All]),
    ))
    .unwrap();
    assert_eq!(p.decide(&ev(0, r#"{"n":7}"#)).unwrap(), Verdict::Allow);
    p.commit(&ev(0, r#"{"n":39}"#)).unwrap();
    assert!(matches!(
        p.decide(&ev(1, r#"{"n":7}"#)).unwrap(),
        Verdict::Deny(0, Some(0), None)
    ));
    let many = (0..40u64)
        .map(|i| Re::Test(is(&format!("n{i}"), Cmp::Eq, val(i))))
        .collect();
    assert_eq!(
        Policy::default().rule(&forbid(vec![], Re::Union(many))),
        Err(Error::TooBig)
    );
}

#[test]
fn consumed_keys_are_freed() {
    // A refund needs an approval of its id, and consumes it.
    let id = |a: &str| {
        Test::And(vec![
            is("action", Cmp::Eq, val(a)),
            is("id", Cmp::Eq, var("r")),
        ])
    };
    let mut p = Policy::default();
    p.rule(&Rule {
        mode: Mode::Require,
        head: vec![
            atom("action", Cmp::Eq, val("refund")),
            atom("id", Cmp::Eq, var("r")),
        ],
        tail: Tail::Count {
            n: 1,
            test: id("approve"),
            reset: id("refund"),
            within: None,
        },
    })
    .unwrap();
    let refund = |s: u64, i: u64| ev(s, &format!(r#"{{"action":"refund","id":{i}}}"#));
    for i in 0..1000 {
        p.commit(&ev(2 * i, &format!(r#"{{"action":"approve","id":{i}}}"#)))
            .unwrap();
        assert_eq!(p.decide(&refund(2 * i + 1, i)).unwrap(), Verdict::Allow);
        p.commit(&refund(2 * i + 1, i)).unwrap();
        assert!(matches!(
            p.decide(&refund(2 * i + 2, i)).unwrap(),
            Verdict::Deny(0, ..)
        ));
    }
    assert!(p.cells() < 8, "{} cells", p.cells());
}

#[test]
fn ordering_across_types_is_never_decided() {
    // `"500" > 100` is neither true nor false: never let a string slip past a numeric limit.
    let big = || atom("amount", Cmp::Gt, val(100u64));
    let mut p = Policy::default();
    p.rule(&forbid(vec![big()], Re::ever(is("x", Cmp::Eq, val(1u64)))))
        .unwrap();
    p.rule(&forbid(
        vec![atom("y", Cmp::Eq, val(1u64))],
        Re::ever(Test::Atom(big())),
    ))
    .unwrap();
    let e = |s, j| ev(s, j);
    assert_eq!(
        p.decide(&e(0, r#"{"amount":"500"}"#)).unwrap(),
        Verdict::Uncertified(0, Why::Type)
    );
    assert_eq!(
        p.commit(&e(0, r#"{"amount":"500"}"#)),
        Err(Error::Full(1, Why::Type))
    );
    p.commit(&e(0, r#"{"amount":500}"#)).unwrap();
    assert!(matches!(
        p.decide(&e(1, r#"{"y":1}"#)).unwrap(),
        Verdict::Deny(1, Some(0), None)
    ));
    assert_eq!(p.decide(&e(1, r#"{"amount":7}"#)).unwrap(), Verdict::Allow);
}

#[test]
fn head_order_against_a_variable_of_another_type_is_uncertified() {
    // Audit F2: `amt > x` with `x` bound to a string was taken as false, so the rule did not
    // apply and the event was allowed.
    let mut p = Policy::default();
    let head = vec![atom("lim", Cmp::Eq, var("x")), atom("amt", Cmp::Gt, var("x"))];
    p.rule(&forbid(head, Re::All)).unwrap();
    let d = |p: &mut Policy, j| p.decide(&ev(1, j)).unwrap();
    assert_eq!(d(&mut p, r#"{"lim":"3","amt":5}"#), Verdict::Uncertified(0, Why::Type));
    assert_eq!(d(&mut p, r#"{"lim":3,"amt":5}"#), Verdict::Deny(0, None, None));
    assert_eq!(d(&mut p, r#"{"lim":7,"amt":5}"#), Verdict::Allow);
}

#[test]
fn refused_commits_number_rules_as_verdicts_do() {
    // Audit F1: with a duplicate rule added earlier, `Full` named the rule by its position
    // among distinct rules (1) instead of the order added (2).
    let mut p = Policy::new(Caps { keys: 1, ..Caps::default() });
    let once = forbid(vec![atom("req", Cmp::Eq, val("x"))], Re::ever(is("act", Cmp::Eq, val("a"))));
    p.rule(&once).unwrap();
    p.rule(&once).unwrap();
    let keyed = Re::ever(is("u", Cmp::Eq, var("u")));
    p.rule(&forbid(vec![atom("u", Cmp::Eq, var("u"))], keyed)).unwrap();
    assert_eq!(p.commit(&ev(1, r#"{"u":"a"}"#)), Err(Error::Full(2, Why::KeyCap)));
}

#[test]
fn non_finite_constants_are_refused() {
    // Audit F4: NaN orders equal to everything, so a head `amount == NaN` matched every number
    // (and in a tail failed as a spurious `TooBig`).
    for c in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        for cmp in [Cmp::Eq, Cmp::Ne, Cmp::Lt, Cmp::Ge] {
            let mut p = Policy::default();
            let head = forbid(vec![atom("amount", cmp, val(Value::Number(c.into())))], Re::All);
            assert_eq!(p.rule(&head), Err(Error::NonFinite));
            let tail = forbid(vec![], Re::ever(is("amount", cmp, val(Value::Number(c.into())))));
            assert_eq!(p.rule(&tail), Err(Error::NonFinite));
        }
    }
}

#[test]
fn events_must_arrive_in_order() {
    let mut p = Policy::default();
    p.rule(&forbid(vec![], Re::ever(is("x", Cmp::Eq, val(1u64))))).unwrap();
    let e = |ts, seq| Event { ts, seq, rec: Value::from_json_str(r#"{"x":1}"#).unwrap() };
    p.commit(&e(10, 5)).unwrap();
    assert_eq!(p.decide(&e(9, 9)), Err(Error::OutOfOrder));
    assert_eq!(p.commit(&e(9, 9)), Err(Error::OutOfOrder));
    assert_eq!(p.commit(&e(10, 5)), Err(Error::OutOfOrder));
    assert_eq!(p.check(&e(11, 4)), Err(Error::OutOfOrder));
    // Equal timestamps are fine; `decide` does not look at `seq`, and records nothing.
    assert!(p.decide(&e(10, 1)).is_ok());
    assert_eq!(p.commit(&e(10, 6)), Ok(()));
}

/// R1: a flat concatenation nests as deep as it is long, and its derivatives cost work too.
#[test]
fn long_concatenations_are_refused_or_cheap() {
    let u = Re::Union(vec![Re::Eps, Re::Test(is("x", Cmp::Eq, val(1)))]);
    for n in [200, 1000, 200_000] {
        let t = std::time::Instant::now();
        let r = Policy::default().rule(&forbid(vec![], Re::Concat(vec![u.clone(); n])));
        assert!(matches!(r, Ok(()) | Err(Error::TooBig)), "n={n}: {r:?}");
        assert!(t.elapsed().as_secs() < 5, "n={n}: {:?}", t.elapsed());
    }
}

/// R2: paths step into objects only; an array index or set element is absent.
#[test]
fn paths_do_not_step_into_arrays_or_sets() {
    let mut p = Policy::default();
    p.rule(&forbid(vec![atom("tags.admin", Cmp::Eq, val("admin"))], Re::All)).unwrap();
    let mut rec = Value::new_object();
    let mut set = Value::new_set();
    set.as_set_mut().unwrap().insert(Value::from("admin"));
    rec.as_object_mut().unwrap().insert(Value::from("tags"), set);
    assert_eq!(p.decide(&Event { ts: 0, seq: 0, rec }), Ok(Verdict::Allow));
    let a = Atom { path: vec![Value::from("a"), Value::from(0u64)], cmp: Cmp::Eq, op: val(7u64) };
    let mut p = Policy::default();
    p.rule(&forbid(vec![a], Re::All)).unwrap();
    assert_eq!(p.decide(&ev(0, r#"{"a":[7]}"#)), Ok(Verdict::Allow));
}

/// R3: branches a bulk advance made equal to the else branch are reclaimed before refusing.
#[test]
fn converged_branches_do_not_fill_the_key_cap() {
    let mut p = Policy::new(Caps { keys: 50, ..Caps::default() });
    let u = || atom("user", Cmp::Eq, var("u"));
    p.rule(&forbid(vec![u()], Re::Concat(vec![Re::All, Re::Test(Test::Atom(u()))]))).unwrap();
    for i in 0..500u64 {
        p.commit(&ev(i, &format!(r#"{{"user":"u{i}"}}"#))).unwrap();
    }
    assert!(p.cells() < 50, "cells {}", p.cells());
    assert!(matches!(p.decide(&ev(500, r#"{"user":"u499"}"#)), Ok(Verdict::Deny(0, Some(499), _))));
    assert_eq!(p.decide(&ev(500, r#"{"user":"u498"}"#)), Ok(Verdict::Allow));
}

/// R4: `expired` is sound but may be missing once a later commit forgot the event.
#[test]
fn expired_is_exact_when_given() {
    let u = || Test::Atom(atom("user", Cmp::Eq, var("u")));
    let mut p = Policy::default();
    let tail = Tail::Count { n: 2, test: u(), reset: Test::False, within: Some(10) };
    p.rule(&Rule { mode: Mode::Require, head: vec![atom("user", Cmp::Eq, var("u"))], tail }).unwrap();
    let a = |ts, seq| Event { ts, seq, rec: Value::from_json_str(r#"{"user":"a"}"#).unwrap() };
    p.commit(&a(0, 1)).unwrap();
    p.commit(&a(5, 2)).unwrap();
    assert_eq!(p.decide(&a(10, 9)), Ok(Verdict::Allow));
    let d = p.decide(&a(11, 9));
    assert!(matches!(d, Ok(Verdict::Deny(0, _, Some((1, 10))))), "{d:?}");
    p.commit(&a(20, 3)).unwrap();
    let d = p.decide(&a(21, 9));
    assert!(matches!(d, Ok(Verdict::Deny(0, Some(3), None | Some((2, 15))))), "{d:?}");
}

/// R5: order comparisons of arrays, sets or objects are never decided.
#[test]
fn ordering_compound_values_is_never_decided() {
    let mut p = Policy::default();
    p.rule(&forbid(vec![atom("v", Cmp::Lt, val(Value::from_json_str("[1]").unwrap()))], Re::All)).unwrap();
    assert!(matches!(p.decide(&ev(0, r#"{"v":["a"]}"#)), Ok(Verdict::Uncertified(0, Why::Type))));
    assert!(matches!(p.decide(&ev(0, r#"{"v":[0]}"#)), Ok(Verdict::Uncertified(0, Why::Type))));
}

/// Mutation gap: counters have no automaton to cap their classes, so only the signature-width
/// check stops 65+ atom bits (which would shift out of the 64-bit signature).
#[test]
fn signatures_wider_than_64_bits_are_refused() {
    let count = |i: usize| Tail::Count {
        n: 1,
        test: is(&format!("f{i}"), Cmp::Gt, val(0u64)),
        reset: Test::False,
        within: None,
    };
    for (k, want) in [(64, Ok(())), (65, Err(Error::TooManyAtoms)), (70, Err(Error::TooManyAtoms))] {
        let mut p = Policy::new(Caps { leaves: 128, ..Caps::default() });
        let r = p.rule(&forbid(vec![], Tail::Or((0..k).map(count).collect())));
        assert_eq!(r, want, "{k} one-bit atoms");
    }
}

/// Few keys live at once never fill the key cap, however many have come and gone: a key whose
/// window entries have all expired summarizes the same future as the else branch. (Once, its
/// expired entries kept it apart forever, and every commit was refused.)
#[test]
fn expired_windows_free_their_keys() {
    let mut p = Policy::new(Caps { keys: 1000, ..Caps::default() });
    let me = || is("u", Cmp::Eq, var("u"));
    p.rule(&forbid(vec![atom("u", Cmp::Eq, var("u"))], Tail::within(me(), 10))).unwrap();
    // A new user per event, then 5000 users in turn.
    for (i, users) in (0..50_000u64).map(|i| (i, if i < 25_000 { i } else { i % 5000 })) {
        assert_eq!(p.commit(&ev(i, &format!(r#"{{"u":{users}}}"#))), Ok(()), "event {i}");
    }
    assert!(p.cells() <= 1000, "{} cells", p.cells());
}

/// A keyed automaton with few states held never fills a tight state cap: stale union-find roots
/// are dropped before deciding what to forget. (Once, they kept it from forgetting at all.)
#[test]
fn held_states_alone_count_against_the_state_cap() {
    let me = |b: bool| Test::Atom(atom("u", if b { Cmp::Eq } else { Cmp::Ne }, var("u")));
    // An `a` by this user exactly 11 of their own events ago.
    let other = Re::Star(Box::new(Re::Test(me(false))));
    let mut v = vec![Re::All, Re::Test(Test::And(vec![me(true), is("x", Cmp::Eq, val("a"))]))];
    for _ in 0..11 {
        v.push(other.clone());
        v.push(Re::Test(me(true)));
    }
    v.push(other);
    for users in [1, 5] {
        let mut p = Policy::new(Caps { states: 100, ..Caps::default() });
        p.rule(&forbid(vec![atom("u", Cmp::Eq, var("u"))], Re::Concat(v.clone()))).unwrap();
        let mut z = 1u64;
        for i in 0..20_000u64 {
            z = z.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            let x = if z >> 63 == 0 { "a" } else { "b" };
            let e = ev(i, &format!(r#"{{"u":{},"x":"{x}"}}"#, (z >> 32) % users));
            assert_eq!(p.commit(&e), Ok(()), "users {users}, event {i}");
        }
    }
}

/// Integers beyond 2^53 are ordinary numbers, not absent. (Once, finiteness was judged by
/// `as_f64`, which has no exact value for them, so a large amount slipped past `amount > 100`.)
#[test]
fn large_integers_are_not_absent() {
    let mut p = Policy::default();
    p.rule(&forbid(vec![atom("amount", Cmp::Gt, val(100u64))], Re::All)).unwrap();
    for a in ["9007199254740993", "18446744073709551615", "123456789012345678901234567890"] {
        let v = p.decide(&ev(1, &format!(r#"{{"amount":{a}}}"#))).unwrap();
        assert!(matches!(v, Verdict::Deny(0, ..)), "{a}: {v:?}");
    }
}

/// A refused commit leaves the history as it was, and moves the clock to its time: nothing
/// earlier can be decided or committed, so summaries may compact at it. (Once, a rule compacted
/// its summary at the refused event's later time before another rule refused it, forgetting
/// window entries that decisions at earlier times still counted.)
#[test]
fn refused_commits_change_nothing() {
    let mut p = Policy::new(Caps { keys: 2, ..Caps::default() });
    let mine = || is("x", Cmp::Eq, val("a"));
    let me = || Test::And(vec![mine(), is("k", Cmp::Eq, var("k"))]);
    p.rule(&forbid(vec![atom("k", Cmp::Eq, var("k"))], Tail::within(me(), 10))).unwrap();
    // Refuses any commit whose `y` it cannot order.
    p.rule(&forbid(vec![], Re::ever(is("y", Cmp::Gt, val(5u64))))).unwrap();
    p.commit(&ev(1, r#"{"k":1,"x":"a"}"#)).unwrap();
    let before = p.decide(&ev(5, r#"{"k":1}"#)).unwrap();
    assert!(matches!(before, Verdict::Deny(0, Some(1), None)), "{before:?}");
    let late = Event { ts: 100, seq: 2, rec: Value::from_json_str(r#"{"k":2,"x":"a","y":"s"}"#).unwrap() };
    assert!(p.commit(&late).is_err());
    assert_eq!(p.decide(&ev(5, r#"{"k":1}"#)), Err(Error::OutOfOrder));
    // At its time: `k` 1's event is out of its window, and the refused event was not committed.
    assert_eq!(p.decide(&Event { ts: 100, seq: 2, rec: Value::from_json_str(r#"{"k":1}"#).unwrap() }), Ok(Verdict::Allow));
    assert_eq!(p.decide(&Event { ts: 100, seq: 2, rec: Value::from_json_str(r#"{"k":2}"#).unwrap() }), Ok(Verdict::Allow));
    // The same event, made orderable, commits with the same `seq`.
    let fixed = Event { ts: 100, seq: 2, rec: Value::from_json_str(r#"{"k":2,"x":"a","y":6}"#).unwrap() };
    assert_eq!(p.commit(&fixed), Ok(()));
}

/// An expiry is reported only when keeping that event fresh, in every counter that saw it, would
/// allow. (Once, each counter was restored alone: `Not(C) or C` always denies, yet restoring one
/// copy of `C` flipped it.)
#[test]
fn expiry_explanations_restore_every_counter() {
    let c = Tail::within(is("x", Cmp::Eq, val("a")), 10);
    let mut p = Policy::default();
    p.rule(&forbid(vec![], Tail::Or(vec![Tail::Not(Box::new(c.clone())), c]))).unwrap();
    p.commit(&ev(1, r#"{"x":"a"}"#)).unwrap();
    let v = p.decide(&ev(50, r#"{}"#)).unwrap();
    assert!(matches!(v, Verdict::Deny(0, _, None)), "{v:?}");
}

#[test]
fn expiry_explanations_exclude_live_windows() {
    let c = |w| Tail::within(Test::True, w);
    for (expired, now, at) in [(vec![1], 2, 1), (vec![1, 3], 4, 3)] {
        let mut tails: Vec<_> = expired.into_iter().map(|w| Tail::Not(Box::new(c(w)))).collect();
        tails.push(c(10));
        let mut p = Policy::default();
        p.rule(&forbid(vec![], Tail::And(tails))).unwrap();
        p.commit(&Event { ts: 0, seq: 10, rec: Value::from_json_str("{}").unwrap() }).unwrap();
        assert_eq!(p.decide(&ev(at, "{}")), Ok(Verdict::Allow));
        for ts in [now, 10] {
            assert_eq!(p.decide(&ev(ts, "{}")), Ok(Verdict::Deny(0, Some(10), Some((10, at)))));
        }
        assert_eq!(p.decide(&ev(11, "{}")), Ok(Verdict::Allow));
    }
}

#[test]
fn expiry_explanations_omit_forgotten_deadlines() {
    let mut p = Policy::default();
    p.rule(&Rule {
        mode: Mode::Require,
        head: vec![],
        tail: Tail::And(vec![
            Tail::within(is("a", Cmp::Eq, val(true)), 1),
            Tail::within(Test::True, 5),
        ]),
    }).unwrap();
    p.commit(&ev(0, r#"{"a":true}"#)).unwrap();
    assert_eq!(p.decide(&ev(6, "{}")), Ok(Verdict::Deny(0, None, Some((0, 5)))));
    p.commit(&ev(1, r#"{"a":false}"#)).unwrap();
    assert_eq!(p.decide(&ev(6, "{}")), Ok(Verdict::Deny(0, None, None)));
}

#[test]
fn expiry_explanations_require_policy_wide_allowance() {
    for (head, expired) in [
        (vec![], None),
        (vec![atom("kind", Cmp::Eq, val("other"))], Some((0, 1))),
        (vec![atom("v", Cmp::Gt, val(0u64))], None),
    ] {
        let tail = Tail::within(Test::True, 1);
        let mut p = Policy::default();
        p.rule(&Rule { mode: Mode::Require, head: vec![], tail: tail.clone() }).unwrap();
        p.rule(&forbid(head, tail)).unwrap();
        p.commit(&ev(0, "{}")).unwrap();
        let e = ev(2, r#"{"kind":"request","v":"text"}"#);
        assert_eq!(p.decide(&e), Ok(Verdict::Deny(0, None, expired)));
    }
}

#[test]
fn repeated_resets_fit_after_trial_compaction() {
    let test = |action| Test::And(vec![
        is("x", Cmp::Eq, var("x")),
        is("y", Cmp::Eq, var("y")),
        is("action", Cmp::Eq, val(action)),
    ]);
    let mut p = Policy::new(Caps { keys: 4, ..Caps::default() });
    p.rule(&Rule {
        mode: Mode::Require,
        head: vec![atom("x", Cmp::Eq, var("x")), atom("y", Cmp::Eq, var("y"))],
        tail: Tail::Count { n: 1, test: test("add"), reset: test("reset"), within: None },
    }).unwrap();
    for (ts, record) in (0u64..).zip([
        r#"{"x":0,"y":1,"action":"reset"}"#,
        r#"{"x":3,"y":0,"action":"add"}"#,
        r#"{"x":0,"y":1,"action":"reset"}"#,
    ]) {
        assert_eq!(p.commit(&ev(ts, record)), Ok(()));
        assert!(p.cells() <= 4);
    }
    assert_eq!(p.decide(&ev(3, r#"{"x":3,"y":0}"#)), Ok(Verdict::Allow));
    assert!(matches!(p.decide(&ev(3, r#"{"x":0,"y":1}"#)), Ok(Verdict::Deny(0, ..))));
}

/// A commit that retires a key fits even at the cap. (Once, the cap was checked against the worst
/// case growth of any event, so with `keys = 2` consuming an approval was refused.)
#[test]
fn state_reducing_commits_fit_at_the_cap() {
    let mut p = Policy::new(Caps { keys: 2, ..Caps::default() });
    let id = |a: &str| Test::And(vec![is("action", Cmp::Eq, val(a)), is("id", Cmp::Eq, var("r"))]);
    p.rule(&Rule {
        mode: Mode::Require,
        head: vec![atom("action", Cmp::Eq, val("refund")), atom("id", Cmp::Eq, var("r"))],
        tail: Tail::Count { n: 1, test: id("approve"), reset: id("refund"), within: None },
    })
    .unwrap();
    for i in 0..100u64 {
        let approve = ev(2 * i, &format!(r#"{{"action":"approve","id":{i}}}"#));
        assert_eq!(p.check(&approve), Ok(Verdict::Allow), "approve {i}");
        let refund = ev(2 * i + 1, &format!(r#"{{"action":"refund","id":{i}}}"#));
        assert_eq!(p.check(&refund), Ok(Verdict::Allow), "refund {i}");
    }
}

/// Integers and floats compare exactly, beyond 2^53 too. (Once, regorus compared them as `f64`, so
/// 10^17 + 1 was not greater than 1e17 and the event was allowed.)
#[test]
fn integers_and_floats_compare_exactly() {
    let mut p = Policy::default();
    p.rule(&forbid(vec![atom("amount", Cmp::Gt, val(1e17))], Re::All)).unwrap();
    let v = p.decide(&ev(1, r#"{"amount":100000000000000001}"#)).unwrap();
    assert!(matches!(v, Verdict::Deny(0, ..)), "{v:?}");
}

/// NaN nested in a value has a fixed place in the order. (Once, it compared equal to every number,
/// so `[NaN] != [5]` was false and the event was allowed.)
#[test]
fn nested_nan_is_not_equal_to_numbers() {
    let mut p = Policy::default();
    let five = Value::from(vec![Value::from(5u64)]);
    p.rule(&forbid(vec![atom("f", Cmp::Ne, val(five))], Re::All)).unwrap();
    let rec = Value::from(std::collections::BTreeMap::from([(
        Value::from("f"),
        Value::from(vec![Value::from(f64::NAN)]),
    )]));
    let v = p.decide(&Event { ts: 1, seq: 1, rec }).unwrap();
    assert!(matches!(v, Verdict::Deny(0, ..)), "{v:?}");
}

/// Per-policy rule and per-rule leaf budgets refuse at load, before compiling past them; equal
/// parts share one leaf and so do not count twice.
#[test]
fn rule_and_leaf_budgets_refuse_at_load() {
    let caps = Caps::default();
    let mut p = Policy::default();
    for i in 0..caps.rules {
        assert_eq!(p.rule(&forbid(vec![atom("k", Cmp::Eq, val(format!("{i}")))], Re::All)), Ok(()));
    }
    assert_eq!(p.rule(&forbid(vec![], Re::All)), Err(Error::TooBig));
    let count = |i: usize| Tail::Count { n: 1, test: is(&format!("f{i}"), Cmp::Gt, val(0u64)), reset: Test::False, within: None };
    let mut p = Policy::default();
    let wide = Tail::Or((0..=caps.leaves).map(count).collect());
    assert_eq!(p.rule(&forbid(vec![], wide)), Err(Error::TooBig));
    let same = Tail::Or((0..=caps.leaves).map(|_| count(0)).collect());
    assert_eq!(p.rule(&forbid(vec![], same)), Ok(()));
}
