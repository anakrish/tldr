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
