//! Metamorphic tests: relations between two runs of the engine that hold whatever the rule,
//! so they check the engine without trusting the reference model.
//!
//! - Renaming every string consistently (order-preserving) changes no verdict.
//! - `Forbid t` and `Require ¬t` give the same verdicts.
//! - Widening a counter's window never turns a denial by `Forbid count` into an allow.
//! - `check` equals `decide` followed by `commit` when allowed.
//! - `decide` has no effect: deciding twice, or not at all, changes nothing later.
#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::std_instead_of_core,
    clippy::std_instead_of_alloc,
    clippy::arithmetic_side_effects,
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]
mod model;
use model::*;
use std::collections::BTreeMap;
use tldr::*;

/// Verdict kind only: witnesses may legitimately differ between equivalent rules.
fn kind(v: &Result<Verdict, Error>) -> &'static str {
    match v {
        Ok(Verdict::Allow) => "allow",
        Ok(Verdict::Deny(..)) => "deny",
        Ok(Verdict::Uncertified(..)) => "uncertified",
        Err(_) => "error",
    }
}

/// Prefixing every string with "x" keeps their relative order and equalities.
fn rename(v: &Value) -> Value {
    match v {
        Value::String(s) => Value::from(format!("x{s}")),
        Value::Object(_) => {
            let m: BTreeMap<Value, Value> = v
                .as_object()
                .unwrap()
                .iter()
                .map(|(k, x)| (k.clone(), rename(x)))
                .collect();
            Value::from(m)
        }
        _ => v.clone(),
    }
}
fn rn_atom(a: &Atom) -> Atom {
    let op = match &a.op {
        Op::Const(c) => Op::Const(rename(c)),
        o => o.clone(),
    };
    Atom { path: a.path.clone(), cmp: a.cmp, op }
}
fn rn_test(t: &Test) -> Test {
    match t {
        Test::Atom(a) => Test::Atom(rn_atom(a)),
        Test::And(ts) => Test::And(ts.iter().map(rn_test).collect()),
        Test::Or(ts) => Test::Or(ts.iter().map(rn_test).collect()),
        t => t.clone(),
    }
}
fn rn_re(r: &Re) -> Re {
    match r {
        Re::Test(t) => Re::Test(rn_test(t)),
        Re::Union(v) => Re::Union(v.iter().map(rn_re).collect()),
        Re::Concat(v) => Re::Concat(v.iter().map(rn_re).collect()),
        Re::Inter(v) => Re::Inter(v.iter().map(rn_re).collect()),
        Re::Star(r) => Re::Star(Box::new(rn_re(r))),
        Re::Not(r) => Re::Not(Box::new(rn_re(r))),
        r => r.clone(),
    }
}
fn rn_tail(t: &Tail) -> Tail {
    match t {
        Tail::Re(r) => Tail::Re(rn_re(r)),
        Tail::Count { n, test, reset, within } => Tail::Count {
            n: *n,
            test: rn_test(test),
            reset: rn_test(reset),
            within: *within,
        },
        Tail::And(v) => Tail::And(v.iter().map(rn_tail).collect()),
        Tail::Or(v) => Tail::Or(v.iter().map(rn_tail).collect()),
        Tail::Not(t) => Tail::Not(Box::new(rn_tail(t))),
    }
}
fn rn_rule(r: &Rule) -> Rule {
    Rule { mode: r.mode, head: r.head.iter().map(rn_atom).collect(), tail: rn_tail(&r.tail) }
}
/// Widens every counter's window by `k`.
fn widen(t: &Tail, k: u64) -> Tail {
    match t {
        Tail::Count { n, test, reset, within } => Tail::Count {
            n: *n,
            test: test.clone(),
            reset: reset.clone(),
            within: within.map(|w| w + k),
        },
        Tail::And(v) => Tail::And(v.iter().map(|t| widen(t, k)).collect()),
        Tail::Or(v) => Tail::Or(v.iter().map(|t| widen(t, k)).collect()),
        Tail::Not(t) => Tail::Not(Box::new(widen(t, k))),
        t => t.clone(),
    }
}

fn load(rules: &[Rule]) -> Option<Policy> {
    let mut p = Policy::default();
    rules.iter().all(|r| p.rule(r).is_ok()).then_some(p)
}

/// Runs `streams` random streams; `f` gets the rules, the events, and the stream's tag.
fn each_stream(seed: u64, streams: usize, len: u64, mut f: impl FnMut(&[Rule], &[Event], &str)) {
    let mut g = Rng(seed);
    for s in 0..streams {
        let mut rules = vec![rand_rule(&mut g), rand_rule(&mut g)];
        let packs = packs();
        rules.push(packs[g.below(packs.len() as u64) as usize].clone());
        let mut ts = 0;
        let evs: Vec<Event> = (0..len)
            .map(|seq| {
                ts += g.below(3);
                event(&mut g, ts, seq)
            })
            .collect();
        f(&rules, &evs, &format!("seed {seed} stream {s}"));
    }
}

#[test]
fn renaming_strings_changes_no_verdict() {
    each_stream(11, 3000, 16, |rules, evs, tag| {
        let renamed: Vec<Rule> = rules.iter().map(rn_rule).collect();
        let (Some(mut a), Some(mut b)) = (load(rules), load(&renamed)) else { return };
        for e in evs {
            let f = Event { ts: e.ts, seq: e.seq, rec: rename(&e.rec) };
            let (va, vb) = (a.decide(e), b.decide(&f));
            assert_eq!(va, vb, "{tag}: {e:?}");
            assert_eq!(a.commit(e).is_ok(), b.commit(&f).is_ok(), "{tag}: {e:?}");
        }
    });
}

#[test]
fn forbid_equals_require_not() {
    each_stream(12, 3000, 16, |rules, evs, tag| {
        for r in rules {
            let dual = Rule { mode: Mode::Require, head: r.head.clone(), tail: Tail::Not(Box::new(r.tail.clone())) };
            let r = Rule { mode: Mode::Forbid, ..r.clone() };
            let (Some(mut a), Some(mut b)) = (load(std::slice::from_ref(&r)), load(&[dual])) else { continue };
            for e in evs {
                assert_eq!(kind(&a.decide(e)), kind(&b.decide(e)), "{tag}: {r:?}\n{e:?}");
                assert_eq!(a.commit(e).is_ok(), b.commit(e).is_ok(), "{tag}: {e:?}");
            }
        }
    });
}

#[test]
fn wider_windows_never_lift_a_forbid_count_denial() {
    let (mut g, mut denied) = (Rng(99), 0);
    each_stream(13, 3000, 16, |_, evs, tag| {
        let n = 1 + g.below(3) as usize;
        let t = rand_test(&mut g);
        let count = |w| Tail::Count { n, test: t.clone(), reset: Test::False, within: Some(w) };
        let w = g.below(5);
        let head = vec![atom("principal", Cmp::Eq, var("p"))];
        let narrow = Rule { mode: Mode::Forbid, head: head.clone(), tail: count(w) };
        let wide = Rule { mode: Mode::Forbid, head, tail: widen(&narrow.tail, 1 + g.below(5)) };
        let (Some(mut a), Some(mut b)) = (load(std::slice::from_ref(&narrow)), load(&[wide])) else { return };
        for e in evs {
            if kind(&a.decide(e)) == "deny" {
                assert_eq!(kind(&b.decide(e)), "deny", "{tag}: {narrow:?}\n{e:?}");
                denied += 1;
            }
            // A refused commit (an undecided field) must be refused by both.
            assert_eq!(a.commit(e).is_ok(), b.commit(e).is_ok(), "{tag}: {e:?}");
        }
    });
    assert!(denied > 100, "too few denials to exercise windows: {denied}");
}

#[test]
fn check_is_decide_then_commit_and_decide_is_pure() {
    each_stream(14, 3000, 16, |rules, evs, tag| {
        let (Some(mut a), Some(mut b), Some(mut c)) = (load(rules), load(rules), load(rules)) else { return };
        for e in evs {
            // `a`: check. `b`: decide twice, then commit when allowed. `c`: commit when `b` allowed,
            // never deciding.
            let va = a.check(e).unwrap();
            let vb = b.decide(e).unwrap();
            assert_eq!(b.decide(e).unwrap(), vb, "{tag}: decide is not repeatable");
            let vb = if vb == Verdict::Allow {
                match b.commit(e) {
                    Ok(()) => Verdict::Allow,
                    Err(Error::Full(i, w)) => Verdict::Uncertified(i, w),
                    Err(x) => panic!("{tag}: {x:?}"),
                }
            } else {
                vb
            };
            assert_eq!(va, vb, "{tag}: {e:?}");
            if vb == Verdict::Allow {
                c.commit(e).unwrap();
            }
        }
        // Undecided `c` saw the same history: it must agree on a final probe.
        if let Some(e) = evs.last() {
            let probe = Event { ts: e.ts, seq: e.seq + 1, rec: e.rec.clone() };
            assert_eq!(a.decide(&probe), c.decide(&probe), "{tag}: decide had an effect");
        }
    });
}
