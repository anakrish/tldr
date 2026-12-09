//! Differential test: the summary engine against a naive evaluator that keeps the whole history.
#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::std_instead_of_core,
    clippy::std_instead_of_alloc,
    clippy::collapsible_if,
    clippy::arithmetic_side_effects,
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]
use tldr::*;
use std::collections::{BTreeMap, BTreeSet};
mod model;
use model::*;

/// `streams` streams of `len` events: the policy packs plus two random rules each.
fn run(seed: u64, streams: usize, len: u64, caps: Caps, check: bool) -> [usize; 7] {
    let (mut n, mut g) = ([0usize; 7], Rng(seed));
    for _ in 0..streams {
        let mut rules = packs();
        rules.push(rand_rule(&mut g));
        rules.push(rand_rule(&mut g));
        stream(&mut g, rules, len, caps, check, &mut n, &format!("seed {seed}"));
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
            leaves: 16,
            rules: 64,
            bytes: 1 << 16,
        },
        true,
    );
    assert!(u > 0, "tight key budgets should produce some Uncertified");
}

#[test]
fn reference_paths_only_descend_through_objects() {
    for (value, rhs, matches) in [
        (Value::from(vec![Value::from(7u64)]), 7u64, false),
        (Value::from(BTreeSet::from([Value::from(0u64)])), 0, false),
        (Value::from(BTreeMap::from([(Value::from(0u64), Value::from(7u64))])), 7, true),
    ] {
        let a = Atom {
            path: vec![Value::from("v"), Value::from(0u64)],
            cmp: Cmp::Eq,
            op: val(rhs),
        };
        let e = Event {
            ts: 0,
            seq: 0,
            rec: Value::from(BTreeMap::from([(Value::from("v"), value)])),
        };
        assert_eq!(holds(&a, &e, &Env::new()), Some(matches));
        let mut p = Policy::default();
        p.rule(&Rule { mode: Mode::Forbid, head: vec![a], tail: Re::All.into() }).unwrap();
        let expected = if matches { Verdict::Deny(0, None, None) } else { Verdict::Allow };
        assert_eq!(p.decide(&e), Ok(expected));
    }
}

#[test]
fn reference_compound_ordering_is_undecided() {
    for (left, right) in [
        (Value::from_json_str("[0]").unwrap(), Value::from_json_str("[1]").unwrap()),
        (Value::from(BTreeSet::from([Value::from(0u64)])), Value::from(BTreeSet::from([Value::from(1u64)]))),
        (Value::from_json_str(r#"{"k":0}"#).unwrap(), Value::from_json_str(r#"{"k":1}"#).unwrap()),
    ] {
        let e = Event {
            ts: 0,
            seq: 0,
            rec: Value::from(BTreeMap::from([(Value::from("v"), left)])),
        };
        for cmp in [Cmp::Lt, Cmp::Le, Cmp::Gt, Cmp::Ge] {
            let a = atom("v", cmp, val(right.clone()));
            assert_eq!(holds(&a, &e, &Env::new()), None);
            let mut p = Policy::default();
            p.rule(&Rule { mode: Mode::Forbid, head: vec![a], tail: Re::All.into() }).unwrap();
            assert_eq!(p.decide(&e), Ok(Verdict::Uncertified(0, Why::Type)));
        }
        assert_eq!(holds(&atom("v", Cmp::Eq, val(right)), &e, &Env::new()), Some(false));
    }
}
