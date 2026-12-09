//! A harness that keeps its own log can rebuild any policy state by replaying it: verdicts are a
//! pure function of the rules and the events, and a cloned policy continues exactly as the
//! original. This is how late events, new rules and what-if questions are answered.
#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::std_instead_of_core,
    clippy::std_instead_of_alloc,
    clippy::arithmetic_side_effects,
    clippy::as_conversions,
    clippy::cast_possible_truncation
)]
use tldr::*;
mod model;
use model::*;

fn load(rules: &[Rule], caps: Caps) -> Policy {
    let mut p = Policy::new(caps);
    for r in rules {
        // Under tight caps some rules are refused at load; the same ones on every load.
        let _ = p.rule(r);
    }
    p
}

fn sweep(seed: u64, streams: usize, len: u64, caps: Caps) -> usize {
    let (mut g, mut uncertified) = (Rng(seed), 0);
    for s in 0..streams {
        let mut rules = packs();
        rules.push(rand_rule(&mut g));
        rules.push(rand_rule(&mut g));
        let mut ts = 0;
        let log: Vec<Event> = (0..len)
            .map(|seq| {
                ts += g.below(3);
                event(&mut g, ts, seq)
            })
            .collect();
        let tag = format!("seed {seed} stream {s}");

        // The live run, with a checkpoint before every event.
        let mut live = load(&rules, caps);
        let mut marks = Vec::new();
        let want: Vec<Result<Verdict, Error>> = log
            .iter()
            .map(|e| {
                marks.push(live.clone());
                live.check(e)
            })
            .collect();
        uncertified += want.iter().filter(|v| matches!(v, Ok(Verdict::Uncertified(..)))).count();

        // A fresh replay gives the same verdicts.
        let mut fresh = load(&rules, caps);
        for (i, e) in log.iter().enumerate() {
            assert_eq!(fresh.check(e), want[i], "{tag}: fresh replay differs at {i}");
        }

        // Every checkpoint continues exactly as the live run did.
        let k = g.below(len) as usize;
        let mut from = marks[k].clone();
        for (i, e) in log.iter().enumerate().skip(k) {
            assert_eq!(from.check(e), want[i], "{tag}: checkpoint {k} differs at {i}");
        }

        // A late event: the harness ran without event `k`, then inserts it and replays from the
        // last checkpoint before it, which matches the run that had it on time.
        let mut gap = load(&rules, caps);
        let mut before = None;
        for (i, e) in log.iter().enumerate() {
            if i == k {
                before = Some(gap.clone());
            } else {
                let _ = gap.check(e);
            }
        }
        let mut redo = before.unwrap();
        for (i, e) in log.iter().enumerate().skip(k) {
            assert_eq!(redo.check(e), want[i], "{tag}: late event {k} differs at {i}");
        }
    }
    uncertified
}

#[test]
fn replay_and_checkpoints_are_exact() {
    sweep(0x5eed, 1500, 12, Caps::default());
}

#[test]
fn replay_is_exact_under_tight_caps() {
    let caps = Caps {
        keys: 6,
        states: 64,
        count: 4,
        depth: 64,
        leaves: 16,
        rules: 64,
        bytes: 1 << 16,
    };
    let u = sweep(7, 1500, 12, caps);
    assert!(u > 0, "tight caps should exercise Uncertified");
}
