//! junco's lock-policy fuzz oracle (`fuzz/src/oracle.rs`), ported: a modelled file tree decides,
//! from content alone, whether a granted history ever made one principal's knowledge of a file
//! wrong behind its back. TL;DR, running junco's lock policy, decides random candidates; every
//! granted history must be surprise-free. A control run without the policy must find surprises,
//! so the oracle is known to bite.
#![allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::panic)]
use std::collections::BTreeMap;
use junco_oracle::lock_rules;
use tldr::{Event, Policy, Value, Verdict};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Read,
    Edit,
    Release,
    Remove,
}
const ACTIONS: [(Action, &str); 4] =
    [(Action::Read, "read"), (Action::Edit, "edit"), (Action::Release, "release"), (Action::Remove, "remove")];

/// The oracle, as in junco: content versions per file (`None`: removed; an edit at step `i`
/// stamps `i + 1`), and per (viewer, file) the content the viewer last learned.
fn surprise(history: &[(usize, Action, usize)]) -> Option<String> {
    let mut files: BTreeMap<usize, Option<u64>> = BTreeMap::new();
    let mut views: BTreeMap<(usize, usize), Option<u64>> = BTreeMap::new();
    for (i, &(who, act, file)) in history.iter().enumerate() {
        let before = *files.get(&file).unwrap_or(&Some(0));
        let after = match act {
            Action::Edit => Some(i as u64 + 1),
            Action::Remove => None,
            Action::Read | Action::Release => before,
        };
        if after != before {
            for (&(viewer, viewed), &seen) in &views {
                if viewed == file && viewer != who && seen == before {
                    return Some(format!("step {i}: agent{who} {act:?} file{file}, last seen by agent{viewer}"));
                }
            }
        }
        // A read hands the file over: every other view of it is superseded.
        if act == Action::Read {
            views.retain(|&(_, viewed), _| viewed != file);
        }
        match act {
            Action::Read | Action::Edit => {
                views.insert((who, file), after);
            }
            Action::Release | Action::Remove => {
                views.remove(&(who, file));
            }
        }
        files.insert(file, after);
    }
    None
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ z >> 31) % n
    }
}

fn record(who: usize, act: &str, file: usize) -> Value {
    let m: BTreeMap<Value, Value> = [
        (Value::from("principal"), Value::from(who as u64)),
        (Value::from("action"), Value::from(act)),
        (Value::from("resource"), Value::from(file as u64)),
    ]
    .into();
    Value::from(m)
}

/// Runs `traces` random traces of `steps` candidates over `agents` agents and `files` files.
/// With `guard`, TL;DR's lock policy gates each candidate; returns (grants, denials, surprises).
fn run(seed: u64, traces: usize, steps: u64, agents: u64, files: u64, guard: bool) -> (usize, usize, usize) {
    let (mut g, mut grants, mut denials, mut surprises) = (Rng(seed), 0, 0, 0);
    for t in 0..traces {
        let mut p = Policy::default();
        lock_rules().iter().for_each(|r| p.rule(r).unwrap());
        let mut granted = Vec::new();
        for seq in 0..steps {
            let (who, file) = (g.below(agents) as usize, g.below(files) as usize);
            let (act, name) = ACTIONS[g.below(4) as usize];
            let e = Event { ts: seq, seq, rec: record(who, name, file) };
            let allow = !guard || p.check(&e).unwrap() == Verdict::Allow;
            if allow {
                granted.push((who, act, file));
                grants += 1;
            } else {
                denials += 1;
            }
        }
        if let Some(s) = surprise(&granted) {
            assert!(!guard, "seed {seed} trace {t}: the lock policy granted a surprise: {s}\n{granted:?}");
            surprises += 1;
        }
    }
    (grants, denials, surprises)
}

#[test]
fn lock_policy_grants_no_surprises() {
    for (seed, agents, files) in [(1, 2, 1), (2, 3, 2), (3, 3, 4), (4, 5, 3)] {
        let (grants, denials, _) = run(seed, 3000, 40, agents, files, true);
        assert!(grants > 10_000 && denials > 10_000, "trivial run: {grants} grants, {denials} denials");
    }
}

#[test]
fn oracle_finds_surprises_without_the_policy() {
    let (_, _, surprises) = run(5, 1000, 40, 3, 2, false);
    assert!(surprises > 500, "the oracle should catch unguarded traces: {surprises}");
}
