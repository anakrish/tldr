//! junco half of the side-by-side benchmark (see `junco-oracle/bench.sh`).
//!
//!   junco-side bench <workload> [trace|validator|validator-nocache]
//!   junco-side genlock <seed> <len>     junco's own lock-policy history generator, one record per line
//!
//! Engines: `trace` = retained `TracePolicy` (or the `jpack` policy) over a `History`: commit is
//! `History::push`, decide is `decide(&history, candidate)` (cursor cache on). `validator` /
//! `validator-nocache` = `Validator::check` (decide + append on grant, one call, timed as `check`),
//! with the 16-cursor cache on / off (jpe cache_ab `ab`); they accept only `k` ops.
//! Only engine calls are timed; parsing, history clones for cold decides and IO are not.

use std::sync::Arc;
use std::time::Instant;

use history_semantics::{PolicyDecision, TracePolicy, TraceRule, Validator};
use history_store::{History, Store};
use history_syntax::Record;
use junco_policy::{Action, LockPolicy};

fn proc_kb(field: &str) -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with(field))
                .and_then(|l| l.split_whitespace().nth(1).and_then(|n| n.parse().ok()))
        })
        .unwrap_or(0)
}

fn summary(kind: &str, xs: &mut [u64]) -> String {
    if xs.is_empty() {
        return format!("op={kind} n=0");
    }
    xs.sort_unstable();
    let q = |p: f64| xs[((xs.len() as f64 - 1.0) * p).round() as usize];
    let total: u64 = xs.iter().sum();
    format!(
        "op={kind} n={} median={} p90={} p99={} max={} total={total}",
        xs.len(),
        q(0.5),
        q(0.9),
        q(0.99),
        xs[xs.len() - 1]
    )
}

fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3))
}

fn diag(_: &Record) -> (String, Vec<String>) {
    ("bench".into(), Vec::new())
}

enum Engine {
    Trace(TracePolicy),
    Lock(LockPolicy),
    Validator(Validator),
}

#[derive(Default)]
struct Times {
    commit: Vec<u64>,
    decide: Vec<u64>,
    cold: Vec<u64>,
    check: Vec<u64>,
}

fn verdict(d: Result<PolicyDecision, impl std::fmt::Debug>) -> u8 {
    match d {
        Ok(PolicyDecision::Grant) => b'A',
        Ok(PolicyDecision::Deny { .. }) => b'D',
        Err(_) => b'E',
    }
}

pub fn bench(path: &str, engine: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let (mut rules, mut jpack, mut ops) = (Vec::new(), None, Vec::new());
    for line in text.lines() {
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        let (cmd, rest) = line.split_once(' ').unwrap_or((line, ""));
        match cmd {
            "rule" => rules.push(crate::rule(&crate::parse(rest)?)?),
            "jpack" => jpack = Some(rest.to_string()),
            "c" | "d" | "k" | "x" => ops.push((cmd.as_bytes()[0], crate::record(rest)?)),
            _ => return Err(format!("bad line {line}")),
        }
    }
    let base = proc_kb("VmRSS");
    let store = Arc::new(Store::new(8).map_err(|e| format!("{e:?}"))?);
    let t = Instant::now();
    let mut eng = match (engine, &jpack) {
        ("trace", Some(p)) if p == "lock" => {
            Engine::Lock(LockPolicy::new(store.clone()).map_err(|e| format!("{e:?}"))?)
        }
        ("trace", Some(p)) => return Err(format!("unknown jpack {p}")),
        ("trace", None) => Engine::Trace(
            TracePolicy::new(store.clone(), rules.into_iter().map(|r| TraceRule::new(r, diag)))
                .map_err(|e| format!("compile: {e:?}"))?,
        ),
        ("validator" | "validator-nocache", None) => {
            let mut b = Validator::builder(store.clone());
            for r in rules {
                b.add_rule(r).map_err(|e| format!("compile: {e:?}"))?;
            }
            Engine::Validator(if engine == "validator" {
                b.finish().map_err(|e| format!("{e:?}"))?
            } else {
                b.finish_without_cursor_cache().map_err(|e| format!("{e:?}"))?
            })
        }
        _ => return Err(format!("engine {engine} not applicable to this workload")),
    };
    let load = t.elapsed().as_nanos();
    if matches!(eng, Engine::Validator(_)) && ops.iter().any(|(k, _)| *k != b'k') {
        return Err("validator engines take only k (check) ops".into());
    }
    let mut history = History::new(store.clone()).map_err(|e| format!("{e:?}"))?;
    let mut ts = Times::default();
    let mut verdicts = Vec::new();
    for (kind, r) in ops {
        match (&mut eng, kind) {
            (Engine::Validator(v), _) => {
                let t = Instant::now();
                let d = v.check(junco_core::Request::new(r, ()));
                ts.check.push(t.elapsed().as_nanos() as u64);
                verdicts.push(match d {
                    Ok(d) if d.is_grant() => b'A',
                    Ok(_) => b'D',
                    Err(_) => b'E',
                });
            }
            (_, b'c') => {
                let t = Instant::now();
                let res = history.push(r);
                ts.commit.push(t.elapsed().as_nanos() as u64);
                res.map_err(|e| format!("push: {e:?}"))?;
            }
            (e, b'd' | b'k') => {
                let t = Instant::now();
                let v = match e {
                    Engine::Trace(p) => verdict(p.decide(&history, &r)),
                    Engine::Lock(p) => verdict(p.decide(&history, &r)),
                    Engine::Validator(_) => unreachable!(),
                };
                let dt = t.elapsed().as_nanos() as u64;
                ts.decide.push(dt);
                verdicts.push(v);
                if kind == b'k' {
                    let mut ct = 0;
                    if v == b'A' {
                        let t = Instant::now();
                        let res = history.push(r);
                        ct = t.elapsed().as_nanos() as u64;
                        ts.commit.push(ct);
                        res.map_err(|e| format!("push: {e:?}"))?;
                    }
                    ts.check.push(dt + ct);
                }
            }
            (e, b'x') => {
                let clone = history.try_clone().map_err(|e| format!("{e:?}"))?;
                let t = Instant::now();
                let v = match e {
                    Engine::Trace(p) => verdict(p.decide(&clone, &r)),
                    Engine::Lock(p) => verdict(p.decide(&clone, &r)),
                    Engine::Validator(_) => unreachable!(),
                };
                ts.cold.push(t.elapsed().as_nanos() as u64);
                verdicts.push(v);
                drop(clone);
            }
            _ => unreachable!(),
        }
    }
    let denies = verdicts.iter().filter(|v| **v == b'D').count();
    let errors = verdicts.iter().filter(|v| **v == b'E').count();
    println!(
        "engine=junco-{engine} load_ns={load} rss_base_kb={base} rss_peak_kb={} verdicts={} denies={denies} errors={errors} hash={:016x}",
        proc_kb("VmHWM"),
        verdicts.len(),
        fnv(&verdicts)
    );
    for (k, xs) in [("commit", &mut ts.commit), ("decide", &mut ts.decide), ("decide_cold", &mut ts.cold), ("check", &mut ts.check)] {
        if !xs.is_empty() {
            println!("{}", summary(k, xs));
        }
    }
    Ok(())
}

/// junco's own `granted_history` (fuzz/src/lib.rs), as wire records.
pub fn genlock(seed: u64, len: usize) -> Result<(), String> {
    use lock_policy_harness::{BYTES_PER_EVENT, entropy, granted_history, lock_parts};
    let h = granted_history(&entropy(seed, len * BYTES_PER_EVENT), len).map_err(|e| format!("{e:?}"))?;
    let mut out = String::new();
    for r in h.as_slice() {
        let (p, a, f) = lock_parts(r);
        let a = match a {
            Action::Read => "read",
            Action::Edit => "edit",
            Action::Release => "release",
            Action::Remove => "remove",
        };
        out.push_str(&format!("#action=s:{a},principal=i:{},resource=i:{}\n", p.0, f.0));
    }
    print!("{out}");
    Ok(())
}
