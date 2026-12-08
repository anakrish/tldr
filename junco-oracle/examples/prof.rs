//! Profiling aid: replay a workload's commits and decides `REPS` times (no timing, no harness).
use tldr::{Caps, Event, Policy};
use junco_oracle::{Workload, from_record, untranslate};

fn main() -> Result<(), String> {
    let path = std::env::args().nth(1).ok_or("usage: prof <workload.wl>")?;
    let reps: usize = std::env::var("REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(20);
    let w = Workload::parse(&std::fs::read_to_string(path).map_err(|e| e.to_string())?)?;
    let rules = w.rules.iter().map(|r| untranslate(r)).collect::<Result<Vec<_>, _>>()?;
    let ops = (w.ops.iter().enumerate())
        .map(|(n, (k, r))| Ok((*k, Event { ts: n as u64 + 1, seq: n as u64 + 1, rec: from_record(r)? })))
        .collect::<Result<Vec<_>, String>>()?;
    for _ in 0..reps {
        let mut p = Policy::new(Caps::default());
        for r in &rules {
            p.rule(r).map_err(|e| format!("{e:?}"))?;
        }
        for (k, e) in &ops {
            if *k == b'c' {
                p.commit(e).map_err(|e| format!("{e:?}"))?;
            } else {
                let _ = p.decide(e);
            }
        }
    }
    Ok(())
}
