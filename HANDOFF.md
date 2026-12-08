# Handoff: resuming TL;DR work on another machine

## Layout to copy

The build uses sibling folders through relative paths, so keep them side by side:

```
repos/
  junco-alt-take1/        this repo (tldr)
  regorus-optional-vstd/  regorus branch `optional-vstd`: tldr's Cargo.toml needs it
  junco-policy-main/      junco (read-only reference): junco-oracle/junco-side and benchmark data
```

Skip build output when copying (about 3.5 GB):

```sh
rsync -a --exclude target --exclude fuzz/target repos/junco-alt-take1 repos/regorus-optional-vstd repos/junco-policy-main <dest>/repos/
```

The regorus branch is not pushed. A patch of its two commits is at `regorus-optional-vstd.patch`
next to these folders, if you would rather rebuild that checkout from upstream regorus (`git am`).

## Checks (run heavy jobs one at a time)

```sh
cargo clippy --all-targets && cargo test --release          # 9 test binaries
cd fuzz && cargo +nightly fuzz run model -- -fork=12 -max_total_time=1800 -max_len=1024 -timeout=10 -rss_limit_mb=2048 -ignore_crashes=1
cargo kani                                                  # 3 proofs; cap memory (systemd-run -p MemoryMax=40G)
cd junco-oracle && ./bench.sh                               # regenerates BENCH.md (about 2 min)
junco-oracle/target/release/bench model <workload.wl>       # tldr vs the full-history model
```

## State (2026-12-08)

- Audits recorded in AUDIT.md. The latest pass covered refusals driven by history, not by the
  state currently needed (D1, N1, N2: fixed with regression tests), plus N3 (documented) and P1
  (load/commit regressions from the earlier robustness work: fixed).
- Benchmarks: tldr's total is lower on 197 of 212 workloads (median 2.2x, up to ~4,450x where
  junco answers). It is slower on commit-heavy agentdojo (0.5-0.7x), which is structural.
- The 6 workloads where junco errors (match-hog, shape-concat-star-k256,
  shape-intersect-not-k256, compile-hog-k512, cliff-union-k1024): tldr matches the reference
  model on all 520 decisions.

## Next (correctness first, to make the case for the approach)

1. Check every benchmark workload against the reference model (`bench model`). The brute-force
   model takes over 2 minutes on the largest histories (churn, L16385 and above), so either make
   the model incremental or cap the history per workload. Started, then stopped: it would take hours.
2. A long-stream liveness test: few live keys or states means no `Full` (generalizes D1/N1/N2).
3. A `check.sh` gate: tests, liveness, fuzz smoke, and a benchmark comparison against a baseline.
4. Deferred: M2 (witness merge test), concatenations of 1024+ parts (`TooBig`), an eager-only
   mode, a bit-parallel NFA, Lean proofs of the merge/forget lemmas, an independent value order in
   the model.
