# TL;DR audit

Findings against [SEMANTICS.md](SEMANTICS.md). Each fixed finding has a regression test in
`tests/regressions.rs`.

## Phase 1: semantics (2026-12-08)

The semantics were written down from the code, the reference model and junco. Each uncertain
point was then checked with a probe against the engine.

| # | Severity | Finding | Status |
|---|---|---|---|
| F1 | Low (API) | `Error::Full(i, _)` numbered rules by position among *distinct* rules. Verdicts number them in the order added, so the two disagreed once a duplicate rule was added. | Fixed: `refused_commits_number_rules_as_verdicts_do` |
| F2 | **High (wrong answer)** | A head order comparison against a *variable* bound to a value of another type (`amt > x`, with `x = "3"`) was taken as false. The rule did not apply, and the event was **allowed**. Against a constant the same comparison was correctly `Uncertified(Type)`. | Fixed: `head_order_against_a_variable_of_another_type_is_uncertified` |
| F4 | **High (wrong answer)** | A NaN constant orders equal to every value (regorus), so a head `amount == NaN` or `amount >= NaN` matched every number and **denied**. In a tail the same constant failed as a spurious `TooBig`. Infinite constants were accepted, though fields holding them are absent. Found by the phase 2 generators. | Fixed: non-finite constants are refused at load (`Error::NonFinite`); `non_finite_constants_are_refused` |
| F3 | Info (documented) | An event whose field cannot be ordered against a rule's constant (`amt: "x"` for `amt > 3`) can never be committed (`Full(rule, Type)`). There is no exact summary of an undecided fact, so this is by design. It is now stated in SEMANTICS.md. | Documented |

### Coverage gaps (closed in phase 2, step 1)

The reference model generated none of the following; it now does, with three-valued
semantics. In the model, an undecided test on a *committed* event is a failure: the engine must
never record what it cannot summarize.

1. **Field kinds:** NaN and `±∞` fields, `null`, booleans, floats (`n.0` and `n.5`), numbers as
   strings, a nested `meta.lvl`, and `meta` as a non-object.
2. **Cross-type order comparisons:** undecided in the model (`None`), expected `Uncertified(Type)`.
3. **Heads:** constant atoms, order comparisons against constants of every kind, a repeated
   variable (`owner != p`), an order comparison against a variable (`amount cmp l`), and
   shuffled atom order.
4. **Several rules in one policy:** every stream also runs all its rules, plus a duplicate, in
   one policy, with a shared history. The model computes the combined verdict (first certain
   denial, else first undecided rule, else allow), and the engine must match it, rule index
   included.
5. **Ordering:** `events_must_arrive_in_order`.
6. **Expiry:** already exact in the model (`expired` is checked against a history where the
   event has not expired).

Sweep: seeds 0–8 (3,000 streams of 20 events) and seeds 9–14 (20,000 streams of 20 events), for
16.8M decisions. All match: 0 unexpected `Uncertified`, every witness and expiry exact, and
every undecided head (177,041 on seeds 9–14) uncertified.

## Phase 2: correctness

| Check | Result |
|---|---|
| Gaps 1–6 closed in the reference model and generators | Done; found F4 |
| Metamorphic (`tests/metamorphic.rs`): renaming values; `Forbid r` ≡ `Require ¬r`; widening a window never lifts a count denial; `check` = `decide` then `commit`, and `decide` is pure | Pass |
| junco's lock-policy no-surprise oracle (`junco-oracle/tests/lock_oracle.rs`), 4 configurations | Pass: no surprises in >10k grants and >10k denials each; >500 surprises without the policy, so the oracle has teeth |
| Dogwood `expected.out`, the 9 expressible examples (`tests/dogwood.rs`) | 9/9 match |
| Coverage-guided differential fuzzing (`fuzz/`, same model as `tests/reference.rs`) | 20 workers for 25 minutes (cut short when the machine was overloaded): 13.7M executions, 4,961 coverage edges, 0 crashes, timeouts or OOMs. Ran on the build before the R1–R5 fixes. Rerun on the final build (`edf5340`), 12 workers for the full 30 minutes: 9.8M executions, 5,178 coverage edges, 0 crashes, timeouts or OOMs. |
| Independent review of SEMANTICS.md against `src/` | R1–R5 below; each reproduced before it was fixed |

| # | Severity | Finding | Status |
|---|---|---|---|
| R1 | **High (crash / hang)** | The `depth` cap counted a flat `Concat` of n parts as depth 1, but it compiles to a chain n deep. Load overflowed the stack at n = 200,000, and took time ~n⁴ for smaller n (1,000 parts: >120 s). Derivative work was unmetered. | Fixed: a concatenation counts its length toward `depth`; derivatives are memoized per step; work (derivative steps, nodes built, set elements) is metered per transition and for the eager build. Past the eager budget the table is built lazily; a transition past its budget is refused like a state cap. `long_concatenations_are_refused_or_cheap` |
| R2 | Medium (wrong answer, unusual input) | Paths stepped into arrays (by index) and sets (by element) through regorus indexing. SEMANTICS.md says a step into a non-object is absent, and tails (merge join) already treated it that way, so a head and a tail could see different values for one path. | Fixed: `field` steps into objects only. `paths_do_not_step_into_arrays_or_sets` |
| R3 | Low (spurious refusals) | Bulk advances could make branches the event did not name equal to their else branch, but only named branches were compared. Distinct keys therefore filled `keys` (refused at commit 25 under a cap of 50 though 2 cells differed). | Fixed: before refusing with `KeyCap`, `compact` rebuilds the union-finds and drops branches equal to their else branch (at most once per growth). It ran 5,486 times (693 reclaiming) in one tight-cap sweep, all agreeing with the model. `converged_branches_do_not_fill_the_key_cap` |
| R4 | Info (spec gap) | `expired` was not reported when a later commit had already forgotten the expired event, or when the verdict would flip only if two events still counted. | Documented: `expired` is exact when given, and best effort. Keeping forgotten events would cost memory on every counter. `expired_is_exact_when_given` |
| R5 | Low (spec gap) | Order comparisons of arrays, sets and objects were decided by regorus's order on their elements, including across element types. | Fixed: such comparisons are undecided, like comparisons across types. `ordering_compound_values_is_never_decided` |
| F5 | Medium (slow load) | Found by `tests/adversarial.rs`: a rule with 40,000 constants took 30 s to load (atoms interned by linear scan, and the class enumeration unmetered). | Fixed: atoms are indexed by a map, and class enumeration is metered (refused as `TooBig`). |

Reviewer found nothing in: the wake index, union-find advance/split/same/lift, counter order and
window, three-valued evaluation, number equality across representations, signature width and
lazy tables, and the `keys`, `states` and `count` caps.

## Phase 3: robustness

| Check | Result |
|---|---|
| Arithmetic and cast lints (`arithmetic_side_effects`, `as_conversions`, `cast_possible_truncation`, `cast_sign_loss`, `cast_possible_wrap`) | 108 sites fixed, lints now `deny` in Cargo.toml with no `#[allow]` in `src/`. The real findings are L1–L4. Cost: under 1% instructions on sampled workloads; identical verdicts on 24 workloads. |
| Adversarial rules and inputs (`tests/adversarial.rs`) | Exponential automata, 100k-deep and 100k-wide rules, key floods, 1 MiB values, 10k-field records, u64-edge windows: all refused or fast. Found F5. |
| Stack at maximum depth (`tests/stack.rs`) | Six shapes at their deepest loadable form, 300 commits each, fit `depth` × 512 bytes. Measured need is under 384 KiB at ~1020 levels, about 30% margin over the documented budget. |
| Kani harnesses (`src/proofs.rs`, `rule::proofs`) | Proven for all inputs: an atom reads only its mask bits (so the class tables are exact); an atom on a field holding "none of its constants" is false (the wake index's premise); class enumeration visits every submask once. A ring-vs-full-history harness could not be checked: CBMC ran out of memory, or past 20 minutes, modelling `VecDeque` even at 3 events. That property stays covered differentially (reference sweeps, fuzzing). |
| Mutation testing (149 mutants of comparisons, boolean operators, min/max, `true`/`false`, `±1`) | 104 killed (70%). Of the 45 survivors: 4 are in Kani-only code; 15 move a budget or cap check by one (`>` vs `>=`); 14 only cost speed or memory (skipped simplifications, extra splits, less pruning, `changed` flags); 10 are equivalent (in-range `.get` fallbacks, guarded or unreachable branches, trie level order). 1 was a real gap (M1); 1 is a weak spot (M2). |

| # | Severity | Finding | Status |
|---|---|---|---|
| M1 | Test gap | Weakening the signature-width check (`off > 64 \|\| …` to `&&`) survived: automata cap their classes first, but counters have no automaton, so 65 one-bit counters loaded and would shift out of the 64-bit signature. | Test added: `signatures_wider_than_64_bits_are_refused` (kills the mutant) |
| M2 | Test gap (low) | Merging two rings' reset witnesses with `min` instead of `max` survived. The model checks a witness is sufficient (the prefix up to it denies) but such merges with different reset witnesses are rarely generated. | Open: witnesses stay sound by the model's check where exercised |

| # | Severity | Finding | Status |
|---|---|---|---|
| L1 | Low (huge caps) | `(cap as u64) << 12` dropped high bits: with `caps.states` ≥ 2^52 every regex rule was refused as `TooBig`. | Fixed: saturating |
| L2 | Medium (huge caps) | `reps.len() as u32` would truncate past 2^32 signature classes (only reachable with `caps.states` > 2^32), aliasing classes and so giving wrong verdicts. | Fixed: refused as `TooBig` |
| L3 | Low (defensive) | `self.n -= cells(c)` and `2 * n + 64` could wrap if cell accounting drifted, disabling union-find rebuilds. | Fixed: saturating |
| L4 | Low (defensive) | The signature-offset accumulator could wrap in release and pass the `off > 64` check; this was masked by the atom-count check. | Fixed: saturating |
| D1 | High (permanent unavailability) | A lazily built automaton's table only grew. One key driving an exponential automaton filled a 4,096-state cap after ~2.4k events; from then on 100% of commits were refused as `Full(States)`, forever (a refused commit cannot leave its state). | Fixed: when a table fills, the states no cell holds are forgotten (terms copied to a fresh arena, union-find states renumbered) if that frees at least half; `States` now means the states held at once exceed the cap. Caught by the tight-cap differential test when the renumbering is broken. Replay and `clone` checkpoints are tested exact (`tests/replay.rs`). |
| N1 | High (permanent unavailability) | Found by the history-driven availability audit. A key's ring kept its expired window entries, and branches were compared on whole rings, so a key whose events had all left the window never merged back into the else branch. Cleanup also could not run again once time passed. Result: with a new key per event, keys=1000 and about 11 live keys, 100% of commits were refused as `KeyCap` after about 500 events, forever. | Fixed: rings are compared only on entries still counting, the merged ring drops expired entries when they differ (so `expired` stays exact or becomes `None`), and `compact` may run again once a live entry expires (`due`). Probe: 0% refused over 200k events. Test: `expired_windows_free_their_keys`. |
| N2 | Medium (permanent `States` under tight caps) | Stale union-find roots inflated the held-state count, so D1's `forget` never ran: 1 user, `states` from 100 to 600, refused from event 9 onwards, 100% forever. | Fixed: `forget` rebuilds first (at most once between commits) and the fill is retried. Probe: 0 refused for 1 or 5 users at caps 100, 250 and 600. Test: `held_states_alone_count_against_the_state_cap`. |
| N3 | Low (documented) | Near the `States` cap, commits re-derive forgotten transitions (59 µs against 2.6 µs per event, flat over 400k events), and the effective cap is half of `states` because of the halving hysteresis. | Documented in SEMANTICS.md. |
| P1 | Medium (performance regression from the audit) | Found by rerunning the benchmarks. The derivative memo added for the work budget was a `BTreeMap`, which made large rules load 3-6x slower (match-hog-k1024: 17 ms to 103 ms). Separately, when eager exploration passed `EAGER_WORK`, `Table::new` discarded the whole partial table and started over lazily, so commits re-derived what load had already built (cliff-grow-w1024: total 3.4 ms to 34 ms). | Fixed: the memo is a flat array stamped with a per-derivation counter, and the partial table is kept, since it is a valid lazy table. Loads are now at or below the first commit's (match-hog 14.7 ms, compile-hog-k2048 28 ms against 67 ms), cliff-grow's total is 3.7 ms, and the median total across the suite is unchanged. |
| R1 | High (rule bypass) | Finiteness was judged by `as_f64`, which has no value for integers beyond 2^53, so they were *absent*: `amount > 100` was false for 2^53+1. The reference model shared the check, so the differential tests agreed with the bug. | Fixed in both: only non-finite floats are absent. Test: `large_integers_are_not_absent`. |
| R2 | High (verdict changes after a refusal) | A commit refused by a later rule had already let earlier rules compact at its (later) time, forgetting window entries that still counted for decisions between the last commit and that time: Deny became Allow. | Fixed: compaction at the event's time happens on a copy that replaces the summary only if every rule takes the event; in place, summaries compact only at the last committed time, which keeps every later answer. Test: `refused_commits_change_nothing`. |
| R3 | Medium (false explanation) | `expired` restored one counter leaf at a time, so in `Not(C) or C` (two leaves) restoring one copy flipped the verdict that can never flip. | Fixed: the event is restored in every windowed counter at once; a counter whose answer then cannot be known makes the explanation `None` (three-valued). Test: `expiry_explanations_restore_every_counter`. |
| R4 | Medium (unjustified refusals) | `KeyCap` checked `cells × fan` against the cap, the worst case of any event, so an event that retires a key was refused at the cap (keys=2: every approval consumption). | Fixed: past that fast path, an exact bound on the cells the event adds; when the event may remove cells or windows expire by its time, it is tried on a copy. Commits now also lower `due` for the windows they add to (before, an entry with a shorter window could expire unnoticed, refusing an event that fits). Cost: none measured once trial copies stopped allocating on every commit (suite median 1.02x; outliers matched the previous build on rerun). Test: `state_reducing_commits_fit_at_the_cap`. |
| R5 | Low (resource leak) | A rule refused at load (e.g. `TooManyAtoms`) left its interned paths, which every later event looks up. | Fixed: truncated on refusal. Test: `refused_loads_keep_no_paths` (in `lib.rs`). |

## Phase 4: resource amplification (2026-12-08)

Found by the resource review (probes in `junco-oracle/examples/dos.rs`). Fixes were checked
against every benchmark workload: verdicts unchanged.

| # | Severity | Finding | Status |
|---|---|---|---|
| H1 | High (memory) | An `And` of L identical windowed counters kept L rings per cell: 3,200 copies held 5 GiB with 0 refusals, and 20,000 were killed by the kernel. | Fixed: equal tail parts share a leaf (now ~7 MB); distinct counters are bounded by `Caps::bytes` (`equal_tail_parts_share_a_leaf`, `the_byte_budget_bounds_counters_and_recovers`) |
| H2 | High (memory at load) | A rule's class table is accepted up to `caps.states` classes (~48 B each): 3,000 such rules held 8.2 GiB. | Fixed: tables count against `Caps::bytes`; partly built tables need room for four states (`TooBig`) |
| H6 | High (accounting) | No cap bounded the product keys × counters × `n` × 16 B, nor bytes. | Fixed: policy-wide `Caps::bytes`, checked at load and before each commit (`Why::Memory`) |
| H7 | Low (memory) | Key values were not counted: 50k keys of 16 KiB held 817 MB. | Fixed: counted against `Caps::bytes` (`the_byte_budget_counts_key_values`; past 1 GiB the probe is refused) |
| A1 | Medium (availability) | A rule could load yet be unable to step (classes near `caps.states`): up to 2,999/3,000 commits refused. | Fixed: refused at load (`TooBig`) |
| H3 | Medium (load CPU) | Loading was quadratic in rules (25,600 rules: 19.5 s). | Fixed: rules and summaries indexed, `heads` kept sorted incrementally (0.12 s) |
| H4, H5 | Low (CPU with thousands of rules) | Per-event and per-decision cost proportional to the policy size. | Open |
| A2 | Low (CPU) | The trial copy near the key cap costs Θ(summary). | Open (inherent to exact all-or-nothing refusal) |
| C1 | Cost | The byte budget costs 5-8% of commit time (≈8-30 ns per commit: bookkeeping and key-size bounds); decisions are unaffected. | Open: keep or trim |
