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

## Phase 2: correctness (planned)

- ~~Close gaps 1–6 in the reference model and generators; sweep.~~ Done (F4 found).
- An independent reviewer reads SEMANTICS.md against `src/`; each claim is verified before it
  is recorded here.
- junco's lock-policy fuzz harness with its file-tree oracle.
- Coverage-guided differential fuzzing.
- Dogwood `expected.out` for the expressible examples.
- Metamorphic relations: renaming values; adding events no rule mentions; `Forbid r` ≡
  `Require ¬r`; widening a window.

## Phase 3: robustness (planned)

- Arithmetic and cast lints (65 + 38 sites).
- Kani harnesses for the automaton step, union-find, ring and key order.
- Each cap enforced on every path, and stack measured at maximum depth.
- Adversarial rules.
- Mutation testing.
