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
| F3 | Info (documented) | An event whose field cannot be ordered against a rule's constant (`amt: "x"` for `amt > 3`) can never be committed (`Full(rule, Type)`). There is no exact summary of an undecided fact, so this is by design. It is now stated in SEMANTICS.md. | Documented |

### Coverage gaps: semantics no test checks against an independent model

The reference model (`tests/reference.rs`) agrees with SEMANTICS.md, but its generators never
produce the following. Phase 2 extends it to cover them.

1. **Field kinds:** NaN and `±∞` values; `null`, booleans, floats, arrays and objects as values
   and keys; nested paths.
2. **Cross-type comparisons:** the model treats them as false rather than undecided, and
   generates none.
3. **Heads:** constant atoms, `Ne` and order atoms, and repeated variables. Every generated
   head is three `Eq` bindings.
4. **Several rules in one policy:** precedence of `Deny` over `Uncertified`, rule numbering,
   duplicate rules, rules sharing a summary, and which rules an event wakes.
5. **Ordering:** `OutOfOrder` for `decide` and `commit`.
6. **Expiry:** the `expired` report (checked only by junco-oracle and the probes).

## Phase 2: correctness (planned)

- Close gaps 1–6 in the reference model and generators; sweep.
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
