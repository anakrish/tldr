# TL;DR semantics

What a policy means, independent of how it is computed. The engine (`src/`) must agree with this
document; `tests/reference.rs` is its executable form over the full history. Each statement is
tagged with the test that checks it, or **untested**.

## Events and the history

- An event is `(ts, seq, rec)`: a timestamp, a sequence number and a record (a regorus `Value`,
  normally an object).
- The *history* is the sequence of committed events. `commit` requires `ts >= last.ts` and
  `seq > last.seq`, otherwise `OutOfOrder`. `decide` requires only `ts >= last.ts`; it never
  records anything. A refused commit also moves the clock: afterwards both require `ts` at least
  the refused event's (its `seq` can be used again). Equal timestamps are allowed. *(regressions: `events_must_arrive_in_order`)*
- Rules must all be added before the first commit (`Late`): a summary cannot be rebuilt from a
  history it never saw. A harness that keeps its own log gets late rules, late events and what-if
  answers by replaying it into a fresh policy, or into a `clone` taken as a checkpoint: verdicts
  are a pure function of the rules and the events. *(replay)*

## Field values

- A path `a.b.c` indexes nested objects. A step into a non-object, or a missing key, yields
  *absent*. *(probe P3)*
- `NaN` and `±∞` are *absent*: they cannot be ordered consistently. Integers of any size are
  finite, including those beyond 2^53. *(regressions: `large_integers_are_not_absent`)*
- `null`, booleans, strings, numbers, arrays and objects are ordinary values. Numbers compare
  numerically: `1 == 1.0` and `0 == -0.0`, as values and as keys. *(reference model)*
- Constants in rules must be finite: a rule with a NaN or `±∞` constant is refused at load
  (`NonFinite`). *(regressions: `non_finite_constants_are_refused`)*

## Atoms: `field cmp operand`

The operand is a constant or a head variable.

| Field | `Eq` | `Ne` | `Lt Le Gt Ge` |
|---|---|---|---|
| absent | false | **false** | false |
| same type as operand | `==` | `!=` | the type's order (scalars) |
| different type | false | true | **undecided** |
| array, set or object | `==` | `!=` | **undecided** |

- Ordering across types (`"5" < 9`) is *undecided*, never true or false. *(reference model)*
- Strings order by their UTF-8 bytes. Numbers order numerically.
- In a tail, order comparisons take constants only; against a variable they are refused at load
  (`VarRelational`).

## Tests and regular expressions

- `Test` is the boolean algebra over atoms. `And([])` is true; `Or([])` is false.
- `Re` matches the *whole* committed history (not a suffix), with the usual meaning:
  - `Empty`: nothing.
  - `Eps`: the empty history.
  - `All`: every history.
  - `Test(t)`: exactly one event, satisfying `t`.
  - `Union`, `Inter`, `Not`: union, intersection and complement of histories (`Not` is a
    complement of languages, not negation of a test).
  - `Concat`, `Star`: concatenation and Kleene star.
- `ever(t) = All · t · All`; `last_state_change(set, keep) = All · set · keep*`.

## Counters

`Count { n, test, reset, within }` holds at time `now` when at least `n` events satisfy `test`,
counting:

- only events at or after the last event that satisfies `reset` (that event counts too, if it
  satisfies `test`: it resets first, then counts);
- only events with `now - ts <= within`: the window is **inclusive**. *(probe P5)*

`within(t, w) = Count { n: 1, test: t, reset: False, within: Some(w) }`. `n` must be in
`1..=Caps::count`, otherwise `BadCount`. *(probe P9)*

## Tails

`Tail` combines regular parts and counters with `And`, `Or` and `Not`, in three-valued logic.
An undecided part only matters if it can change the result: `false ∧ ?` is false, `true ∨ ?` is
true.

## Rules and verdicts

- A rule is `(mode, head, tail)`. The head is a conjunction of atoms over the *candidate* event.
  - The first head atom naming a variable must be `Eq`; it binds the variable to the candidate's
    value (absent: the rule does not apply). Otherwise `Unbound`.
  - Later atoms compare against the bound value.
- A rule *applies* when every head atom holds. An undecided head atom makes the rule's verdict
  `Uncertified(_, Type)`, unless another head atom is false.
- When a rule applies, its tail is evaluated over the committed history with the head's
  bindings and `now = candidate.ts`:
  - `Forbid`: deny when the tail holds.
  - `Require`: deny when it does not.
- Policy verdict, scanning rules in the order added:
  1. The first rule that certainly denies gives `Deny(rule, witness, expired)`.
  2. Otherwise, if some rule was undecided, `Uncertified(first such rule, why)`.
  3. Otherwise `Allow`. *(reference model: joint policy)*
- `witness` is the `seq` of the latest committed event the denial depends on (`None`: it holds
  of the empty history).
- `expired = (seq, at)`: the denial exists because event `seq` stopped counting after time `at`
  (its `ts` plus the window, in the last window where it has already expired). *(probe P5)* It is an
  explanation, not part of the verdict: when given it is exact, with `seq` counting again in
  every windowed counter at once, not one counter alone. *(regressions:
  `expiry_explanations_restore_every_counter`, `expiry_explanations_exclude_live_windows`)*
  It may be `None` even so, e.g. when the verdict
  would flip only if two events still counted, when a counter's answer with `seq` restored is
  not known, when saturation has forgotten a possible expiry deadline, when another rule's
  head may apply, or the event had already expired at a later commit, which forgets it, or
  the key's cell was reclaimed into one whose expired events differ.
- Rule indices are the order in which rules were added. Adding a rule equal to an earlier one is
  accepted, and it shares the earlier one's summary.

## Certification: never wrong

The engine keeps a bounded summary instead of the history. Every answer is the one the full
history would give, or the engine says it cannot certify one.

**At load, `Policy::rule` refuses rules it cannot summarize within `Caps`:**

| Error | Cause |
|---|---|
| `TooBig` | More than `rules` rules in the policy, more than `leaves` distinct regular parts and counters in the tail (equal parts share one), nesting deeper than `depth` (a concatenation of n parts nests n deep), an automaton over its budget, a partly built automaton whose classes leave room for fewer than four states, or a summary that would take the policy past `Caps::bytes`. |
| `TooManyAtoms` | More atoms than one event's signature can hold. |
| `BadCount` | A counter `n` outside `1..=count`. |
| `VarRelational` | A tail order comparison against a variable. |
| `Unbound` | A variable that is never bound. |
| `NonFinite` | A NaN or infinite constant. |

**At commit, all-or-nothing:**

- `commit` refuses the event, and records nothing, when some rule's summary would become
  inexact: `Full(rule, why)`. The event is not in the history: every later verdict is the one
  without it. Nothing earlier than its time can be asked any more, so summaries may compact at
  it, reclaiming what has expired by then, and a repeated refusal costs little until something
  else expires.
  *(regressions: `refused_commits_change_nothing`)*
- `why = KeyCap`: more than `keys` cells. Cells that summarize the same future as their else
  branch are reclaimed first, including keys whose window entries have all expired. The count
  is the one after the event, so an event that retires keys fits at the cap. *(regressions:
  `expired_windows_free_their_keys`, `state_reducing_commits_fit_at_the_cap`)*
- `why = States`: the states cells hold at once exceed half a lazily built automaton's `states`
  (states the history has left are forgotten first, but only when that frees at least half the
  table, so forgetting stays amortized), or one transition would cost more than its work budget to
  build. Near that point commits slow down, re-deriving forgotten transitions (about 60 µs against
  2.6 µs per event in one probe) but stay bounded. *(adversarial: `exponential_automata_are_bounded`;
  regressions: `held_states_alone_count_against_the_state_cap`)*
- `why = Type`: the event's field is undecided for a rule's order comparison, so no exact
  summary exists. *(probe P8)*
- `why = Memory`: the policy's summaries would exceed `Caps::bytes` (default 16 MiB). The
  estimate is an upper bound on what the policy allocates, within 1.15× of it: each rule, summary,
  interned path and wake entry; each cell's states and union-find nodes; each counter ring by
  its buffer's capacity (it grows with use, never past `n`); trie entries with their key values;
  and the automaton tables. Before a commit it adds an upper bound on what the event can add.
  Equal parts of one tail share a leaf, so repeating a counter costs nothing. Keys whose windows
  have expired are reclaimed first, so the budget refuses only state that is live. `Policy::bytes`
  reports the estimate. *(lib tests: `the_byte_budget_*`, `equal_tail_parts_share_a_leaf`;
  `junco-oracle/tests/accounting.rs` checks it against a counting allocator)*
- A refused event is not part of the history. `check` reports it as `Uncertified`.

**At decide:**

- `Uncertified(rule, why)` replaces any answer the engine cannot certify: an undecided head atom
  (`Type`), or a state the summary does not hold.
- It is never `Allow` or `Deny` in place of the other.

## Out of scope

Sums and arithmetic, order comparisons between two fields or against variables in tails,
existential variables not bound by the head, and string patterns. Each is refused at load or
cannot be written.
