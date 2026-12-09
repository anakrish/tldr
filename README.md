# TL;DR

*Too Long; Didn't Retain*: a small policy engine that answers questions about an event history
without keeping the history.

**Status: experimental, under active correctness review; not production-ready.**
The current build requires external sibling
checkouts; see [Building](#building).

## The premise

Many authorization rules depend on what happened before:

- "A refund needs an approval for the same order, after its last refund."
- "No more than 5 transfers from an account in any 10 minutes."
- "An agent that has read a secret may not then call an external tool."

The straightforward way to evaluate rules like these is to keep the full log and look back
through it at decision time. That works, and it is easy to trust. The cost is that the stored
log, and the time each decision spends scanning it, both grow with the length of the history.

TL;DR rests on three claims.

### 1. Keep facts, not events

For the supported rule language, the engine summarizes the facts needed from the history.
For example:

- which state of the rule's automaton each key has reached;
- which counted events are still inside their time window.

TL;DR keeps such a **summary** for each rule and key, and updates it when an event is committed.
The number of retained summary cells and counter entries is bounded by caps you choose (`Caps`),
not by how many events have arrived. The per-rule caps multiply (keys × counter size × counters),
so `Caps::bytes` also bounds the whole policy's estimated bytes, key values included: a rule or
commit that would exceed it is refused (`TooBig` at load, `Memory` at commit) instead of growing.

The defaults suit one of many small policies in one process, such as a gateway's per tenant:

| Cap | Default | Bounds |
|---|---|---|
| `rules` | 64 per policy | rules loaded (duplicates included); each is visited per decision |
| `leaves` | 16 per rule | distinct regular parts and counters; work per key per event |
| `keys` | 16,384 per rule | summary cells |
| `count` | 1,024 | a counter's `n` |
| `states` | 4,096 per regular part | transition-table cells |
| `depth` | 128 | expression nesting (stack) |
| `bytes` | 16 MiB per policy | estimated memory of all summaries |

Every cap is a public field: a client with an extreme policy sets its own with
`Policy::new(Caps { rules: 1024, bytes: 1 << 30, ..Caps::default() })`. Caps only decide when
the engine refuses (`TooBig`, `Uncertified`); they never change an answer it gives.

### 2. Decide from summaries

Most state-maintenance work happens at commit. A decision evaluates the summaries:

- find the key's cell by following the bound values down a trie;
- read an accept bit for each regular part;
- count the live entries of each counter, which hold at most `n`.

There is no scan or replay of the event history. Decisions still do work: binding fields,
traversing the trie, evaluating boolean combinations, counting bounded entries, and looking for
explanations. Their cost depends on the rules, active bindings, counter bounds, and value sizes,
rather than requiring a walk through every past event.

### 3. Small code

There is no event log, history index, or persistence layer in the engine. It uses automaton
transition tables and summaries rather than a history-query subsystem. The implementation is
small enough to read in full, which helps review but does not establish correctness:

- About 2,500 lines of Rust code in three files: `lib.rs` (API), `rule.rs` (summaries), `dfa.rs`
  (automata), excluding comments, blank lines, tests, and Kani proofs.
- One direct dependency, `regorus`, for values and their order. The Verus feature is off, so it
  needs no `vstd`.
- The engine's own storage uses standard collections: `Vec`, `BTreeMap`, `VecDeque`.
- No custom arena allocator or persistence layer in the engine.
- `unsafe` is forbidden. `unwrap`, `expect`, `panic`, unchecked indexing and unchecked arithmetic
  are denied by lint.
- `no_std` compatible (with `alloc`).

## Intended contract

Correctness comes before availability. The intended contract is to return a certain answer or
say that it cannot certify one within its bounds. Tests and focused proofs support this
contract, but do not establish correctness of the whole implementation:

- `Allow`: no rule is violated.
- `Deny(rule, witness, expired)`: a rule is violated, with optional witness and expiry metadata.
  Expiry metadata is conservatively omitted when an event's deadline is no longer known or
  another rule may apply under the counterfactual.
- `Uncertified(rule, why)`: certification was refused because of a resource budget (`KeyCap`,
  `States`, `Memory`) or an undecidable comparison (`Type`, including ordering compound values). The
  caller decides what to do, usually deny or fall back to a history-based check. `commit`
  reports a refusal as `Error::Full`; `check` converts that refusal to `Uncertified`.

The engine reclaims expired keys and unused automaton states. Admission can still be
conservative, and automaton reclamation is amortized; optimal availability is not guaranteed.

## Where history still belongs

TL;DR deliberately leaves out features that need the past to be replayed:

- rules added after events have been committed;
- events that arrive late or out of order;
- "what if" questions about a different history.

A harness that keeps its own log can still offer all three. Verdicts are a pure function of the
rules and the events, so the harness can replay the log into a fresh `Policy`, or into a `clone`
taken as a checkpoint (see `tests/replay.rs`). In short, the harness owns retention and TL;DR owns
fast, bounded decisions.

## Rules

A rule has three parts:

- a **mode**: `Forbid` denies when the tail holds; `Require` denies when it does not;
- a **head**: atoms that select candidate events and bind variables, such as `id == $r`;
- a **tail**: a condition on the committed history for those bindings. The tail can be:
  - a regular expression over events (`Re`: union, concatenation, star, intersection,
    complement);
  - a counter (`Count`: at least `n` matching events since a reset, optionally within a time
    window);
  - a boolean combination of the two.

```rust
use tldr::*;
use std::collections::BTreeMap;

fn main() -> Result<(), Error> {
    let of_order = |action: &str| Test::And(vec![
        Test::Atom(atom("action", Cmp::Eq, val(action))),
        Test::Atom(atom("id", Cmp::Eq, var("r"))),
    ]);
    let event = |ts, action: &str| Event {
        ts,
        seq: ts,
        rec: Value::from(BTreeMap::from([
            (Value::from("action"), Value::from(action)),
            (Value::from("id"), Value::from(7u64)),
        ])),
    };
    let mut p = Policy::default();
    p.rule(&Rule {
        mode: Mode::Require,
        head: vec![atom("action", Cmp::Eq, val("refund")), atom("id", Cmp::Eq, var("r"))],
        tail: Tail::Count {
            n: 1,
            test: of_order("approve"),
            reset: of_order("refund"),
            within: None,
        },
    })?;

    assert!(matches!(p.check(&event(0, "refund"))?, Verdict::Deny(..)));
    assert_eq!(p.check(&event(1, "approve"))?, Verdict::Allow);
    assert_eq!(p.check(&event(2, "refund"))?, Verdict::Allow);
    assert!(matches!(p.check(&event(3, "refund"))?, Verdict::Deny(..)));
    Ok(())
}
```

`SEMANTICS.md` defines the intended rule semantics and links contracts to tests.

## How it is checked

- **Reference model** (`tests/model/`): a brute-force evaluator over the full history, compared
  against certified answers on generated inputs. Validation also includes metamorphic tests,
  replay tests, and a fuzzer (`fuzz/`). Focused cases also check compound ordering and object-only
  path traversal.
- **Kani proofs** of selected atom-evaluation helpers (`cargo kani`), not the whole engine.
- **Regression tests** for fixed audit findings. `AUDIT.md` records the audit history.
- **Benchmarks** (`junco-oracle/`) over 216 workloads. The report in `junco-oracle/BENCH.md`
  includes timings, memory measurements, and errors/refusals. Error cases are not valid
  speed comparisons. These are local measurements, not repeated-trial confidence estimates.

## Trade-offs

- **Commits do the work.** Most of the cost is at commit time, so a workload with many commits and
  few decisions pays for summaries it rarely reads.
- **Bounded means refusable.** Resource limits can lead to `Uncertified` rather than an answer,
  including conservative refusals before all capacity is used.
- **No late rules or late events** without a replay by the harness, as described above.

## Building

The current tracked manifests use local path dependencies, so a fresh clone alone does not
build. They expect these sibling checkouts:

```text
repos/
  junco-alt-take1/        this crate (tldr-policy)
  regorus-optional-vstd/  regorus, branch optional-vstd from anakrish/regorus
  junco-policy-main/      junco, used only by the benchmarks
```

The Regorus branch is available at https://github.com/anakrish/regorus/tree/optional-vstd.
The manifests do not currently pin its commit.
Dependency pinning and clean-checkout validation remain prerequisites for a reproducible release.

Once matching dependencies are available, the checks are:

```sh
cargo clippy --all-targets && cargo test --release
```

The crate forbids `unsafe` and denies `unwrap`, `expect`, `panic` and unchecked indexing.
