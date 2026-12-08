# TL;DR

*Too Long; Didn't Retain*: a small policy engine that answers questions about an event history
without keeping the history.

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

A rule never needs the whole history, only the few facts the history implies about that rule.
For example:

- which state of the rule's automaton each key has reached;
- which counted events are still inside their time window.

TL;DR keeps such a **summary** for each rule and key, and updates it when an event is committed.
Memory is bounded by caps you choose (`Caps`), not by how many events have arrived.

### 2. A decision is a lookup

All the work happens at commit, so a decision only reads the summaries:

- find the key's cell by following the bound values down a trie;
- read an accept bit for each regular part;
- count the live entries of each counter, which hold at most `n`.

Nothing is scanned, replayed or computed from the past. A decision costs the same whether a
million events came before it or none did. Its latency depends on the rule, not on the history,
and so it is predictable.

### 3. Small code

There is no history to store and no search to speed up. The engine therefore needs no caches,
arenas, indexes over the past, or storage layer. What is left is small enough to read in full,
and that makes it easier to trust:

- About 2,400 lines of Rust in three files: `lib.rs` (API), `rule.rs` (summaries), `dfa.rs`
  (automata).
- One direct dependency, `regorus`, for values and their order. The Verus feature is off, so it
  needs no `vstd`.
- 23 crates in the normal dependency tree.
- Plain standard collections only: `Vec`, `BTreeMap`, `VecDeque`.
- No arena allocators, hash-consing, LRU caches, small-vector types or locks.
- `unsafe` is forbidden. `unwrap`, `expect`, `panic`, unchecked indexing and unchecked arithmetic
  are denied by lint.
- `no_std` compatible (with `alloc`).

## What it guarantees

Correctness comes before availability. When the engine cannot give a certain answer within its
bounds, it says so instead of guessing:

- `Allow`: no rule is violated.
- `Deny(rule, witness, expired)`: a rule is violated. It names the latest event the denial depends
  on and, for windows, the event that stopped counting.
- `Uncertified(rule, why)`: the answer would need more state than the caps allow (`KeyCap`,
  `States`), or the rule orders values of different types (`Type`). The caller decides what to
  do, usually deny or fall back to a history-based check.

Uncertified answers are limited to the state needed *right now*. Expired windows, retired keys and
automaton states no key still holds are reclaimed, so a long history alone does not cause
refusals.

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

let mut p = Policy::default();
// A refund of order $r requires an approval of $r since its last refund.
p.rule(&Rule {
    mode: Mode::Require,
    head: vec![atom("action", Cmp::Eq, val("refund")), atom("id", Cmp::Eq, var("r"))],
    tail: Tail::Count { n: 1, test: approve_of_r, reset: refund_of_r, within: None },
})?;

let v = p.check(&event)?; // decide, and commit if allowed
```

`SEMANTICS.md` is the precise definition of the rule language. Each statement there is tied to the
test that checks it.

## How it is checked

- **Reference model** (`tests/model/`): a brute-force evaluator over the full history. The engine
  must agree with it on every answer it certifies. The model is compared against the engine by
  randomized tests (`tests/reference.rs`), metamorphic tests, replay tests and a fuzzer (`fuzz/`).
- **Kani proofs** of the atom-evaluation helpers (`cargo kani`).
- **Regression tests** for every bug found by audit. Each test was confirmed to fail without its
  fix. `AUDIT.md` records the findings.
- **Benchmarks** (`junco-oracle/`) over 212 workloads. Results are in `junco-oracle/BENCH.md`.

## Trade-offs

- **Commits do the work.** Most of the cost is at commit time, so a workload with many commits and
  few decisions pays for summaries it rarely reads.
- **Bounded means refusable.** A rule whose live state really exceeds the caps gets `Uncertified`
  instead of an answer.
- **No late rules or late events** without a replay by the harness, as described above.

## Building

TL;DR expects sibling checkouts (see `HANDOFF.md`):

```
repos/
  junco-alt-take1/        this crate (tldr-policy)
  regorus-optional-vstd/  regorus, with Verus made optional
  junco-policy-main/      junco, used only by the benchmarks
```

```sh
cargo clippy --all-targets && cargo test --release
```

The crate forbids `unsafe` and denies `unwrap`, `expect`, `panic` and unchecked indexing.
