# Core heap counterexamples

These Core programs exercise the concrete source heap and the optional per-field
split. To run a fixture directly, use `strataLaurel verify --heap-api=on
<file.core.st>`. The [concrete-source tests](../ConcreteHeap.lean) check the
source datatype, operation bodies and reads, writes, frames and allocation.

This README documents the counterexample-class fixtures and repaired
regressions only; the remaining `.core.st` files in this directory are plain
inputs of the tests that load them, documented at their use sites. Entries
record the heap layout, solver configuration and budget of each observation;
observations marked *manual* are not mechanized.

The classes:

- **`UnsoundLowering`** — a program accepted by `heapWellFormed` with a source
  execution that fails an assertion, where a lowering loses that failure.
- **`Unknown-SAFE`** / **`Unknown-UNSAFE`** — a raw SMT `unknown` on a negated
  assertion that in fact holds (`SAFE`) or is falsified by some execution
  (`UNSAFE`).
- **`UnsoundCompilation`** — a source-language program with a legal behavior
  that a frontend translation, together with the abstract heap contract,
  excludes before lowering.

## Fixtures

- [AllocationReserve.core.st](AllocationReserve.core.st): `full` assumes all
  non-null references are allocated, `useLastFree` assumes exactly one non-null
  reference is free and then calls `Heap.new`, and `stillRoom` checks that
  another non-null reference is free after `Heap.new`. All three compare the
  unallocated footprint against a finite footprint, which the free set never
  satisfies on an admissible heap and which raw allocated-set queries cannot
  decide. `heapWellFormed` rejects every one of them up front (reserve
  comparisons), so the file as a whole is refused. The `ordinary` procedure in
  the same file passes the check; the [typed-row tests](../ConcreteHeap.lean)
  verify an inline copy of it end to end: it can allocate and reach
  `assert false`, and both solvers find that counterexample.
- [AllocationChoice.core.st](AllocationChoice.core.st) tracks an
  **`Unknown-SAFE`** of lowering the allocation table instead of elaborating it
  in the source. `noRoom` assumes that only `Null` is unused and then asserts
  `false`. The assertion is unreachable because the source promises an unused
  non-null reference for every tag, but a lowered allocation table allows every
  non-null reference to be marked live: on that query, Z3 and cvc5 both return
  `unknown` with native arrays and a four-second budget (manual). The
  [source check](../HeapAllocationProof.lean) pins the behavior of the source
  elaboration: the `noRoom` precondition is a rejected reserve comparison;
  `allocateAgain` restores a saved footprint variable, which stays legal.
- [AllocationLaws.core.st](AllocationLaws.core.st) checks seven public laws
  after `Heap.new`. Its `possible` control calls `Heap.new` and immediately
  asserts `false`. A free reference of the requested tag lets the call return,
  reaching that assertion. Observation (the mechanized checks accept raw
  unknown as well): with native arrays, a four-second budget and specialized
  point reads and stores, both Z3 and cvc5 give `unsat` for all seven laws and
  `sat` for `possible` — the `sat` is reported as a failure, showing the
  control's `assert false` stays reachable. Without the specialized point reads
  and stores, both solvers return `unknown` for `possible` on the same
  one-table source. The
  [allocation proof](../../../StrataTest/HeapProofs/ConcreteAllocation.lean)
  shows that a non-null choice at the requested tag always exists.
- [AssumedAllocatesExactly.core.st](AssumedAllocatesExactly.core.st) tracks an
  **`UnsoundLowering`** of target-only freshness (a repaired regression). A
  membership law without freshness lets an already-live `r` satisfy
  `Heap.allocatesExactly(h, h, r)` on an unchanged heap, so `Probe.aeReq` can
  be entered; the API requires freshness, which makes that entry impossible.
  The [battery](../CounterPipelineBattery.lean) pins the verdict list (`makeAe`
  and `calleeAe` fail by design, the controls pass), and the
  [solver checks](../HeapSolverPortfolio.lean) require the `makeAe` failure of
  a `make` that returns `Null` to be found decisively in both layouts by both
  solvers.
- [FreshObjectMapKey.core.st](FreshObjectMapKey.core.st) tracks an
  **`Unknown-UNSAFE`** (per-field, cvc5). Both callee summaries allow a fresh
  row whose `has["key"]` is `false`, so `optionalKey` and `broadOptionalKey`
  are known source failures: the [solver checks](../HeapSolverPortfolio.lean)
  require that no configuration ever proves them (`unknown` is acceptable). The
  [layout facts](../HeapLayoutFacts.lean) use the fixture's `Map string bool`
  field to check that the heap membership table always uses one native Boolean
  array while the client map still follows `--use-array-theory`.
- The [reference cardinality regression](ReferenceCardinality.core.st) covers
  integer reference slots, and a
  [client-defined table](ObservableAllocationArray.core.st) guards against
  exposing the allocation table as a client value (both **`UnsoundLowering`**).
- With ordinary map lookup, the heap's allocation function witnesses the
  [public map assertion](ObservableAllocationWitness.core.st). Both configured
  solvers return `unknown` with default maps and `unsat` with
  `--use-array-theory` at two seconds in both layouts (manual; the mechanized
  check covers the `--use-array-theory` half). The
  [solver checks](../HeapSolverPortfolio.lean) repeat the call in the
  [safe frame fixture](OpaqueFramePreservation.core.st) 160 times and remove
  the frame in the [unsafe fixture](OpaqueFrameFreshWrite.core.st) as a
  control. The [escaped snapshot](EscapedFootprint.core.st) can yield
  **`Unknown-UNSAFE`** when Core lifts its characteristic function into
  quantified SMT definitions: an unconstrained observer can return false for
  the snapshot passed in the contract or through the getter.
- The [typed-row tests](../ConcreteHeap.lean) check that two integer fields
  keep separate values and that a write preserves a field of another type: the
  concrete row gives each slot its field's own payload type directly, so no
  premise is needed that an integer field holds an integer value.

## A forward call can lose a failing heap observation

[ForwardObserver.core.st](ForwardObserver.core.st) tracks a per-field
**refusal**. `early` calls `later`. Between them the program defines
`observer(h)` to return `true`. The call from `early` retains the definitions
visible at `early`, so this definition does not constrain that call. An
axiomatic heap admits a failing run here: an unconstrained observer can read a
hidden bit that each write appears to flip, so writing `0` once and twice
produces different observations, failing `sameObserver`. Under the concrete
source heap, writing the same value twice gives the same heap, so that run
does not exist in the source.

The fixture passes `heapWellFormed`. It uses one heap variable and compares two
Booleans. The per-field lowering still rejects this program before splitting
the heap: with no failing source run, the refusal is the conservative choice
for a rewrite performed where the observer's definition is not visible. Moving
the observer definition before `early` makes this example safe to split.
[Admission tests](../HeapLayoutFacts.lean)

There is also a shared Core verifier behavior, visible with the monolithic
layout (a manual recipe, not a mechanized test): `--heap-api=on --procedures
early` generates zero obligations in the default phase order for this example.
Insert `inlineProcedures` immediately before `callElim` in the order printed by
`verify --heap-api=on --display-phases`. Core then checks the copied assertion
in `early`, makes the later definition of `observer` visible and reports `pass`
(the monolithic layout prints no proved-fragment marker; only the per-field
split sets it).

## Solver settings for the opaque frame

With per-field symbolic execution, the default Z3 4.12.6 and cvc5 1.3.4
configurations both time out after five seconds on `preserved` across 160
calls. Z3 proves the same assertion in under a second with the following
options passed to `strataLaurel verify`.

```
--solver z3 --set-option smt.relevancy=0 --set-option smt.qi.eager_threshold=1000
```

A caller can also pass `p` to a checked wrapper that forwards one call to
`update`. Under the same `anchorLive` precondition, both default solvers prove
these three wrapper guarantees and the 160-call client that uses them.

```
ensures [anchorPreserved]: Heap.allocated(h, anchor);
ensures [pPreserved]: Heap.allocated(old h, p) ==> Heap.allocated(h, p);
ensures [valuePreserved]: (Heap.allocated(old h, p) && p != anchor) ==>
  Heap.read(h, p, v) == Heap.read(old h, p, v);
```

The Z3 settings above still give `unknown` for `fortyTwo` in
`OpaqueFrameFreshWrite`. With finite model finding, cvc5 returns raw `sat`. Its
model makes `r` newly allocated and changes its field from 0 to −1. Core
reports `unknown` during source witness validation for this model.

```
--solver cvc5 --set-option finite-model-find=true
```

## Footprint admission

A client can build a footprint, save it, pass it to a helper and compare its
members with another footprint. [FootprintSnapshots.core.st](FootprintSnapshots.core.st)
checks these uses. A client cannot quantify over all footprints:
[QuantifiedFootprint.core.st](QuantifiedFootprint.core.st) assumes that no
footprint contains every field of one object except `balance`. The API permits
this, so `assert false` is reachable. A Boolean table with exactly those entries
always exists; using it here would incorrectly verify the assertion. The shared
heap check rejects the program before SMT. A binder over a record containing a
footprint and a polymorphic binder instantiated at `Locs` can make the same
observation. [Admission tests](../HeapAllocationProof.lean)

## Checks inside heap operands

Suppose `bad(x)` requires `false`. The assertion
`Locs.subset(Locs.none, Locs.object(bad(x)))` simplifies to `true`, but evaluating
`bad(x)` must still report a failed precondition. The per-field split rejects
this form (the monolithic layout lowers it as written). Binding
`var y : Ref := bad(x)` before the assertion leaves the failing call visible to
the verifier in both layouts. [Regression](../HeapAllocationProof.lean)
