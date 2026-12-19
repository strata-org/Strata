# Heap design examples

This folder documents interesting examples collected while developing an
"abstract axioms → concrete lowering" approach to the heap, which Core did not
adopt. They are not regression guards of shipped behavior: each fixture probes
one design claim or encoding choice, and together they record what that
architecture would have to validate and where a lowering loses or invents
behavior. The shipped heap's sketch is in the [parent README](../README.md).

## The heap these examples measure against

An explicit heap value threaded through procedures, whose allocator draws from
an endless supply of references: only finitely many references are ever
allocated, so a fresh one always exists and allocation always succeeds.
Clients observe references only through `==`, `Ref.tag` and the heap
operations. The fixtures state consequences of this reading and pin what the
implementation makes of them — the two agree on reachable heaps and part ways
on heap *values* the allocator never produces. No such abstract semantics
stands behind the shipped lowering, whose semantics is its encoding.

## The classes an example can exhibit

- **Refused at admission** — the reader, `heapWellFormed` or the per-field split
  rejects the program before solving; the pinned refusal message is the
  expectation.
- **`UnsoundLowering`** — a program the abstract reading accepts, with a source
  execution that fails an assertion, where the abstract-to-concrete lowering
  loses that failure. The term is reserved for that step.
- **`Unknown-SAFE`** / **`Unknown-UNSAFE`** — a raw SMT `unknown` on a negated
  assertion that in fact holds (`SAFE`) or is falsified by some execution
  (`UNSAFE`).
- **`UnsoundCompilation`** — a source-language program with a legal behavior
  that a frontend translation, together with the heap API's contract, excludes
  before lowering.
- **Verified design choice** — a claim the encoding is expected to prove,
  pinned to pass.

## How outcomes are pinned

Every file's header states the claim it targets and its expected outcome.
[HeapDesignExamples](../../../../StrataTestExtra/Transform/HeapDesignExamples.lean)
runs all of them under `lake test` and pins refusals with their messages, false
claims never certified (a counterexample or an unknown are both acceptable) and
verified design choices. For two model-dependent fixtures it also checks that
a confirmed monolithic failure survives the per-field split; at the driver's
settings neither fails on the monolithic layout, so that check has no case to
catch. `LemmaMetadata.lean` is a standalone driver, not a fixture: it runs
itself at build time and tolerates the split's known type-annotation deviation
as an XFAIL.

## Manual repro recipes

The mechanized pins run the default phase order. Among the fixtures,
`BoxedStore` uses `--heap-api=off --use-array-theory`. The *manual* false-pass
observations are reproduced with `perFieldModel` and the default map encoding
for `FieldMapSelfWrite`, and with `--phases` prepending
`typeCheck,betaReduce,perFieldModel,` to the default WP phase list for
`PolymorphicMasks` and `PolymorphicWrites`.
