# Core heap counterexamples

These Core programs exercise the concrete source heap and the optional per-field
split. To run a fixture directly, use `strataLaurel verify --heap-api=on
<file.core.st>`. The [concrete-source tests](../ConcreteHeap.lean) check the
source datatype, operation bodies and reads, writes, frames and allocation.

The fixtures in this directory guard the heap Core ships, measured against the
source heap it elaborates. The [Design/](Design/) subfolder is different: it
documents interesting examples collected while developing an "abstract axioms →
concrete lowering" approach that Core did not adopt — see
[Design/README.md](Design/README.md).

Every fixture carries a headnote naming the claim it exercises, its expected
outcome and where a test pins it; this README holds only the context the
headnotes assume — per-fixture commentary lives with each fixture and its
driver. A headnote states its expected outcome in plain words: refused before
verification (with the pinned message), expected to verify, a deliberately
wrong program paired with a `…Fixed` twin, or a solver `unknown` the suite
tolerates — stating whether the claim actually holds. The design examples use
a finer classification, defined in [Design/README.md](Design/README.md). A
headnote reporting an observation records its heap layout, solver
configuration and budget; observations marked *manual* are not mechanized.
The pins are build-time `#eval`/`#guard_msgs` checks that run when the test
library elaborates; the `Design/` pins run under `lake test`, in
[HeapDesignExamples](../../../StrataTestExtra/Transform/HeapDesignExamples.lean).
The name "counterexamples" is broader than it sounds: the catalog also pins
refusals and verified design choices.

## The heap Core implements, in brief

Core's heap semantics is its encoding. A heap value is a record of an
allocation table and the field rows, and those tables are the same `Map` sort
clients write, so a quantifier over heaps ranges over every client-expressible
table; for this reason no axiom binds a heap (the reference pair in
[HeapDesignExamples](../../../StrataTestExtra/Transform/HeapDesignExamples.lean) is
refused). A reference is a record of a tag, an integer serial and a token
from an uninterpreted sort, which leaves the reference pool's cardinality
unpinned. `Heap.new` havocs its result and assumes freshness — allocation
success is assumed per call, never proved. Two layouts lower a program: the
monolithic layout keeps the heap record as one SMT datatype; the per-field
split dissolves it into one table per field, and no `Heap` sort reaches the
solver. Solvers run without model-based quantifier instantiation unless
`--set-option` enables it.
