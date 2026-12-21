/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # The heap API declarations of the Cortex route over the heap API verify

The declarations below are those the Cortex route over the heap API emits
(`StrataCortex/Tests/HeapApi/CortexHeapApi.lean`): the axiom `Heap.nullNotAllocated`, an axiom of
its own with the trigger `Heap.allocated(h, Null)`, and `Heap.new` with free postconditions.

- `!Heap.allocated(h, Null)` is proved from the axiom alone, with no `Heap.grows` in play.
- `Heap.new`'s free postconditions give no obligation of their own, and a caller assumes them:
  the reference it returns is not `Null`.
-/

meta section

namespace Core.HeapApiNullNotAllocatedTest

private def pgm :=
#strata
program Core;

type Ref;
type Tag;
type Heap;
function Null () : Ref;
function |Heap.allocated| (h : Heap, o : Ref) : bool;
axiom [Heap.allocated_axiom_0]: forall h : Heap :: { |Heap.allocated|(h, Null) }
  !(|Heap.allocated|(h, Null));
function |Heap.grows| (h0 : Heap, h1 : Heap) : bool;

procedure Heap.new (inout h : Heap, t : Tag, out r : Ref)
spec {
  free ensures [Heap.new_fresh]: !(|Heap.allocated|(old h, r));
  free ensures [Heap.new_allocated]: |Heap.allocated|(h, r);
  free ensures [Heap.new_grows]: |Heap.grows|(old h, h);
}
{
  assume [assume_true]: true;
};

procedure nullNotAllocated (h : Heap)
{
  assert [null_unallocated]: !(|Heap.allocated|(h, Null));
};

procedure freshNotNull (h : Heap, t : Tag, c : Ref, out r : Ref)
{
  var h1 : Heap := h;
  call Heap.new(inout h1, t, out r);
  assert [fresh_not_null]: !(r == Null);
};
#end

/-- `label verdict` for every obligation of `p`. -/
private def printVerdicts (p : StrataDDM.SourcedProgram) : IO Unit := do
  let rs ← Strata.Core.verify p (options := .quiet)
  IO.println (", ".intercalate (rs.toList.map fun r =>
    let v := if r.isSuccess then "proved" else if r.isFailure then "failed" else "unknown"
    s!"{r.obligation.label} {v}"))

/-- info: null_unallocated proved, fresh_not_null proved -/
#guard_msgs in
#eval printVerdicts pgm

end Core.HeapApiNullNotAllocatedTest
