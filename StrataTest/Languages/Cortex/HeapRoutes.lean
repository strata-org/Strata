/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Cortex.Pipeline

/-!
# The Cortex routes to Core

These checks pin the exact pass sequence of each `HeapRoute`, including pass order and the
shared prefix and suffix.
-/

namespace Cortex.HeapRoutesTest

open Cortex

example : routeLoweringPasses .monolithic =
    sharedFrontPasses false ++ internalNamesPass :: typeCheckPass :: sharedCompositePasses ++
      [LowerHeap.pass, LowerGlobals.pass, LowerCTE.pass, LowerDynamic.pass, Ordering.pass,
        CopyAssignedInputs.pass] := by
  rfl

example : routeLoweringPasses .perField =
    sharedFrontPasses false ++ internalNamesPass :: typeCheckPass :: sharedCompositePasses ++
      [LowerHeapPerField.pass, LowerGlobals.pass, LowerCTE.pass, Ordering.pass,
        CopyAssignedInputs.pass] := by
  rfl

example : routeLoweringPasses .heapApi =
    sharedFrontPasses false ++ internalNamesPass :: typeCheckPass ::
      [LowerCompositesRef.pass, LowerCompositesRef.nullablePass, ExposeRef.pass, HeapExplicit.pass,
        HeapExplicit.heapInitFirst, LowerGlobals.pass, lowerCTEKeepingClasses, LowerDynamic.pass,
        Ordering.pass, CopyAssignedInputs.pass] := by
  rfl

example : passes = Cleanup.pass :: routeLoweringPasses .monolithic := by
  rfl

-- The Cortex interpreter's passes after the shared ones, before LowerCTE: the split of a `new`
-- with initializers comes first, and the witness writes of constrained fields must come before
-- LowerCTE, which erases the constrained types of fields.
example : interpreterPasses =
    [splitNewPass, Pass.onUnordered "FieldCasts" FieldCasts.run, witnessWritesPass, noObjectPass,
      LowerGlobals.pass] := by
  rfl

end Cortex.HeapRoutesTest
