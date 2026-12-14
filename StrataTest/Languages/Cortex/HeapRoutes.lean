/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Cortex.Pipeline

/-!
# The Cortex routes to Core

These checks pin the exact pass sequence of each `HeapRoute`, including pass order and the
shared prefix, which ends with `HeapExplicit`, and suffix.
-/

namespace Cortex.HeapRoutesTest

open Cortex

example : routeLoweringPasses .monolithic =
    reservedNamesPass :: internalNamesPass :: ExposeRef.apiNamesPass :: copyNamesPass ::
      boxNamesPass :: constrainedTypesPass :: quantRangesPass :: groundAnnotsPass ::
      checkerInputsPass :: typeCheckPass :: EntryReads.pass :: frontPasses ++
      [LowerCompositesRef.heapApiPass, HeapExplicit.pass, HeapExplicit.heapInitFirst, LowerOld.pass,
        LowerOld.snapshotsPass, constraintReadsPass,
        HeapExplicit.dropArrayTypes, ConcretizeHeapApi.monoPass, LowerGlobals.pass,
        lowerCTEConcrete .monolithic,
        progTypedCheck, InoutArgs.pass, LowerDynamic.pass, Ordering.pass, progTypedCheck,
        CopyAssignedInputs.pass, LowerOld.inputsPass] := by
  rfl

example : routeLoweringPasses .perField =
    reservedNamesPass :: internalNamesPass :: ExposeRef.apiNamesPass :: copyNamesPass ::
      boxNamesPass :: constrainedTypesPass :: quantRangesPass :: groundAnnotsPass ::
      checkerInputsPass :: typeCheckPass :: EntryReads.pass :: frontPasses ++
      [LowerCompositesRef.heapApiPass, HeapExplicit.pass, HeapExplicit.heapInitFirst, LowerOld.pass,
        LowerOld.snapshotsPass, constraintReadsPass,
        HeapExplicit.dropArrayTypes, ConcretizeHeapApi.perFieldPass, LowerGlobals.pass,
        lowerCTEConcrete .perField, progTypedCheck, InoutArgs.pass, Ordering.pass, progTypedCheck,
        CopyAssignedInputs.pass, LowerOld.inputsPass] := by
  rfl

example : routeLoweringPasses .heapApi =
    reservedNamesPass :: internalNamesPass :: ExposeRef.apiNamesPass :: copyNamesPass ::
      boxNamesPass :: constrainedTypesPass :: quantRangesPass :: groundAnnotsPass ::
      checkerInputsPass :: typeCheckPass :: EntryReads.pass :: frontPasses ++
      [LowerCompositesRef.heapApiPass, HeapExplicit.pass, HeapExplicit.heapInitFirst, LowerOld.pass,
        LowerOld.snapshotsPass, constraintReadsPass,
        LowerCompositesRef.nullablePass,
        ExposeRef.pass, dropArrayTypesToRef, heapApiGlobalsPass, lowerCTEKeepingClasses,
        progTypedCheck, InoutArgs.pass, LowerDynamic.pass, Ordering.pass, progTypedCheck,
        CopyAssignedInputs.pass, LowerOld.inputsPass] := by
  rfl

example : passes = Cleanup.pass :: routeLoweringPasses .monolithic := by
  rfl

end Cortex.HeapRoutesTest
