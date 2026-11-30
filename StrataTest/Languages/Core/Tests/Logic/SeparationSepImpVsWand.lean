/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module
import Strata.Languages.Core.FactoryInterp
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.SeparationUsingMapHeapProps
import Strata.Languages.Core.FactoryOpsEvalProps.MapEvalProps

/-! # `Map.sepImp` and the heap-level wand can differ

`Map.sepImp(m, P₁, P₂, d)` (`Core.Logic.Separation.mapSepImp_opInterp`) quantifies over the
model's maps, while `PCM.Wand` quantifies over every `Heap A SemValue`, including heaps holding
values of a sort that no map of the type holds. They can then differ, in Core's own model
(`Core.factoryInterp`), on `Map int int` with `0` meaning "unallocated":

- `P` says that cell `0` holds the Boolean `true`;
- no `int`-valued map satisfies `P`, so `Map.sepImp(mapConst(0), P, false)` holds vacuously;
- the heap holding `true` at `0`, and nothing else, is disjoint from the empty heap and satisfies
  `P`, so `PCM.Wand P False` fails at the empty heap.

A proof that uses a contract's `Map.sepImp` therefore establishes `PCM.Wand` for its own
predicates, as `rest_wand` in `SeparationWand.lean` does.
-/

namespace Strata.SeparationSepImpVsWandTest

open Lambda Core Core.Logic.Separation Strata.Util

/-- The integer sort. -/
private abbrev intS : LSort := .tcons "int" []

/-- The heap of a map from integers to integers, `0` meaning unallocated. -/
private noncomputable abbrev heapOfInt
    (m : SortDenote Core.factoryInterp.tcInterp intS →
      SortDenote Core.factoryInterp.tcInterp intS) :
    Heap Int SemValue :=
  heapOf Core.factoryInterp intS intS (fun a : Int => a) (0 : Int) m

/-- **`Map.sepImp` and `PCM.Wand` differ** at the empty `int` heap, for the predicate "cell `0`
    holds the Boolean `true`" and `false`: the former holds, the latter does not. -/
theorem sepImp_ne_wand :
    mapSepImpInterp Core.factoryInterp intS intS
        (mapConstInterp Core.factoryInterp intS intS (0 : Int))
        (fun m => @decide
          (heapOfInt m 0 = some (SemValue.ofBool Core.factoryInterp.tcInterp true))
          (Classical.propDecidable _))
        (fun _ => false) (0 : Int) = true ∧
    ¬ PCM.Wand
        (fun H : Heap Int SemValue => H 0 = some (SemValue.ofBool Core.factoryInterp.tcInterp true))
        (fun _ => False)
        (heapOfInt (mapConstInterp Core.factoryInterp intS intS (0 : Int))) := by
  refine ⟨?_, fun hw => ?_⟩
  · -- No `int` map holds a Boolean, so the wand holds vacuously.
    refine (mapSepImp_opInterp Core.factoryInterp coreFactory_mapSepImp coreFactory_mapSplit
      coreFactory_boolAnd coreFactory_boolImplies intS intS (fun a : Int => a)
      (fun k => ⟨k, rfl⟩) _ _ _ _).mpr fun m₁ _ _ hp => absurd ?_ Bool.false_ne_true
    have h := @of_decide_eq_true _ (Classical.propDecidable _) hp
    unfold heapOfInt heapOf cellOf at h
    split at h
    · cases h
    · have hs := congrArg (Option.map SemValue.sort) h
      simp [SemValue.ofBool] at hs
  · -- The one-cell heap holding `true` at `0` is disjoint from the empty heap.
    refine hw (fun k => if k = 0 then some (SemValue.ofBool Core.factoryInterp.tcInterp true)
      else none) (fun k => .inl ?_) (by simp)
    have h0 : selectInterp Core.factoryInterp intS intS
        (mapConstInterp Core.factoryInterp intS intS (0 : Int)) k = (0 : Int) :=
      select_mapConst Core.factoryInterp coreFactory_mapConst (K := intS) (S := intS) _ _
    unfold heapOfInt heapOf cellOf
    dsimp only
    rw [h0]
    exact ite_eq_left_of_eq_true _ _ (eq_self _)

end Strata.SeparationSepImpVsWandTest
