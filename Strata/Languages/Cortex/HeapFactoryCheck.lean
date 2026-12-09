/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapFactory

/-! # Checking that a program declares the reference datatypes

`Concretized.check prog` decides `Concretized prog` on the program's finite data: its
datatypes, its composites and its array types (`LowerComposites.arrayTypes`).
`Concretized.check_sound` proves that a `true` answer gives `Concretized prog`. The interpreter's
`prepare` runs the check on the lowered program, so every program it accepts declares the
datatypes the heap commands build their values in.
-/

namespace Cortex

open Lambda

public section

/-- Whether `dt` is a datatype named `n`, without type arguments, declaring every constructor of
`cs`. -/
@[expose] def declaresCtors (n : String) (cs : List (LConstr Unit)) (dt : LDatatype Unit) : Bool :=
  dt.name == n && dt.typeArgs.isEmpty && cs.all (dt.constrs.contains ·)

/-- Whether `prog` declares `$Composite` with `$MkComposite`, and `$TypeTag` with the tag of every
composite and every array type of `prog` and the tag of `noObject`. -/
@[expose] def Concretized.check (prog : UnorderedProgram) : Bool :=
  prog.datatypes.any (declaresCtors LowerComposites.compositeTy
    [LowerComposites.compositeCtorDef]) &&
  prog.datatypes.any (declaresCtors LowerComposites.typeTagTy
    [nullaryCtor (LowerComposites.tagCtor noObjectTag)]) &&
  prog.composites.all (fun cd => prog.datatypes.any
    (declaresCtors LowerComposites.typeTagTy [nullaryCtor (LowerComposites.tagCtor cd.name)])) &&
  (LowerComposites.arrayTypes prog).all (fun a => prog.datatypes.any
    (declaresCtors LowerComposites.typeTagTy
      [nullaryCtor (LowerComposites.tagCtor (LowerComposites.arrayTag a))]))

/-- `declaresCtors n cs dt` holds exactly when `dt` is named `n`, has no type arguments and declares
every constructor of `cs`. -/
private theorem declaresCtors_iff {n : String} {cs : List (LConstr Unit)} {dt : LDatatype Unit} :
    declaresCtors n cs dt = true ↔ dt.name = n ∧ dt.typeArgs = [] ∧ ∀ c ∈ cs, c ∈ dt.constrs := by
  simp [declaresCtors, List.isEmpty_iff, and_assoc]

/-- A program the check accepts declares the datatypes of references (`Concretized`). -/
theorem Concretized.check_sound {prog : UnorderedProgram} (h : Concretized.check prog = true) :
    Concretized prog := by
  simp only [Concretized.check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    declaresCtors_iff] at h
  obtain ⟨⟨⟨⟨dt, hdt, hn, ha, hc⟩, ⟨dt₀, hdt₀, hn₀, ha₀, hc₀⟩⟩, hcls⟩, harr⟩ := h
  refine ⟨⟨dt, hdt, hn, ha, hc _ (by simp)⟩, ?_, ?_, ⟨dt₀, hdt₀, hn₀, ha₀, hc₀ _ (by simp)⟩⟩
  · intro c cd hfind
    have hmem : cd ∈ prog.composites := List.mem_of_find?_eq_some hfind
    have hname : cd.name = c := by simpa using List.find?_some hfind
    obtain ⟨dt, hdt, hn, ha, hc⟩ := hcls cd hmem
    exact ⟨dt, hdt, hn, ha, hname ▸ hc _ (by simp)⟩
  · intro t ht
    obtain ⟨dt, hdt, hn, ha, hc⟩ := harr _ ht
    exact ⟨dt, hdt, hn, ha, hc _ (by simp)⟩

end -- public section

end Cortex
