/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.LangDef
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LowerDynamic

/-! # Values that `SafeValues` asks for

`SafeValues` asks of a factory that every ground type has a value that, in every heap, is safe
(`SafeRef`) or is an object. This file gives a factory with the datatype `Unit0 = Unit0.mk`, a
model of it, and such a value at `Unit0`, `int`, `bool` and `Composite`: the constructor
`Unit0.mk`, which has no argument, `0`, `true` and any object.

## Key results

- `safeValue_unit0`, `safeValue_int`, `safeValue_bool`, `safeValue_composite`: the value at each
  of the four types.
-/

namespace Cortex.Sem.SafeValuesExamples

open Imperative Lambda

/-- The type `Unit0`. -/
private def unitTy : LMonoTy := .tcons "Unit0" []

/-- The constructor `Unit0.mk : Unit0`. -/
private def mkU : LFunc Core.CoreLParams :=
  LFunc.mk ⟨"Unit0.mk", ()⟩ (isConstr := true) (inputs := []) (output := unitTy)

/-- The factory of `Unit0.mk`. -/
private def unitFactory : Factory Core.CoreLParams := Factory.ofArray #[mkU]

/-- A function of the factory is `Unit0.mk`. -/
private theorem mem_unit {g : LFunc Core.CoreLParams} (h : g ∈ unitFactory.toArray) : g = mkU := by
  simpa using Factory.ofArray_mem h

/-- `Unit0.mk` is a function of the factory. -/
private theorem mkU_mem : mkU ∈ unitFactory.toArray := by
  have hg : unitFactory[mkU.name.name]? = some mkU :=
    Factory.get?_ofArray_of_mem (by simp) (by decide)
  have he := Factory.getElem_mem_toArray _ _ (Factory.getElem?_some_implies_mem hg)
  rwa [Factory.getElem?_some_getElem hg] at he

/-- The carriers: an object is an integer, and every other sort has one value. -/
private def carrier : String → List LSort → Type
  | "Composite", [] => Int
  | _, _ => Unit

private instance carrier_inhabited : TyConstrInterp.AllInhabited carrier where
  inhabited name args := by
    unfold carrier
    split
    · exact ⟨0⟩
    · exact ⟨()⟩

/-- The interpretation: every operator is the default value of its sort. -/
private noncomputable def opI (_ : String) (s : LSort) : SortDenote carrier s :=
  @default _ (SortDenote.inhabited carrier carrier_inhabited.inhabited s)

/-- The datatype sorts of the factory: `Unit0` only. -/
private theorem isDatatypeSort_unit {s : LSort} (h : unitFactory.IsDatatypeSort s) :
    s = .tcons "Unit0" [] := by
  obtain ⟨g, hg, -, vt, rfl⟩ := h
  rw [mem_unit hg]
  rfl

/-- The model of the factory. -/
private noncomputable def model : Lambda.Interp unitFactory where
  tcInterp := carrier
  opInterp := opI
  allInhabited := inferInstance
  interpConsistent := by
    refine ⟨fun g hg body hb => ?_, fun g hg ceval hc => ?_⟩
    · rw [mem_unit (Factory.getElem_mem_toArray _ _ hg)] at hb
      cases hb
    · rw [mem_unit (Factory.getElem_mem_toArray _ _ hg)] at hc
      cases hc
  axiomsSatisfied g hg ax hax := by
    rw [mem_unit (Factory.getElem_mem_toArray _ _ hg)] at hax
    cases hax
  constrConsistent := by
    refine ⟨fun f1 f2 h1 h2 _ _ hn => ?_, fun g hg _ vt a1 a2 _ => ?_, fun P hP s v hs => ?_⟩
    · exact absurd (by rw [mem_unit h1, mem_unit h2]) hn
    · obtain rfl := mem_unit hg
      rcases a1 with _ | _
      rcases a2 with _ | _
      rfl
    · obtain rfl := isDatatypeSort_unit hs
      exact hP mkU mkU_mem rfl (fun _ => .bool) .nil trivial

/-- The modeled factory, with every type variable read as `bool`. -/
private noncomputable def unitF : Fac := ⟨unitFactory, model, fun _ => .bool⟩

/-- A value that is no constructor application and has a sort other than `Ref` and `Composite`
is safe in every heap. -/
private theorem safe_atom {v : SemValue} (hc : ∀ as, ¬ ConstrOf unitF v as)
    (hr : ¬ IsOfTy unitF v refTy) (ho : ¬ IsOfTy unitF v compositeTy) (h : SemValue) :
    SafeRef unitF h v :=
  .atom hc (fun h => absurd h hr) (fun h => absurd h ho)

/-- A value of the sort `s`, where `s` is no datatype sort and not `$Dynamic`, is no
constructor application. -/
private theorem not_constrOf {s : LSort} (x : SortDenote carrier s) (hs : IsDataSort s = false)
    (hd : s ≠ .tcons LowerDynamic.dynamicTy []) (as : List SemValue) :
    ¬ ConstrOf unitF ⟨carrier, s, x⟩ as := by
  rintro (⟨hds, -⟩ | ⟨c, -, -, -, t, vt, y, -, he, -⟩)
  · exact absurd hds (by simp [hs])
  · exact hd (congrArg SemValue.sort he)

/-- `Unit0` has the value `Unit0.mk`, a constructor application without arguments, safe in
every heap. -/
theorem safeValue_unit0 :
    ∃ v, IsOfTy unitF v unitTy ∧ ∀ h, SafeRef unitF h v ∨ IsOfTy unitF v compositeTy :=
  ⟨⟨carrier, mkU.output.substTyVars (fun _ => .bool),
      constrApp carrier opI mkU (fun _ => .bool) .nil⟩, ⟨rfl, rfl⟩,
    fun _ => .inl (.constr (as := []) (.inl ⟨by decide, mkU, mkU_mem, rfl, fun _ => .bool, .nil,
      rfl, rfl⟩) nofun)⟩

/-- `int` has the value `0`, safe in every heap. -/
theorem safeValue_int :
    ∃ v, IsOfTy unitF v .int ∧ ∀ h, SafeRef unitF h v ∨ IsOfTy unitF v compositeTy :=
  ⟨⟨carrier, .int, (0 : Int)⟩, ⟨rfl, rfl⟩, fun h => .inl (safe_atom
    (not_constrOf _ (by decide) (by simp [LowerDynamic.dynamicTy])) (fun ⟨_, he⟩ => nomatch he)
    (fun ⟨_, he⟩ => nomatch he) h)⟩

/-- `bool` has the value `true`, safe in every heap. -/
theorem safeValue_bool :
    ∃ v, IsOfTy unitF v .bool ∧ ∀ h, SafeRef unitF h v ∨ IsOfTy unitF v compositeTy :=
  ⟨⟨carrier, .bool, true⟩, ⟨rfl, rfl⟩, fun h => .inl (safe_atom
    (not_constrOf _ (by decide) (by simp [LowerDynamic.dynamicTy])) (fun ⟨_, he⟩ => nomatch he)
    (fun ⟨_, he⟩ => nomatch he) h)⟩

/-- `Composite` has a value in every heap: any object, here `0`, which is safe only in a heap
that allocates its reference. -/
theorem safeValue_composite :
    ∃ v, IsOfTy unitF v compositeTy ∧ ∀ h, SafeRef unitF h v ∨ IsOfTy unitF v compositeTy :=
  ⟨⟨carrier, compositeTy.substTyVars fun _ => .bool, (0 : Int)⟩, ⟨rfl, rfl⟩,
    fun _ => .inr ⟨rfl, rfl⟩⟩

end Cortex.Sem.SafeValuesExamples
