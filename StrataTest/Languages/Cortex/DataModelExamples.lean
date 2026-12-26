/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.LangDef
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Factory
import all Strata.Util.ListMap
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.LowerDynamic

/-! # A model whose destructors project

`eval_safe` assumes `DataModel`: the destructors that `safeOp` admits return an argument of
their input. This file gives a factory with the datatype `Holder = Holder.mk (n : Ref)` and its
destructor `Holder..n`, a model of it, and a proof that the model satisfies `DataModel`.

## Key results

- `dataModel_holder`: the model satisfies `DataModel`.
- `destrAnn_holder_inv`: `destrAnn` admits only annotations `Holder → Ref`, the type of the
  field `n`.
- `destrAnn_holder_wrongTy`: `destrAnn` refuses `Holder..n` at `Holder → int`.
-/

namespace Cortex.Sem.DataModelExamples

open Imperative Lambda

/-- The type `Holder`. -/
private def holderTy : LMonoTy := .tcons "Holder" []

/-- The constructor `Holder.mk : Ref → Holder`. -/
private def mkH : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨"Holder.mk", ()⟩ (isConstr := true) (inputs := [(⟨"n", ()⟩, refTy)])
    (output := holderTy)

/-- The destructor `Holder..n : Holder → Ref`. -/
private def selH : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨"Holder..n", ()⟩ (inputs := [(⟨"x", ()⟩, holderTy)]) (output := refTy)

/-- The functions of the factory. -/
private def holderFuncs : Array (LFunc Core.CoreLParams) := #[mkH, selH]

/-- The factory of `holderFuncs`. -/
private def holderFactory : Factory Core.CoreLParams := FactoryG.ofArray holderFuncs

/-- A function of the factory is `Holder.mk` or `Holder..n`. -/
private theorem mem_holder {g : LFunc Core.CoreLParams} (h : g ∈ holderFactory.toArray) :
    g = mkH ∨ g = selH := by
  simpa [holderFuncs] using FactoryG.ofArray_mem h

/-- The only constructor of the factory is `Holder.mk`. -/
private theorem constr_holder {g : LFunc Core.CoreLParams} (h : g ∈ holderFactory.toArray)
    (hc : g.isConstr = true) : g = mkH :=
  (mem_holder h).resolve_right fun he => by subst he; simp [selH, LFuncG.mk] at hc

/-- `Holder.mk` is a function of the factory. -/
private theorem mkH_mem : mkH ∈ holderFactory.toArray := by
  have hg : holderFactory[mkH.name.name]? = some mkH :=
    FactoryG.get?_ofArray_of_mem (by simp [holderFuncs]) (by decide)
  have he := FactoryG.getElem_mem_toArray _ _ (FactoryG.getElem?_some_implies_mem hg)
  rwa [FactoryG.getElem?_some_getElem hg] at he

/-- The carriers: a reference and a `Holder` are an optional integer. -/
private def carrier : String → List LSort → Type
  | "Ref", [] => Option Int
  | "Holder", [] => Option Int
  | _, _ => Unit

private instance carrier_inhabited : TyConstrInterp.AllInhabited carrier where
  inhabited name args := by
    unfold carrier
    split
    · exact ⟨none⟩
    · exact ⟨none⟩
    · exact ⟨()⟩

/-- The interpretation: `Holder.mk` and every operator at `Holder → Ref` are the identity. -/
private noncomputable def opI : (name : String) → (s : LSort) → SortDenote carrier s
  | _, .tcons "arrow" [.tcons "Ref" [], .tcons "Holder" []] => fun (x : Option Int) => x
  | _, .tcons "arrow" [.tcons "Holder" [], .tcons "Ref" []] => fun (x : Option Int) => x
  | _, s => @default _ (SortDenote.inhabited carrier carrier_inhabited.inhabited s)

/-- The sorts of `Holder.mk`'s arguments. -/
private theorem mkH_inputs (vt : TyVarVal) :
    mkH.inputs.values.map (LMonoTy.substTyVars vt) = [.tcons "Ref" []] := rfl

/-- The datatype sorts of the factory: `Holder` only. -/
private theorem isDatatypeSort_holder {s : LSort} (h : holderFactory.IsDatatypeSort s) :
    s = .tcons "Holder" [] := by
  obtain ⟨g, hg, hc, vt, rfl⟩ := h
  rw [constr_holder hg hc]
  rfl

/-- The model of the factory. -/
private noncomputable def model : Lambda.Interp holderFactory where
  tcInterp := carrier
  opInterp := opI
  allInhabited := inferInstance
  interpConsistent := by
    refine ⟨fun g hg body hb => ?_, fun g hg ceval hc => ?_⟩
    · rcases mem_holder (FactoryG.getElem_mem_toArray _ _ hg) with he | he <;>
        rw [he] at hb <;> cases hb
    · rcases mem_holder (FactoryG.getElem_mem_toArray _ _ hg) with he | he <;>
        rw [he] at hc <;> cases hc
  axiomsSatisfied g hg ax hax := by
    rcases mem_holder (FactoryG.getElem_mem_toArray _ _ hg) with he | he <;>
      rw [he] at hax <;> cases hax
  constrConsistent := by
    refine ⟨fun f1 f2 h1 h2 c1 c2 hn => ?_, fun g hg hc vt a1 a2 he => ?_, fun P hP s v hs => ?_⟩
    · exact absurd (by rw [constr_holder h1 c1, constr_holder h2 c2]) hn
    · obtain rfl := constr_holder hg hc
      revert a1 a2
      rw [mkH_inputs]
      rintro (_ | ⟨x, _ | _⟩) (_ | ⟨y, _ | _⟩) he
      cases he
      rfl
    · obtain rfl := isDatatypeSort_holder hs
      exact hP mkH mkH_mem rfl (fun _ => .bool) (.cons v .nil)
        (show _ ∧ _ from ⟨fun hd => absurd (isDatatypeSort_holder hd) (by
          simp [refTy, LMonoTy.substTyVars, LMonoTy.substTyVars.map]),
          trivial⟩)

/-- The modeled factory, with every type variable read as `bool`. -/
private noncomputable def holderF : Fac := ⟨holderFactory, model, fun _ => .bool⟩

/-- `destrAnn` admits, in this factory, only an annotation `Holder → Ref`: the type of the field
`n` of the one constructor `Holder.mk`. -/
theorem destrAnn_holder_inv {o : String} {tin tout : LMonoTy}
    (h : destrAnn holderFactory.toArray o (.arrow tin tout) = true) :
    tin = holderTy ∧ tout = refTy := by
  cases tin with
  | tcons d as =>
    simp only [destrAnn, LMonoTy.arrow] at h
    split at h
    · rename_i fx c _ hl
      have hm : c ∈ (Array.filter _ holderFactory.toArray).toList := hl ▸ List.mem_singleton_self c
      simp only [Array.toList_filter, List.mem_filter, Array.mem_toList_iff, Bool.and_eq_true] at hm
      obtain rfl := constr_holder hm.1 hm.2.1
      have hs : ∀ S, LMonoTy.subst S holderTy = holderTy := fun S => LMonoTy.subst_ground S _ rfl
      have hr : ∀ S, LMonoTy.subst S refTy = refTy := fun S => LMonoTy.subst_ground S _ rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, ht⟩, hf⟩, -⟩ := h
      refine ⟨ht.trans (hs _), ?_⟩
      revert hf
      simp only [mkH, LFuncG.mk, List.find?]
      split <;> simp [hr]
    · exact absurd h Bool.false_ne_true
  | _ => simp [destrAnn, LMonoTy.arrow] at h

/-- The model satisfies `DataModel`: every `Holder` is `Holder.mk` of a reference, and the
destructor `Holder..n`, the only one `destrAnn` admits, returns it. -/
theorem dataModel_holder : DataModel holderF where
  proj o tin tout hd _ x := by
    obtain ⟨rfl, rfl⟩ := destrAnn_holder_inv hd
    refine ⟨⟨_, .inl ⟨rfl, mkH, mkH_mem, rfl, fun _ => .bool, .cons x .nil, rfl, rfl⟩⟩, ?_⟩
    rintro as (⟨-, c, hc, hcc, vt, args, he, rfl⟩ | ⟨c, -, -, -, t, vt, y, -, he, -⟩)
    · obtain rfl := constr_holder hc hcc
      rcases args with _ | ⟨y, _ | _⟩
      simp only [SemValue.mk.injEq] at he
      obtain rfl : x = y := eq_of_heq he.2.2
      exact List.mem_singleton_self _
    · exact absurd (congrArg SemValue.sort he) (by
        simp [holderTy, LMonoTy.substTyVars, LMonoTy.substTyVars.map, LowerDynamic.dynamicTy])

/-- `destrAnn` refuses `Holder..n` at a type other than its field's, `Holder → int`. -/
theorem destrAnn_holder_wrongTy :
    destrAnn holderFactory.toArray "Holder..n" (.arrow holderTy .int) = false :=
  Bool.eq_false_iff.2 fun h => nomatch (destrAnn_holder_inv h).2

end Cortex.Sem.DataModelExamples
