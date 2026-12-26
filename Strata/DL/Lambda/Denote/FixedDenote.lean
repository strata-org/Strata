/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.Util.HList
import Strata.DL.Lambda.Denote.LExprDenoteTyRename

/-! # Denotations that do not depend on the type-variable valuation

A type is *fixed* when it denotes the same sort under every type-variable valuation (`TyFixed`), as
a type with no type variable does. An expression whose annotations are fixed (`AnnotsFixed`) has a
fixed type in a fixed context (`HasTypeA.fixed`), and denotes the same value under every valuation
(`denote_vt_heq`). -/

public section

namespace Lambda

/-- **A fixed type**: it denotes the same sort under every type-variable valuation. -/
@[expose] def TyFixed (τ : LMonoTy) : Prop :=
  ∀ vt vt' : TyVarVal, τ.substTyVars vt = τ.substTyVars vt'

/-- The argument types of a fixed type constructor application are fixed. -/
theorem TyFixed.tcons_args {n : String} :
    ∀ {args : List LMonoTy}, TyFixed (.tcons n args) → ∀ a ∈ args, TyFixed a
  | [], _, _, h => by cases h
  | a :: as, h, b, hb => by
    have hh : ∀ vt vt' : TyVarVal, a.substTyVars vt = a.substTyVars vt' ∧
        LMonoTy.substTyVars.map vt as = LMonoTy.substTyVars.map vt' as := fun vt vt' => by
      have := h vt vt'
      simp only [LMonoTy.substTyVars, LMonoTy.substTyVars.map, LSort.tcons.injEq, true_and,
        List.cons.injEq] at this
      exact this
    rcases List.mem_cons.1 hb with rfl | hb
    · exact fun vt vt' => (hh vt vt').1
    · refine TyFixed.tcons_args (n := n) (fun vt vt' => ?_) b hb
      simp only [LMonoTy.substTyVars, (hh vt vt').2]

/-- The two sides of a fixed arrow type are fixed. -/
theorem TyFixed.arrow {a b : LMonoTy} (h : TyFixed (.arrow a b)) : TyFixed a ∧ TyFixed b :=
  ⟨TyFixed.tcons_args h a (.head _), TyFixed.tcons_args h b (.tail _ (.head _))⟩

/-- **An expression with fixed annotations**: every constant's type, operator and free-variable
    annotation and binder type is fixed. -/
@[expose] def LExpr.AnnotsFixed {T : LExprParams} : LExprM T → Prop
  | .const _ c => TyFixed c.ty
  | .op _ _ ty | .read _ _ ty => ∀ t, ty = some t → TyFixed t
  | .bvar _ _ => True
  | .abs _ _ ty b => (∀ t, ty = some t → TyFixed t) ∧ b.AnnotsFixed
  | .quant _ _ _ ty tr b => (∀ t, ty = some t → TyFixed t) ∧ tr.AnnotsFixed ∧ b.AnnotsFixed
  | .app _ f a => f.AnnotsFixed ∧ a.AnnotsFixed
  | .ite _ c t e => c.AnnotsFixed ∧ t.AnnotsFixed ∧ e.AnnotsFixed
  | .eq _ a b => a.AnnotsFixed ∧ b.AnnotsFixed

/-- **An expression with fixed annotations has a fixed type** in a context of fixed types. -/
theorem LExpr.HasTypeA.fixed {T : LExprParams} {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) : e.AnnotsFixed → (∀ t ∈ Δ, TyFixed t) → TyFixed τ := by
  induction h with
  | const => exact fun ha _ => ha
  | op | read => exact fun ha _ => ha _ rfl
  | bvar hi => exact fun _ hΔ => hΔ _ (List.mem_of_getElem? hi)
  | abs _ ih =>
    intro ha hΔ
    have hat : TyFixed _ := ha.1 _ rfl
    have hr := ih ha.2 (fun t ht => (List.mem_cons.1 ht).elim (· ▸ hat) (hΔ t))
    intro vt vt'
    simp only [LMonoTy.substTyVars, LMonoTy.substTyVars.map, hat vt vt', hr vt vt']
  | quant => exact fun _ _ _ _ => rfl
  | app _ _ ihf _ => exact fun ha hΔ => (TyFixed.arrow (ihf ha.1 hΔ)).2
  | ite _ _ _ _ iht _ => exact fun ha hΔ => iht ha.2.1 hΔ
  | eq => exact fun _ _ _ _ => rfl

/-- A fixed type denotes the same type of values under every valuation. -/
theorem TyFixed.tyDenote {tc : TyConstrInterp} {τ : LMonoTy} (h : TyFixed τ) (vt vt' : TyVarVal) :
    TyDenote tc vt τ = TyDenote tc vt' τ := by
  simp only [TyDenote, h vt vt']

/-- Bound-variable valuations under two type-variable valuations that agree pointwise. -/
@[expose] def BVarsAgree {tc : TyConstrInterp} {vt vt' : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) (bv' : BVarVal tc vt' Δ) : Prop :=
  ∀ i t (h h' : Δ[i]? = some t), HEq (bv.get i h) (bv'.get i h')

/-- Extending agreeing valuations with related values keeps them agreeing. -/
theorem BVarsAgree.cons {tc : TyConstrInterp} {vt vt' : TyVarVal} {Δ : List LMonoTy} {a : LMonoTy}
    {bv : BVarVal tc vt Δ} {bv' : BVarVal tc vt' Δ} (h : BVarsAgree bv bv')
    {x : TyDenote tc vt a} {x' : TyDenote tc vt' a} (hx : HEq x x') :
    BVarsAgree (.cons x bv : BVarVal tc vt (a :: Δ)) (.cons x' bv') := by
  intro i t hi hi'
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rw [HList.get_cons_zero, HList.get_cons_zero]
    exact hx
  | succ j =>
    rw [HList.get_cons_succ, HList.get_cons_succ]
    exact h j t _ _

/-- An operator's value at equal sorts. -/
theorem heq_at_sorts {F : LSort → Type} (g : (s : LSort) → F s) {s s' : LSort}
    (h : s = s') : HEq (g s) (g s') := by subst h; rfl

/-- **An expression with fixed annotations denotes the same value under every type-variable
    valuation**, in a context of fixed types with agreeing bound-variable values. -/
theorem LExpr.denote_vt_heq {T : LExprParams} {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} (vt vt' : TyVarVal) :
    ∀ {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ),
      e.AnnotsFixed → (∀ t ∈ Δ, TyFixed t) →
      ∀ (bv : BVarVal tc vt Δ) (bv' : BVarVal tc vt' Δ), BVarsAgree bv bv' →
      HEq (LExpr.denote tc op fv vt bv e τ h) (LExpr.denote tc op fv vt' bv' e τ h) := by
  intro Δ e τ h
  induction h with
  | @const Δ' m c hw =>
    intro ha _ bv bv' _
    simp only [LExpr.denote]
    rw [denoteConst_cast_vt tc op vt vt' c (ha.tyDenote vt' vt)]
    exact cast_heq _ _
  | @op Δ' m o ty =>
    intro ha _ bv bv' _
    rw [denote_op, denote_op]
    exact heq_at_sorts (op o.name) ((ha ty rfl) vt vt')
  | @read x Δ' m ty hc =>
    intro ha _ bv bv' _
    rw [denote_fvar, denote_fvar]
    exact heq_at_sorts (fv x) ((ha ty rfl) vt vt')
  | bvar hi =>
    intro _ _ bv bv' hb
    simp only [LExpr.denote]
    exact hb _ _ _ _
  | abs hbody ih =>
    intro ha hΔ bv bv' hb
    have hat : TyFixed _ := ha.1 _ rfl
    have hΔ' : ∀ t ∈ _ :: _, TyFixed t := fun t ht =>
      (List.mem_cons.1 ht).elim (fun e => e ▸ hat) (hΔ t)
    have hrt := hbody.fixed ha.2 hΔ'
    rw [denote_abs bv hbody, denote_abs bv' hbody]
    exact heq_fun (hat.tyDenote vt vt') (hrt.tyDenote vt vt') fun x x' hx =>
      ih ha.2 hΔ' _ _ (hb.cons hx)
  | @quant qty Δ' tr τtr body m k nm htr hbody ihtr ihb =>
    intro ha hΔ bv bv' hb
    have hqt : TyFixed qty := ha.1 _ rfl
    have hΔ' : ∀ t ∈ qty :: Δ', TyFixed t := fun t ht =>
      (List.mem_cons.1 ht).elim (fun e => e ▸ hqt) (hΔ t)
    have hT := hqt.tyDenote (tc := tc) vt vt'
    have hP : ∀ (x : TyDenote tc vt qty),
        (LExpr.denote tc op fv vt (.cons x bv) body .bool hbody : Bool) =
          LExpr.denote tc op fv vt' (.cons (cast hT x) bv') body .bool hbody := fun x =>
      eq_of_heq (ihb ha.2.2 hΔ' _ _ (hb.cons (cast_heq hT x).symm))
    have hsurj : ∀ y : TyDenote tc vt' qty, ∃ x : TyDenote tc vt qty, cast hT x = y :=
      fun y => ⟨cast hT.symm y, by simp⟩
    apply heq_of_eq
    cases k with
    | all =>
      by_cases hall : ∀ x, (LExpr.denote tc op fv vt (.cons x bv) body .bool hbody : Bool) = true
      · rw [denote_quant_all_true bv hbody _ hall]
        refine (denote_quant_all_true bv' hbody _ fun y => ?_).symm
        obtain ⟨x, rfl⟩ := hsurj y
        rw [← hP x]; exact hall x
      · obtain ⟨w, hw⟩ := Classical.not_forall.mp hall
        have hwf := Bool.eq_false_iff.mpr hw
        rw [denote_quant_all_false bv hbody _ w hwf]
        exact (denote_quant_all_false bv' hbody _ (cast hT w) ((hP w) ▸ hwf)).symm
    | exist =>
      by_cases hex : ∃ x, (LExpr.denote tc op fv vt (.cons x bv) body .bool hbody : Bool) = true
      · obtain ⟨w, hw⟩ := hex
        rw [denote_quant_exist_true bv hbody _ w hw]
        exact (denote_quant_exist_true bv' hbody _ (cast hT w) ((hP w) ▸ hw)).symm
      · have hf : ∀ x, (LExpr.denote tc op fv vt (.cons x bv) body .bool hbody : Bool) = false :=
          fun x => Bool.eq_false_iff.mpr fun h => hex ⟨x, h⟩
        rw [denote_quant_exist_false bv hbody _ hf]
        refine (denote_quant_exist_false bv' hbody _ fun y => ?_).symm
        obtain ⟨x, rfl⟩ := hsurj y
        rw [← hP x]; exact hf x
  | app hfn harg ihf iha =>
    intro ha hΔ bv bv' hb
    rw [denote_app bv hfn harg, denote_app bv' hfn harg]
    obtain ⟨haf, hrf⟩ := TyFixed.arrow (hfn.fixed ha.1 hΔ)
    exact heq_app (haf.tyDenote vt vt') (hrf.tyDenote vt vt') (ihf ha.1 hΔ bv bv' hb)
      (iha ha.2 hΔ bv bv' hb)
  | ite hc ht he ihc iht ihe =>
    intro ha hΔ bv bv' hb
    rw [denote_ite bv hc ht he, denote_ite bv' hc ht he]
    have hcb : (LExpr.denote tc op fv vt bv _ .bool hc : Bool) =
        LExpr.denote tc op fv vt' bv' _ .bool hc := eq_of_heq (ihc ha.1 hΔ bv bv' hb)
    rw [hcb]
    cases LExpr.denote tc op fv vt' bv' _ .bool hc
    · exact ihe ha.2.2 hΔ bv bv' hb
    · exact iht ha.2.1 hΔ bv bv' hb
  | eq h1 h2 ih1 ih2 =>
    intro ha hΔ bv bv' hb
    have e1 := ih1 ha.1 hΔ bv bv' hb
    have e2 := ih2 ha.2 hΔ bv bv' hb
    have hiff : LExpr.denote tc op fv vt bv _ _ h1 = LExpr.denote tc op fv vt bv _ _ h2 ↔
        LExpr.denote tc op fv vt' bv' _ _ h1 = LExpr.denote tc op fv vt' bv' _ _ h2 := by
      constructor
      · intro h; exact eq_of_heq (e1.symm.trans ((heq_of_eq h).trans e2))
      · intro h; exact eq_of_heq (e1.trans ((heq_of_eq h).trans e2.symm))
    apply heq_of_eq
    by_cases hq : LExpr.denote tc op fv vt bv _ _ h1 = LExpr.denote tc op fv vt bv _ _ h2
    · rw [denote_eq_true bv h1 h2 _ hq, denote_eq_true bv' h1 h2 _ (hiff.1 hq)]
    · rw [denote_eq_false bv h1 h2 _ hq, denote_eq_false bv' h1 h2 _ (fun h => hq (hiff.2 h))]

end Lambda

end -- public section
