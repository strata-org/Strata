/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplificationRulesCorrect
public import Strata.Transform.EqualitySimplificationCorrect
import all Strata.Transform.EqualitySimplification
import all Strata.Transform.EqualitySimplificationRulesCorrect
import all Strata.DL.Lambda.LExprEvalDenote
import all Strata.DL.Lambda.LExprEvalAnnotateProps
import all Strata.DL.Lambda.Denote.LExprDenoteRewrite
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.DL.Lambda.LExprAnnotateBinder
import all Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.OperationalSemanticsProps
import Strata.DL.Lambda.LExprEvalFuelProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteBeta
import Strata.DL.Lambda.LExprWFProps

/-! # The witness rule of equality simplification is sound

`witnessRule` replaces an existential `∃ x : ty. body` by `true` when, for a candidate witness
`v` the facts suggest, the fact-free folding loop turns `body[v/x]` into `true`. One witness
proves an existential, so the rule needs no fact to hold: the facts only choose which values to
try. What it needs of them is `Facts.Ops`, which makes each value candidate typed at the
existential's type with operators consistent with the factory, as folding `body[v/x]` requires.
A candidate is a value, so it has no free variable.

Key theorems: `witnessRule_annRel`.
-/

namespace Core.EqualitySimplification

public section

open Lambda

/-- A value `addValues` returns is one it started with, or a value of the list it reads. -/
private theorem mem_addValues {F : Lambda.Factory CoreLParams} :
    ∀ (n : Nat) (vs acc : List Expression.Expr) (v : Expression.Expr),
      v ∈ addValues F n vs acc → v ∈ acc ∨ (v ∈ vs ∧ LExpr.isValue F v = true)
  | 0, _, _, _, h => by simp only [addValues] at h; exact .inl h
  | _ + 1, [], _, _, h => by simp only [addValues] at h; exact .inl h
  | n + 1, w :: ws, acc, v, h => by
    simp only [addValues] at h
    split at h
    · rename_i hw
      rcases mem_addValues n ws (w :: acc) v h with h | ⟨h, hv⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨.head _, by simp only [Bool.and_eq_true] at hw; exact hw.1⟩
        · exact .inl h
      · exact .inr ⟨.tail _ h, hv⟩
    · rcases mem_addValues (n + 1) ws acc v h with h | ⟨h, hv⟩
      · exact .inl h
      · exact .inr ⟨.tail _ h, hv⟩

/-- **A candidate witness is a value the facts record for a function `f : ty → bool`.** -/
private theorem mem_witnessCandidates {F : Lambda.Factory CoreLParams} {fs : Facts}
    {ty : LMonoTy} {fns : List (String × LMonoTy)} {v : Expression.Expr}
    (h : v ∈ witnessCandidates F fs ty fns) :
    ∃ f vs, fs.hints.get? (f, .arrow ty .bool) = some vs ∧ v ∈ vs ∧ LExpr.isValue F v = true := by
  unfold witnessCandidates at h
  generalize hT : fns.filter _ = typed at h
  have hkeys : ∀ key ∈ typed, key.2 = .arrow ty .bool := fun key hk => by
    rw [← hT] at hk
    have := (List.mem_filter.mp hk).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  suffices H : ∀ (keys : List (String × LMonoTy)) (acc : List Expression.Expr),
      (∀ key ∈ keys, key.2 = .arrow ty .bool) →
      (∀ w ∈ acc, ∃ f vs, fs.hints.get? (f, .arrow ty .bool) = some vs ∧ w ∈ vs ∧
        LExpr.isValue F w = true) →
      ∀ w ∈ keys.foldl (fun acc key => addValues F (witnessLimit - acc.length)
          (fs.hints.getD key []) acc) acc,
        ∃ f vs, fs.hints.get? (f, .arrow ty .bool) = some vs ∧ w ∈ vs ∧
          LExpr.isValue F w = true from
    H typed [] hkeys (fun _ h => by cases h) v h
  intro keys
  induction keys with
  | nil => intro acc _ hacc w hw; exact hacc w hw
  | cons key rest ih =>
    intro acc hk hacc w hw
    refine ih _ (fun k hk' => hk k (.tail _ hk')) (fun u hu => ?_) w hw
    rcases mem_addValues _ _ acc u hu with hu | ⟨hu, hv⟩
    · exact hacc u hu
    · obtain ⟨f, fty⟩ := key
      have hfty : fty = .arrow ty .bool := hk _ (.head _)
      subst hfty
      cases hg : fs.hints.get? (f, LMonoTy.arrow ty .bool) with
      | none =>
        simp [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg] at hu
      | some vs =>
        refine ⟨f, vs, hg, ?_, hv⟩
        simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg] using hu

/-- Substituting an expression consistent with a factory for a bound variable keeps operator
    consistency. -/
private theorem OpsConsistentR_betaReduceK {F : Lambda.Factory CoreLParams} {v : Expression.Expr}
    (hv : OpsConsistentR F v) {e : Expression.Expr} (he : OpsConsistentR F e) :
    ∀ k, OpsConsistentR F (LExpr.betaReduceK k (fun _ => v) e) := by
  induction he with
  | bvar =>
    intro k; simp only [LExpr.betaReduceK]
    split
    · exact LExpr.OpsConsistentR_liftBVars _ hv _
    · split <;> exact .bvar
  | const hc => intro k; simp only [LExpr.betaReduceK]; exact .const hc
  | read => intro k; simp only [LExpr.betaReduceK, LocShape.mapChildren_identifier]; exact .read
  | op_notin hn => intro k; simp only [LExpr.betaReduceK]; exact .op_notin hn
  | op_in hfn hty => intro k; simp only [LExpr.betaReduceK]; exact .op_in hfn hty
  | app _ _ ih1 ih2 => intro k; simp only [LExpr.betaReduceK]; exact .app (ih1 k) (ih2 k)
  | abs _ ih => intro k; simp only [LExpr.betaReduceK]; exact .abs (ih _)
  | ite _ _ _ ih1 ih2 ih3 =>
    intro k; simp only [LExpr.betaReduceK]; exact .ite (ih1 k) (ih2 k) (ih3 k)
  | eq _ _ ih1 ih2 => intro k; simp only [LExpr.betaReduceK]; exact .eq (ih1 k) (ih2 k)
  | quant _ _ ih1 ih2 => intro k; simp only [LExpr.betaReduceK]; exact .quant (ih1 _) (ih2 _)

/-- **The witness rule relates under every covering annotation and keeps operators
    consistent**, when the fold and the fact-free rules do and the facts' candidates are typed
    with consistent operators. -/
theorem witnessRule_annRel {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc} {fs : Facts} {fuel : Nat}
    (hfold : StepRelUntyped (AnnRel tc op) (OpsConsistentR F) (Simplify.fold F fuel))
    (hff : ∀ r ∈ factFreeRules F, RuleRelUntyped (AnnRel tc op) (OpsConsistentR F) r)
    (hfs : fs.Ops F) :
    RuleRelUntyped (AnnRel tc op) (OpsConsistentR F) (witnessRule F fs fuel) := by
  intro e r hr hP
  unfold witnessRule at hr
  split at hr
  case h_2 => cases hr
  rename_i m n ty tr body
  dsimp only at hr
  split at hr
  case isFalse => cases hr
  rename_i hany
  cases hr
  obtain ⟨v, hv, hprove⟩ := List.any_eq_true.mp hany
  obtain ⟨f, vs, hget, hvs, hval⟩ := mem_witnessCandidates hv
  obtain ⟨-, -, -, hhints⟩ := hfs
  obtain ⟨hvty, hvops⟩ := hhints f ty vs hget v hvs
  replace hvty := hvty hval
  have hvfree : LExpr.LExpr.getVars v = [] := isValue_getVars_nil F v hval
  have hbody := (OpsConsistentR.quant_inv hP).2
  have hloop := evalAndRewrite_relUntyped (annRel_relUntyped tc op) (opsConsistentR_upInv F)
    hff hfold foldRounds (LExpr.betaReduce v body)
    (OpsConsistentR_betaReduceK hvops hbody 0)
  generalize hR : Simplify.evalAndRewrite (Simplify.fold F fuel) (factFreeRules F) foldRounds
    (LExpr.betaReduce v body) = R at hloop hprove
  obtain ⟨mR, rfl⟩ : ∃ mR, R = .const mR (.boolConst true) := by
    unfold LExpr.isTrue at hprove; split at hprove
    · exact ⟨_, rfl⟩
    · cases hprove
  refine ⟨⟨fun y hy => by simp [LExpr.true, LExpr.boolConst] at hy, fun A hA τ h => ?_⟩,
    .const rfl⟩
  simp only [LExpr.LExpr.getVars, List.mem_append] at hA
  have h2 : LExpr.HasTypeA [] (LExpr.quant m .exist n (some ty) (tr.annotateFvars A)
      (body.annotateFvars A)) τ := by simpa using h
  obtain ⟨_, rfl, -, hb⟩ := HasTypeA.quant_inv h2
  have hcov : ∀ y ∈ LExpr.LExpr.getVars (LExpr.betaReduce v body), (A y).isSome := by
    intro y hy
    rcases List.mem_append.mp
        (LExpr.getVars_betaReduceK_subset v (fun _ _ h => h) body 0 hy) with hy | hy
    · exact hA y (.inr hy)
    · rw [hvfree] at hy; cases hy
  have hrel := hloop.1.2 A hcov
  have hann : (LExpr.betaReduce v body).annotateFvars A =
      LExpr.betaReduce v (body.annotateFvars A) := by
    have h := annotateFvars_betaReduceK A (fun _ => v) body 0
    rwa [annotateFvars_of_getVars_nil A hvfree] at h
  rw [hann] at hrel
  have htc := betaReduceK_typeCheck (s := fun _ => v) (aty := ty) (Δ := [])
    (fun _ => LExpr.HasTypeA_to_typeCheck hvty) (body.annotateFvars A) []
  have he' : LExpr.HasTypeA [] (LExpr.betaReduce v (body.annotateFvars A)) .bool := by
    rw [LExpr.HasTypeA_iff_typeCheck]
    show LExpr.typeCheck [] (LExpr.betaReduceK 0 (fun _ => v) (body.annotateFvars A)) = some .bool
    simp only [List.nil_append, List.length_nil] at htc
    rw [htc]; exact LExpr.HasTypeA_to_typeCheck hb
  obtain ⟨hR', hden⟩ := hrel .bool he'
  refine ⟨(LExpr.HasTypeA_iff_typeCheck _ _ _).mpr
    (by
      simp only [LExpr.true, LExpr.boolConst, LExpr.annotateFvars_const, LExpr.typeCheck_const,
        Option.ite_none_right_eq_some, Option.some.injEq]
      exact ⟨rfl, rfl⟩),
    fun fv vt bv => ?_⟩
  cases bv
  have hsub := betaReduceK_denote tc op fv vt (s := fun _ => v) (aty := ty)
    (fun _ => hvty) .nil (LExpr.denote tc op fv vt .nil v ty hvty) (fun _ => rfl)
    (body.annotateFvars A) [] .nil LMonoTy.bool hb he'
  have key : ∀ (mc : CoreLParams.mono.base.Metadata) (e : Expression.Expr)
      (h : LExpr.HasTypeA [] e LMonoTy.bool), e = .const mc (.boolConst true) →
        (LExpr.denote tc op fv vt .nil e LMonoTy.bool h : Bool) = true := by
    intro mc e h he; subst he; exact denote_boolConst tc op fv vt .nil h
  have hc : (LExpr.denote tc op fv vt .nil
      ((LExpr.const mR (.boolConst true) : Expression.Expr).annotateFvars A) LMonoTy.bool hR' :
      Bool) = true := key mR _ hR' (by simp)
  have h1 := (hden fv vt .nil).symm.trans hc
  have hw : (LExpr.denote tc op fv vt (.cons (LExpr.denote tc op fv vt .nil v ty hvty) .nil)
      (body.annotateFvars A) .bool hb : Bool) = true := hsub.symm.trans h1
  have hq := denote_quant_exist_true (fvarVal := fv) (opInterp := op) .nil hb h2 _ hw
  have hcongr : ∀ (e e' : Expression.Expr) (h : LExpr.HasTypeA [] e LMonoTy.bool)
      (h' : LExpr.HasTypeA [] e' LMonoTy.bool), e = e' →
        LExpr.denote tc op fv vt .nil e LMonoTy.bool h =
          LExpr.denote tc op fv vt .nil e' LMonoTy.bool h' := by
    intro e e' h h' he; subst he; rfl
  refine Eq.trans ?_ (hcongr _ _ h h2 (by simp)).symm
  exact (key valueLoc _ _ (by simp [LExpr.true, LExpr.boolConst])).trans hq.symm

end -- public section

end Core.EqualitySimplification
