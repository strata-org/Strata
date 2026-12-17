/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.Util.HListProps

/-! # Erasing type ascriptions keeps the denotation

A type ascription `(e : ty)` is the identity application `(λ x : ty. x) e`
(`LExpr.mkAscription`). Erasing the ascriptions of a well-typed expression
(`LExpr.eraseAscriptions`) keeps its type (`LExpr.HasTypeA_eraseAscriptions`) and its
denotation (`denote_eraseAscriptions`), in every model. Erasure commutes with annotating the
free variables and adds no free variable, so an expression that evaluates keeps its value
once its ascriptions are erased (`LExpr.denoteEval_eraseAscriptions`), and a well-typed one has
the same value as its erasure (`LExpr.denoteEval_eraseAscriptions_eq`). Without typing, the
converse fails: `(5 : bool)` has no value, and `5` has one.

The results sit in their own file, next to the beta-reduction results of `LExprDenoteBeta`
that they mirror, rather than in `LExprDenoteEvalProps`, which both files build on.

Key theorems: `Lambda.LExpr.HasTypeA_eraseAscriptions`, `Lambda.LExpr.denoteEval_eraseAscriptions`,
`Lambda.LExpr.denoteEval_eraseAscriptions_eq`.
-/

public section

namespace Lambda

variable {T : LExprParams}

/-- An ascription head is an identity abstraction. -/
private theorem isAscriptionHead_eq {f : LExprM T} (h : f.isAscriptionHead = true) :
    ∃ m n t m', f = .abs m n (some t) (.bvar m' 0) := by
  cases f with
  | abs m n ty b =>
    cases ty with
    | none => simp [LExpr.isAscriptionHead] at h
    | some t =>
      cases b with
      | bvar m' i =>
        cases i with
        | zero => exact ⟨m, n, t, m', rfl⟩
        | succ => simp [LExpr.isAscriptionHead] at h
      | _ => simp [LExpr.isAscriptionHead] at h
  | _ => simp [LExpr.isAscriptionHead] at h

/-- An identity abstraction `λ x : t. x` of type `aty → τ` has `t = τ` and `aty = τ`. -/
private theorem ascription_inv {Δ : List LMonoTy} {m m' : T.mono.base.Metadata} {n : String}
    {t aty τ : LMonoTy}
    (hf : LExpr.HasTypeA Δ (.abs m n (some t) (.bvar m' 0) : LExprM T) (LMonoTy.arrow aty τ)) :
    t = τ ∧ aty = τ := by
  obtain ⟨a', r', ht, harr, hb⟩ := HasTypeA.abs_inv_opt hf
  have hr : a' = r' := by simpa using HasTypeA.bvar_inv hb
  simp only [Option.some.injEq] at ht
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and, and_true] at harr
  obtain ⟨rfl, rfl⟩ := harr
  subst ht hr
  exact ⟨rfl, rfl⟩

/-- **Erasing the ascriptions keeps the type.** -/
theorem LExpr.HasTypeA_eraseAscriptions {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}
    (h : e.HasTypeA Δ τ) : e.eraseAscriptions.HasTypeA Δ τ := by
  induction h with
  | const hw => exact .const hw
  | op => exact .op
  | read hc => exact .read hc
  | bvar hi => exact .bvar hi
  | abs _ ih => exact .abs ih
  | quant _ _ ihtr ihb => exact .quant ihtr ihb
  | ite _ _ _ ihc iht ihf => exact .ite ihc iht ihf
  | eq _ _ ih1 ih2 => exact .eq ih1 ih2
  | app hf _ ihf iha =>
    simp only [LExpr.eraseAscriptions]
    split
    · next hh =>
      obtain ⟨_, _, _, _, rfl⟩ := isAscriptionHead_eq hh
      obtain ⟨_, rfl⟩ := ascription_inv hf
      exact iha
    · exact .app ihf iha

variable (tc : TyConstrInterp) (op : OpInterp tc) (fv : FreeVarVal T tc) (vt : TyVarVal)

/-- **Erasing the ascriptions keeps the denotation**, in any context of bound variables. -/
private theorem denote_eraseAscriptions :
    ∀ (e : LExprM T) {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {τ : LMonoTy}
      (h : e.HasTypeA Δ τ) (h' : e.eraseAscriptions.HasTypeA Δ τ),
      LExpr.denote tc op fv vt bv e.eraseAscriptions τ h' = LExpr.denote tc op fv vt bv e τ h := by
  intro e
  induction e with
  | const | op | read | bvar => intro Δ bv τ h h'; rfl
  | abs m n ty b ih =>
    intro Δ bv τ h h'
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some aty =>
      obtain ⟨rty, rfl, hb⟩ := HasTypeA.abs_inv h
      have hb' := LExpr.HasTypeA_eraseAscriptions hb
      simp only [LExpr.eraseAscriptions] at h' ⊢
      rw [denote_abs _ hb' h', denote_abs _ hb h]
      funext x
      exact ih (.cons x bv) hb hb'
  | quant m k n ty tr b ihtr ihb =>
    intro Δ bv τ h h'
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some qty =>
      obtain ⟨_, rfl, _, hb⟩ := HasTypeA.quant_inv h
      have hb' := LExpr.HasTypeA_eraseAscriptions hb
      simp only [LExpr.eraseAscriptions] at h' ⊢
      exact denote_quant_congr hb' hb h' h fun x => ihb (.cons x bv) hb hb'
  | ite m c t f ihc iht ihf =>
    intro Δ bv τ h h'
    obtain ⟨hc, ht, hf⟩ := HasTypeA.ite_inv h
    have hc' := LExpr.HasTypeA_eraseAscriptions hc
    have ht' := LExpr.HasTypeA_eraseAscriptions ht
    have hf' := LExpr.HasTypeA_eraseAscriptions hf
    simp only [LExpr.eraseAscriptions] at h' ⊢
    rw [denote_ite _ hc' ht' hf' h', denote_ite _ hc ht hf h, ihc bv hc hc', iht bv ht ht',
      ihf bv hf hf']
  | eq m a b iha ihb =>
    intro Δ bv τ h h'
    obtain ⟨ty, rfl, ha, hb⟩ := HasTypeA.eq_inv h
    have ha' := LExpr.HasTypeA_eraseAscriptions ha
    have hb' := LExpr.HasTypeA_eraseAscriptions hb
    simp only [LExpr.eraseAscriptions] at h' ⊢
    by_cases heq : LExpr.denote tc op fv vt bv a ty ha = LExpr.denote tc op fv vt bv b ty hb
    · rw [denote_eq_true _ ha' hb' h' (by rw [iha bv ha ha', ihb bv hb hb']; exact heq),
        denote_eq_true _ ha hb h heq]
    · rw [denote_eq_false _ ha' hb' h' (by rw [iha bv ha ha', ihb bv hb hb']; exact heq),
        denote_eq_false _ ha hb h heq]
  | app m f a ihf iha =>
    intro Δ bv τ h h'
    obtain ⟨aty, hf, ha⟩ := HasTypeA.app_inv h
    have ha' := LExpr.HasTypeA_eraseAscriptions ha
    revert h'
    simp only [LExpr.eraseAscriptions]
    split
    · next hh =>
      intro h'
      obtain ⟨_, _, _, _, rfl⟩ := isAscriptionHead_eq hh
      obtain ⟨rfl, rfl⟩ := ascription_inv hf
      have hb : LExpr.HasTypeA (aty :: Δ) (LExpr.bvar (T := T.mono) (L := Identifier T.IDMeta) ‹_› 0) aty := .bvar rfl
      rw [denote_app _ hf ha h, denote_abs _ hb hf]
      simp only [denote_bvar]
      exact iha bv ha _
    · intro h'
      have hf' := LExpr.HasTypeA_eraseAscriptions hf
      rw [denote_app _ hf' ha' h', denote_app _ hf ha h, ihf bv hf hf', iha bv ha ha']

/-- Annotating the free variables keeps an ascription head. -/
private theorem isAscriptionHead_annotateFvars (ann : Identifier T.IDMeta → Option LMonoTy)
    (f : LExprM T) : (f.annotateFvars ann).isAscriptionHead = f.isAscriptionHead := by
  cases f with
  | abs m n ty b =>
    cases ty <;> cases b <;> simp only [LExpr.annotateFvars] <;> (try split) <;> rfl
  | _ => simp only [LExpr.annotateFvars, LExpr.isAscriptionHead]

/-- Erasing the ascriptions commutes with annotating the free variables. -/
private theorem LExpr.annotateFvars_eraseAscriptions (ann : Identifier T.IDMeta → Option LMonoTy) :
    ∀ e : LExprM T,
      e.eraseAscriptions.annotateFvars ann = (e.annotateFvars ann).eraseAscriptions := by
  intro e
  induction e with
  | app m f a ihf iha =>
    by_cases hh : f.isAscriptionHead = true <;>
      simp [LExpr.eraseAscriptions, isAscriptionHead_annotateFvars, hh, ihf, iha]
  | _ => simp_all [LExpr.eraseAscriptions]

/-- Erasing the ascriptions adds no free variable. -/
private theorem LExpr.getVars_eraseAscriptions_subset :
    ∀ e : LExprM T, LExpr.LExpr.getVars e.eraseAscriptions ⊆ LExpr.LExpr.getVars e := by
  intro e
  induction e with
  | app m f a ihf iha =>
    by_cases hh : f.isAscriptionHead = true <;> intro x hx <;>
      simp only [LExpr.eraseAscriptions, hh, ↓reduceIte, Bool.false_eq_true,
        LExpr.LExpr.getVars, List.mem_append] at hx ⊢
    · exact .inr (iha hx)
    · rcases hx with hx | hx
      · exact .inl (ihf hx)
      · exact .inr (iha hx)
  | _ =>
    intro x hx
    simp only [LExpr.eraseAscriptions, LExpr.LExpr.getVars, List.mem_append] at hx ⊢
    grind [List.Subset]

/-- **An expression that evaluates keeps its value once its ascriptions are erased.** -/
theorem LExpr.denoteEval_eraseAscriptions [DecidableEq T.IDMeta] {M : ModeledFactory T}
    {σ : ValStore T} {e : LExprM T} {v : SemValue}
    (hv : e.denoteEval M σ = some v) : e.eraseAscriptions.denoteEval M σ = some v := by
  obtain ⟨hd, τ, hT, hg, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hv
  have hT' : (e.eraseAscriptions.annotateFvars σ.ann).HasTypeA [] τ := by
    rw [LExpr.annotateFvars_eraseAscriptions]
    exact LExpr.HasTypeA_eraseAscriptions hT
  refine LExpr.denoteEval_eq_some_iff.mpr
    ⟨fun x hx => hd x (LExpr.getVars_eraseAscriptions_subset e hx), τ, hT', hg, ?_⟩
  unfold LExpr.denoteEvalResult
  congr 1
  letI := M.model.allInhabited
  have hT'' := LExpr.HasTypeA_eraseAscriptions hT
  have hden := denote_eraseAscriptions M.model.tcInterp M.model.opInterp
    (σ.fvarVal M.model.tcInterp) M.tyVarVal (e.annotateFvars σ.ann) .nil hT hT''
  change LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp) M.tyVarVal .nil
      (e.annotateFvars σ.ann) τ hT =
    LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp) M.tyVarVal .nil
      (e.eraseAscriptions.annotateFvars σ.ann) τ hT'
  rw [← hden]
  have heqE : ∀ {e₁ e₂ : LExprM T} (he : e₁ = e₂) (h₁ : e₁.HasTypeA [] τ)
      (h₂ : e₂.HasTypeA [] τ),
      LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp) M.tyVarVal
          .nil e₁ τ h₁ =
        LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp) M.tyVarVal
          .nil e₂ τ h₂ := by
    intro e₁ e₂ he h₁ h₂
    subst he
    rfl
  exact heqE (LExpr.annotateFvars_eraseAscriptions σ.ann e).symm _ _

/-- **A well-typed expression and its erasure have the same value**: when the annotated `e`
    has a ground type, both evaluate, to the same value. -/
theorem LExpr.denoteEval_eraseAscriptions_eq [DecidableEq T.IDMeta] {M : ModeledFactory T}
    {σ : ValStore T} {e : LExprM T} {τ : LMonoTy}
    (hd : σ.Defines M.model.tcInterp e) (hT : (e.annotateFvars σ.ann).HasTypeA [] τ)
    (hg : τ.IsGround) :
    e.eraseAscriptions.denoteEval M σ = e.denoteEval M σ := by
  have hv : e.denoteEval M σ = some (e.denoteEvalResult M σ τ hT) :=
    LExpr.denoteEval_eq_some_iff.mpr ⟨hd, τ, hT, hg, rfl⟩
  rw [hv, LExpr.denoteEval_eraseAscriptions hv]

end Lambda

end -- public section
