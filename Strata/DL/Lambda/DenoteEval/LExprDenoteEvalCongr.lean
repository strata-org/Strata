/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubst
import all Strata.DL.Lambda.DenoteEval.LExprDenoteBeta
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalMeta
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
import Strata.DL.Lambda.FactoryProps

/-! # Congruence of evaluation

An expression whose operator, abstraction and quantifier annotations are ground
(`LExpr.AnnGround`) has a ground type wherever it type checks in a store binding its free
variables (`LExpr.HasTypeA.isGround`).  So an application or an equality of such expressions
evaluates only when its parts do (`LExpr.denoteEval_app_parts`, `LExpr.denoteEval_eq_parts`);
a conditional does so in any case (`LExpr.denoteEval_ite_iff`).  Evaluation depends only on the
values of the parts: replacing them by expressions with the same values (both have none, or the
same one) keeps the value of the node (`LExpr.denoteEval_app_congr`, `LExpr.denoteEval_eq_congr`,
`LExpr.denoteEval_ite_congr`).  The proof of the case in which every part evaluates replaces the
parts by distinct variables holding their values (`LExpr.denoteEval_substFvarsBy_congr`).

Key definitions: `LExpr.AnnGround`.

Contracting a redex `(λ aty. b) v` whose argument evaluates to a value of the sort `aty` keeps
the value (`LExpr.denoteEval_subst_beta`), from the typing of the substitution
(`LExpr.typeCheck_substK`), its commutation with the annotation of free variables
(`LExpr.annotateFvars_substK`) and the denotation of a redex (`LExpr.denote_app_abs`).

Ground annotations survive rewriting: replacing the root's metadata, substituting terms with
ground annotations for free variables (`LExpr.AnnGround.substFvarsFromEnv`,
`LExpr.AnnGround.substFvarsLifting`), shifting bound variables, changing metadata
(`LExpr.AnnGround.of_eraseMetadata`); the arguments of a call have them
(`LExpr.AnnGround.callOfLFunc_args`), and so has a term whose annotations have no free type
variables (`LExpr.AnnGround.of_exprAnnotTys`).

Key theorems: `LExpr.HasTypeA.isGround`, `LExpr.denoteEval_substFvarsBy_congr`,
`LExpr.denoteEval_app_congr`, `LExpr.denoteEval_eq_congr`, `LExpr.denoteEval_ite_congr`,
`LExpr.typeCheck_substK`, `LExpr.annotateFvars_substK`, `LExpr.denote_app_abs`,
`LExpr.denoteEval_subst_beta`. -/

namespace Lambda

public section

variable {T : LExprParams}

/-- Every type annotation of an operator, an abstraction or a quantifier of `e` is ground.
    Annotations of free variables are not constrained: evaluation replaces them by the sorts of
    the stored values. -/
@[expose] def LExpr.AnnGround : LExprM T → Prop
  | .const _ _ | .bvar _ _ | .read _ _ _ => True
  | .op _ _ ty => ∀ τ, ty = some τ → τ.IsGround
  | .abs _ _ ty e => (∀ τ, ty = some τ → τ.IsGround) ∧ LExpr.AnnGround e
  | .quant _ _ _ ty tr e => (∀ τ, ty = some τ → τ.IsGround) ∧ LExpr.AnnGround tr ∧
      LExpr.AnnGround e
  | .app _ f a => LExpr.AnnGround f ∧ LExpr.AnnGround a
  | .ite _ c t e => LExpr.AnnGround c ∧ LExpr.AnnGround t ∧ LExpr.AnnGround e
  | .eq _ a b => LExpr.AnnGround a ∧ LExpr.AnnGround b

/-- A function type is ground exactly when its domain and codomain are. -/
private theorem LMonoTy.IsGround.arrow_iff {a b : LMonoTy} :
    (LMonoTy.arrow a b).IsGround ↔ a.IsGround ∧ b.IsGround := by
  simp [LMonoTy.IsGround, LMonoTy.arrow, LMonoTy.substTyVars, LMonoTy.substTyVars.map,
    LSort.toMonoTy, LSort.toMonoTy.map]

/-- **Typing at ground types.**  An expression with ground annotations and ground annotations
    on its free variables has a ground type in a context of ground types. -/
theorem LExpr.HasTypeA.isGround {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}
    (h : e.HasTypeA Δ τ) (hΔ : ∀ t ∈ Δ, t.IsGround) (hg : e.AnnGround)
    (hfv : ∀ x ty, (x, some ty) ∈ e.freeVars → ty.IsGround) : τ.IsGround := by
  induction h with
  | const => exact LConst.ty_isGround _
  | op => exact hg _ rfl
  | @read l Δ' m ty hc =>
    exact hfv l ty (by simp)
  | bvar hi => exact hΔ _ (List.mem_of_getElem? hi)
  | abs _ ih =>
    refine LMonoTy.IsGround.arrow_iff.2 ⟨hg.1 _ rfl, ih ?_ hg.2 fun x ty hx => hfv x ty ?_⟩
    · exact fun t ht => (List.mem_cons.1 ht).elim (· ▸ hg.1 _ rfl) (hΔ t)
    · simpa using hx
  | quant => rfl
  | app _ _ ihf _ =>
    exact (LMonoTy.IsGround.arrow_iff.1 (ihf hΔ hg.1 fun x ty hx =>
      hfv x ty (by simp [hx]))).2
  | ite _ _ _ _ iht _ =>
    exact iht hΔ hg.2.1 fun x ty hx => hfv x ty (by simp [hx])
  | eq => rfl

/-- Overwriting the annotations of free variables keeps the ground annotations of operators,
    abstractions and quantifiers. -/
private theorem LExpr.AnnGround.annotateFvars {e : LExprM T}
    (ann : Identifier T.IDMeta → Option LMonoTy) (h : e.AnnGround) :
    (e.annotateFvars ann).AnnGround := by
  induction e with
  | const | bvar | read => simp [LExpr.AnnGround]
  | op => simpa using h
  | abs _ _ _ _ ih => rw [LExpr.annotateFvars_abs]; exact ⟨h.1, ih h.2⟩
  | quant _ _ _ _ _ _ iht ihe => rw [LExpr.annotateFvars_quant]; exact ⟨h.1, iht h.2.1, ihe h.2.2⟩
  | app _ _ _ ihf iha => rw [LExpr.annotateFvars_app]; exact ⟨ihf h.1, iha h.2⟩
  | ite _ _ _ _ ihc iht ihe => rw [LExpr.annotateFvars_ite]; exact ⟨ihc h.1, iht h.2.1, ihe h.2.2⟩
  | eq _ _ _ iha ihb => rw [LExpr.annotateFvars_eq]; exact ⟨iha h.1, ihb h.2⟩

/-! ## Ground annotations under rewriting -/

/-- Replacing the root's metadata keeps ground annotations. -/
theorem LExpr.AnnGround.replaceMetadata1 {m : T.Metadata} {e : LExprM T}
    (h : e.AnnGround) : (LExpr.replaceMetadata1 m e).AnnGround := by
  cases e <;> exact h

/-- Substituting terms with ground annotations from `env` for free variables keeps ground
    annotations. -/
theorem LExpr.AnnGround.substFvarsFromEnv {env : Env T}
    (henv : ∀ x u, env x = some u → u.AnnGround) :
    ∀ {e : LExprM T}, e.AnnGround → (LExpr.substFvarsFromEnv env e).AnnGround := by
  intro e
  induction e with
  | const | op | bvar => intro h; simpa using h
  | read m x _ =>
    intro h
    rw [LExpr.substFvarsFromEnv_read_identifier]
    split
    · rename_i u hu; exact LExpr.AnnGround.replaceMetadata1 (henv x u hu)
    · exact h
  | abs _ _ _ _ ih => intro h; rw [LExpr.substFvarsFromEnv_abs]; exact ⟨h.1, ih h.2⟩
  | quant _ _ _ _ _ _ iht ihe =>
    intro h; rw [LExpr.substFvarsFromEnv_quant]; exact ⟨h.1, iht h.2.1, ihe h.2.2⟩
  | app _ _ _ ihf iha => intro h; rw [LExpr.substFvarsFromEnv_app]; exact ⟨ihf h.1, iha h.2⟩
  | ite _ _ _ _ ihc iht ihe =>
    intro h; rw [LExpr.substFvarsFromEnv_ite]; exact ⟨ihc h.1, iht h.2.1, ihe h.2.2⟩
  | eq _ _ _ iha ihb => intro h; rw [LExpr.substFvarsFromEnv_eq]; exact ⟨iha h.1, ihb h.2⟩

/-- Terms equal up to metadata have ground annotations alike. -/
theorem LExpr.AnnGround.of_eraseMetadata :
    ∀ {a b : LExprM T}, a.eraseMetadata = b.eraseMetadata → a.AnnGround → b.AnnGround := by
  intro a
  induction a with
  | const | bvar | read =>
    intro b h _
    cases b <;> simp_all [LExpr.eraseMetadata, LExpr.replaceMetadata, LExpr.AnnGround]
  | op m n ty =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.op.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ha
  | abs m n ty e ih =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.abs.injEq] at h
    obtain ⟨-, rfl, rfl, h⟩ := h
    exact ⟨ha.1, ih h ha.2⟩
  | quant m k n ty tr e ih1 ih2 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.quant.injEq] at h
    obtain ⟨-, rfl, rfl, rfl, h1, h2⟩ := h
    exact ⟨ha.1, ih1 h1 ha.2.1, ih2 h2 ha.2.2⟩
  | app m f x ih1 ih2 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.app.injEq] at h
    obtain ⟨-, h1, h2⟩ := h
    exact ⟨ih1 h1 ha.1, ih2 h2 ha.2⟩
  | ite m c t e ih1 ih2 ih3 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.ite.injEq] at h
    obtain ⟨-, h1, h2, h3⟩ := h
    exact ⟨ih1 h1 ha.1, ih2 h2 ha.2.1, ih3 h3 ha.2.2⟩
  | eq m x y ih1 ih2 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq,
      LExpr.eq.injEq] at h
    obtain ⟨-, h1, h2⟩ := h
    exact ⟨ih1 h1 ha.1, ih2 h2 ha.2⟩

/-- Shifting bound variables keeps ground annotations. -/
theorem LExpr.AnnGround.liftBVars {n : Nat} :
    ∀ {e : LExprM T} {c : Nat}, e.AnnGround → (LExpr.liftBVars n e c).AnnGround := by
  intro e
  induction e with
  | const | op => intro c h; simpa only [LExpr.liftBVars] using h
  | read => intro c h; simpa only [LExpr.liftBVars, LocShape.mapChildren_identifier] using h
  | bvar m i => intro c _; simp only [LExpr.liftBVars]; split <;> trivial
  | abs _ _ _ _ ih => intro c h; simp only [LExpr.liftBVars]; exact ⟨h.1, ih h.2⟩
  | quant _ _ _ _ _ _ iht ihe =>
    intro c h; simp only [LExpr.liftBVars]; exact ⟨h.1, iht h.2.1, ihe h.2.2⟩
  | app _ _ _ ihf iha => intro c h; simp only [LExpr.liftBVars]; exact ⟨ihf h.1, iha h.2⟩
  | ite _ _ _ _ ihc iht ihe =>
    intro c h; simp only [LExpr.liftBVars]; exact ⟨ihc h.1, iht h.2.1, ihe h.2.2⟩
  | eq _ _ _ iha ihb => intro c h; simp only [LExpr.liftBVars]; exact ⟨iha h.1, ihb h.2⟩

/-- `substFvarsLifting.go` keeps ground annotations when the substituted terms have them. -/
private theorem LExpr.AnnGround.substFvarsLifting_go [BEq T.IDMeta] [DecidableEq T.IDMeta]
    {sm : Map T.Identifier (LExprM T)} (hsm : ∀ x t, sm.find? x = some t → t.AnnGround) :
    ∀ {e : LExprM T} {d : Nat}, e.AnnGround → (LExpr.substFvarsLifting.go sm e d).AnnGround := by
  intro e
  induction e with
  | const | op | bvar => intro d h; simpa using h
  | read m x ty =>
    intro d h
    rw [LExpr.substFvarsLifting_go_read_identifier]
    split
    · rename_i t ht
      exact LExpr.AnnGround.replaceMetadata1 (LExpr.AnnGround.liftBVars (hsm x t ht))
    · exact h
  | abs _ _ _ _ ih => intro d h; rw [LExpr.substFvarsLifting_go_abs]; exact ⟨h.1, ih h.2⟩
  | quant _ _ _ _ _ _ iht ihe =>
    intro d h; rw [LExpr.substFvarsLifting_go_quant]; exact ⟨h.1, iht h.2.1, ihe h.2.2⟩
  | app _ _ _ ihf iha => intro d h; rw [LExpr.substFvarsLifting_go_app]; exact ⟨ihf h.1, iha h.2⟩
  | ite _ _ _ _ ihc iht ihe =>
    intro d h; rw [LExpr.substFvarsLifting_go_ite]; exact ⟨ihc h.1, iht h.2.1, ihe h.2.2⟩
  | eq _ _ _ iha ihb => intro d h; rw [LExpr.substFvarsLifting_go_eq]; exact ⟨iha h.1, ihb h.2⟩

/-- Substituting terms with ground annotations for free variables (`substFvarsLifting`) keeps
    ground annotations. -/
theorem LExpr.AnnGround.substFvarsLifting [BEq T.IDMeta] [DecidableEq T.IDMeta]
    {sm : Map T.Identifier (LExprM T)}
    (hsm : ∀ x t, sm.find? x = some t → t.AnnGround) {e : LExprM T} (h : e.AnnGround) :
    (LExpr.substFvarsLifting e sm).AnnGround := by
  unfold LExpr.substFvarsLifting
  split
  · exact h
  · exact LExpr.AnnGround.substFvarsLifting_go hsm h

/-- Every argument `getLFuncCall.go` collects has ground annotations, when the term and the
    accumulator have them. -/
private theorem LExpr.AnnGround.getLFuncCall_go {e : LExprM T} {acc : List (LExprM T)}
    (h : e.AnnGround) (hacc : ∀ a ∈ acc, a.AnnGround) :
    ∀ a ∈ (getLFuncCall.go e acc).2, a.AnnGround := by
  fun_induction getLFuncCall.go e acc with
  | case1 acc m m' e' arg1 arg2 ih =>
    refine ih h.1.1 fun a ha => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · exact h.1.2
    · exact h.2
    · exact hacc a ha
  | case2 acc m m' fn fnty arg1 =>
    intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha
    · exact h.2
    · exact hacc a ha
  | case3 e acc => exact hacc

/-- The arguments of a call (`FactoryG.callOfLFunc`) with ground annotations have ground
    annotations. -/
theorem LExpr.AnnGround.callOfLFunc_args {F : Factory T} {e callee : LExprM T}
    {args : List (LExprM T)} {fn : LFunc T} (h : e.AnnGround)
    (hcall : F.callOfLFunc e = some (callee, args, fn)) : ∀ a ∈ args, a.AnnGround := by
  have hgl := callOfLFunc_getLFuncCall hcall
  have hargs : args = (getLFuncCall.go e []).2 := by
    simp only [getLFuncCall] at hgl; rw [hgl]
  rw [hargs]
  exact LExpr.AnnGround.getLFuncCall_go h (by simp)

/-- An expression whose annotations (`exprAnnotTys`) have no free type variables has ground
    annotations. -/
theorem LExpr.AnnGround.of_exprAnnotTys : ∀ {e : LExprM T},
    (∀ τ ∈ exprAnnotTys e, LMonoTy.freeVars τ = []) → e.AnnGround
  | .const _ _, _ | .bvar _ _, _ | .read _ _ _, _ => trivial
  | .op _ _ ty, h => fun τ hτ => LMonoTy.IsGround.of_freeVars_eq_nil
    (h τ (by simp [hτ]))
  | .abs _ _ ty e, h =>
    ⟨fun τ hτ => LMonoTy.IsGround.of_freeVars_eq_nil (h τ (by simp [hτ])),
      LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ])⟩
  | .quant _ _ _ ty tr e, h =>
    ⟨fun τ hτ => LMonoTy.IsGround.of_freeVars_eq_nil (h τ (by simp [hτ])),
      LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ]),
      LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ])⟩
  | .app _ f a, h =>
    ⟨LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ]),
      LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ])⟩
  | .ite _ c t f, h =>
    ⟨LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ]),
      LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ]),
      LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ])⟩
  | .eq _ a b, h =>
    ⟨LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ]),
      LExpr.AnnGround.of_exprAnnotTys fun τ hτ => h τ (by simp [hτ])⟩

variable [DecidableEq T.IDMeta]

/-- In a store binding every free variable of `e`, the annotated `e` annotates each free
    variable with a ground type: the type of the sort of its value. -/
private theorem ValStore.Defines.annotated_ground {σ : ValStore T} {tc : TyConstrInterp}
    {e : LExprM T} (hd : σ.Defines tc e) :
    ∀ x ty, (x, some ty) ∈ (e.annotateFvars σ.ann).freeVars → ty.IsGround := by
  intro x ty hx
  obtain ⟨⟨ty', hx'⟩, hann⟩ := LExpr.mem_freeVars_annotateFvars hx
  obtain ⟨v, hv, -⟩ := hd x (LExpr.mem_getVars_of_mem_freeVars hx')
  obtain rfl := Option.some.inj
    (hann _ (by simp [ValStore.ann, hv] : σ.ann x = some v.sort.toMonoTy))
  exact LSort.toMonoTy_isGround _


/-- **An application evaluates only when its parts do**, for a function with ground
    annotations. -/
theorem LExpr.denoteEval_app_parts {M : ModeledFactory T} {σ : ValStore T} {m : T.Metadata}
    {f a : LExprM T} {v : SemValue} (hf : f.AnnGround)
    (h : (LExpr.app m f a).denoteEval M σ = some v) :
    (∃ w, f.denoteEval M σ = some w) ∧ ∃ w, a.denoteEval M σ = some w := by
  obtain ⟨hd, τ, hτ, -, -⟩ := LExpr.denoteEval_eq_some_iff.mp h
  rw [LExpr.annotateFvars_app] at hτ
  cases hτ with
  | app hfT haT =>
    have hdf := hd.mono (e' := f) fun x ty hx => ⟨ty, by simp [hx]⟩
    have hgf := hfT.isGround (by simp) (hf.annotateFvars _) hdf.annotated_ground
    refine ⟨⟨_, LExpr.denoteEval_of_hasTypeA hdf hfT hgf⟩, ?_⟩
    have hda := hd.mono (e' := a) fun x ty hx => ⟨ty, by simp [hx]⟩
    exact ⟨_, LExpr.denoteEval_of_hasTypeA hda haT (LMonoTy.IsGround.arrow_iff.1 hgf).1⟩

/-- **An equality evaluates only when its sides do**, for a left side with ground
    annotations. -/
theorem LExpr.denoteEval_eq_parts {M : ModeledFactory T} {σ : ValStore T} {m : T.Metadata}
    {a b : LExprM T} {v : SemValue} (ha : a.AnnGround)
    (h : (LExpr.eq m a b).denoteEval M σ = some v) :
    (∃ w, a.denoteEval M σ = some w) ∧ ∃ w, b.denoteEval M σ = some w := by
  obtain ⟨hd, τ, hτ, -, -⟩ := LExpr.denoteEval_eq_some_iff.mp h
  rw [LExpr.annotateFvars_eq] at hτ
  cases hτ with
  | eq haT hbT =>
    have hda := hd.mono (e' := a) fun x ty hx => ⟨ty, by simp [hx]⟩
    have hga := haT.isGround (by simp) (ha.annotateFvars _) hda.annotated_ground
    refine ⟨⟨_, LExpr.denoteEval_of_hasTypeA hda haT hga⟩, ?_⟩
    have hdb := hd.mono (e' := b) fun x ty hx => ⟨ty, by simp [hx]⟩
    exact ⟨_, LExpr.denoteEval_of_hasTypeA hdb hbT hga⟩

/-- **Substituting expressions with equal values.**  Two substitutions that send each free
    variable of `E` to expressions with the same value give `E` the same value. -/
theorem LExpr.denoteEval_substFvarsBy_congr {M : ModeledFactory T} {σ : ValStore T}
    (E : LExprM T) (l₁ l₂ : Identifier T.IDMeta → Option (LExprM T))
    (h : ∀ x ty, (x, ty) ∈ E.freeVars → ∃ r₁ r₂ w, l₁ x = some r₁ ∧ l₂ x = some r₂ ∧
      r₁.denoteEval M σ = some w ∧ r₂.denoteEval M σ = some w) :
    (E.substFvarsBy l₁).denoteEval M σ = (E.substFvarsBy l₂).denoteEval M σ := by
  let σh : ValStore T := fun x => (l₁ x).bind (·.denoteEval M σ)
  have key : ∀ l : Identifier T.IDMeta → Option (LExprM T), (∀ x ty, (x, ty) ∈ E.freeVars →
      ∃ r w, l x = some r ∧ σh x = some w ∧ r.denoteEval M σ = some w) →
      (E.substFvarsBy l).denoteEval M σ = E.denoteEval M σh := fun l hl =>
    LExpr.denoteEval_substFvarsBy_of_denoteEval l E
      (fun x ty r hx h => (hl x ty hx).elim fun _ ⟨_, h1, hs, e⟩ => by
        cases h1.symm.trans h
        exact ⟨by simp [hs], e.trans hs.symm⟩)
      fun x ty hx h => (hl x ty hx).elim fun _ ⟨_, h1, _⟩ => by simp [h1] at h
  refine (key l₁ fun x ty hx => ?_).trans (key l₂ fun x ty hx => ?_).symm <;>
    obtain ⟨r₁, r₂, w, h1, h2, e1, e2⟩ := h x ty hx
  · exact ⟨r₁, w, h1, by simp [σh, h1, e1], e1⟩
  · exact ⟨r₂, w, h2, by simp [σh, h1, e1], e2⟩

/-- The two-place substitution sending `x` to `r` and `y` to `s`. -/
private abbrev look2 (x y : Identifier T.IDMeta) (r s : LExprM T) :
    Identifier T.IDMeta → Option (LExprM T) :=
  fun z => if z = x then some r else if z = y then some s else none

/-- An expression that evaluates only when a part with no value does has no value. -/
private theorem none_of_part {X Y : Option SemValue} (hp : ∀ v, X = some v → ∃ w, Y = some w)
    (hY : Y = none) : X = none :=
  Option.eq_none_iff_forall_ne_some.2 fun v h => (hp v h).elim fun _ hw => by simp [hY] at hw

/-- **Congruence of applications.**  Replacing the function and the argument of an application
    by expressions with the same values keeps its value, for functions with ground annotations.
    `x` and `y` are any two distinct identifiers. -/
theorem LExpr.denoteEval_app_congr [Inhabited T.IDMeta] {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata}
    (x y : Identifier T.IDMeta) (hxy : x ≠ y) {f f' a a' : LExprM T}
    (hf : f.AnnGround) (hf' : f'.AnnGround)
    (hfe : f'.denoteEval M σ = f.denoteEval M σ) (hae : a'.denoteEval M σ = a.denoteEval M σ) :
    (LExpr.app m f' a').denoteEval M σ = (LExpr.app m f a).denoteEval M σ := by
  rcases hfv : f.denoteEval M σ with _ | wf
  · rw [none_of_part (fun _ h => (LExpr.denoteEval_app_parts hf' h).1) (hfe.trans hfv),
      none_of_part (fun _ h => (LExpr.denoteEval_app_parts hf h).1) hfv]
  rcases hav : a.denoteEval M σ with _ | wa
  · rw [none_of_part (fun _ h => (LExpr.denoteEval_app_parts hf' h).2) (hae.trans hav),
      none_of_part (fun _ h => (LExpr.denoteEval_app_parts hf h).2) hav]
  have h := LExpr.denoteEval_substFvarsBy_congr (M := M) (σ := σ)
    (.app m (.read m x none) (.read m y none)) (look2 x y f' a') (look2 x y f a)
    fun z ty hz => by
      simp only [LExpr.freeVars_app, LExpr.freeVars_read_identifier, List.mem_append, List.mem_singleton,
        Prod.mk.injEq] at hz
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨f', f, wf, by simp [look2], by simp [look2], hfe.trans hfv, hfv⟩
      · exact ⟨a', a, wa, by simp [look2, hxy.symm], by simp [look2, hxy.symm], hae.trans hav, hav⟩
  have key : ∀ p q : LExprM T,
      (LExpr.app m (LExpr.replaceMetadata1 m p) (LExpr.replaceMetadata1 m q)).denoteEval M σ =
        (LExpr.app m p q).denoteEval M σ := fun p q =>
    LExpr.denoteEval_eqModuloMeta (LExpr.eqModuloMeta_iff.2 (by
      have h1 := LExpr.eraseMetadata_replaceMetadata1 (T := T.mono) m p
      have h2 := LExpr.eraseMetadata_replaceMetadata1 (T := T.mono) m q
      simp only [LExpr.eraseMetadata] at h1 h2 ⊢
      simp only [LExpr.replaceMetadata, h1, h2]))
  rw [← key f' a', ← key f a]
  simpa [LExpr.substFvarsBy, look2, hxy.symm] using h

/-- **Congruence of equalities.**  Replacing the sides of an equality by expressions with the
    same values keeps its value, for left sides with ground annotations.  `x` and `y` are any
    two distinct identifiers. -/
theorem LExpr.denoteEval_eq_congr [Inhabited T.IDMeta] {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata}
    (x y : Identifier T.IDMeta) (hxy : x ≠ y) {a a' b b' : LExprM T}
    (ha : a.AnnGround) (ha' : a'.AnnGround)
    (hae : a'.denoteEval M σ = a.denoteEval M σ) (hbe : b'.denoteEval M σ = b.denoteEval M σ) :
    (LExpr.eq m a' b').denoteEval M σ = (LExpr.eq m a b).denoteEval M σ := by
  rcases hav : a.denoteEval M σ with _ | wa
  · rw [none_of_part (fun _ h => (LExpr.denoteEval_eq_parts ha' h).1) (hae.trans hav),
      none_of_part (fun _ h => (LExpr.denoteEval_eq_parts ha h).1) hav]
  rcases hbv : b.denoteEval M σ with _ | wb
  · rw [none_of_part (fun _ h => (LExpr.denoteEval_eq_parts ha' h).2) (hbe.trans hbv),
      none_of_part (fun _ h => (LExpr.denoteEval_eq_parts ha h).2) hbv]
  have h := LExpr.denoteEval_substFvarsBy_congr (M := M) (σ := σ)
    (.eq m (.read m x none) (.read m y none)) (look2 x y a' b') (look2 x y a b)
    fun z ty hz => by
      simp only [LExpr.freeVars_eq, LExpr.freeVars_read_identifier, List.mem_append, List.mem_singleton,
        Prod.mk.injEq] at hz
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨a', a, wa, by simp [look2], by simp [look2], hae.trans hav, hav⟩
      · exact ⟨b', b, wb, by simp [look2, hxy.symm], by simp [look2, hxy.symm], hbe.trans hbv, hbv⟩
  have key : ∀ p q : LExprM T,
      (LExpr.eq m (LExpr.replaceMetadata1 m p) (LExpr.replaceMetadata1 m q)).denoteEval M σ =
        (LExpr.eq m p q).denoteEval M σ := fun p q =>
    LExpr.denoteEval_eqModuloMeta (LExpr.eqModuloMeta_iff.2 (by
      have h1 := LExpr.eraseMetadata_replaceMetadata1 (T := T.mono) m p
      have h2 := LExpr.eraseMetadata_replaceMetadata1 (T := T.mono) m q
      simp only [LExpr.eraseMetadata] at h1 h2 ⊢
      simp only [LExpr.replaceMetadata, h1, h2]))
  rw [← key a' b', ← key a b]
  simpa [LExpr.substFvarsBy, look2, hxy.symm] using h

/-- **Congruence of conditionals.**  Replacing the parts of a conditional by expressions with
    the same values keeps its value. -/
theorem LExpr.denoteEval_ite_congr {M : ModeledFactory T} {σ : ValStore T} {m : T.Metadata}
    {c c' t t' e e' : LExprM T} (hc : c'.denoteEval M σ = c.denoteEval M σ)
    (ht : t'.denoteEval M σ = t.denoteEval M σ) (he : e'.denoteEval M σ = e.denoteEval M σ) :
    (LExpr.ite m c' t' e').denoteEval M σ = (LExpr.ite m c t e).denoteEval M σ := by
  exact Option.ext fun v => by rw [LExpr.denoteEval_ite_iff, LExpr.denoteEval_ite_iff, hc, ht, he]

/-! ## Contraction of a redex -/

section Beta

variable {T : LExprParams}

/-- **Typing of a substitution for a bound variable** (the substituted variable is the one of
    index `Δ₁.length`, under `Δ₁.length` binders): substituting an expression `v` without loose
    bound variables, of type `aty`, gives the type the body has with `aty` for that variable. -/
theorem LExpr.typeCheck_substK {v : LExprM T} {aty : LMonoTy} (hlc : v.lcAt 0 = true)
    (hv : LExpr.typeCheck [] v = some aty) :
    ∀ (b : LExprM T) (Δ₁ : List LMonoTy),
      LExpr.typeCheck Δ₁ (LExpr.substK Δ₁.length (fun _ => v) b) =
        LExpr.typeCheck (Δ₁ ++ [aty]) b
  | .const .., _ => by simp
  | .op _ _ ty, _ | .read _ _ ty, _ => by cases ty <;> simp
  | .bvar m i, Δ₁ => by
    simp only [LExpr.substK]
    split
    · rename_i h
      obtain rfl : i = Δ₁.length := by simpa using h
      rw [typeCheck_of_lcAt_aux (Δ' := []) hlc (by omega), hv]
      simp
    · rename_i h
      have hi : i ≠ Δ₁.length := by simpa using h
      simp only [LExpr.typeCheck_bvar]
      rcases Nat.lt_or_gt_of_ne hi with hi | hi
      · rw [List.getElem?_append_left hi]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  | .abs _ _ none _, _ | .quant _ _ _ none _ _, _ => by simp
  | .abs m n (some t) e, Δ₁ => by
    have h := LExpr.typeCheck_substK hlc hv e (t :: Δ₁)
    simp only [List.length_cons, List.cons_append] at h
    simp only [LExpr.substK, LExpr.typeCheck_abs_some, h]
  | .quant m k n (some t) tr e, Δ₁ => by
    have h₁ := LExpr.typeCheck_substK hlc hv tr (t :: Δ₁)
    have h₂ := LExpr.typeCheck_substK hlc hv e (t :: Δ₁)
    simp only [List.length_cons, List.cons_append] at h₁ h₂
    simp only [LExpr.substK, LExpr.typeCheck_quant_some, h₁, h₂]
  | .app m f a, Δ₁ | .eq m f a, Δ₁ => by
    simp only [LExpr.substK, LExpr.typeCheck_app_eqn, LExpr.typeCheck_eq_eqn, LExpr.typeCheck_substK hlc hv f,
      LExpr.typeCheck_substK hlc hv a]
  | .ite m c t e, Δ₁ => by
    simp only [LExpr.substK, LExpr.typeCheck, LExpr.typeCheck_substK hlc hv c,
      LExpr.typeCheck_substK hlc hv t, LExpr.typeCheck_substK hlc hv e]

/-- **Annotating the free variables commutes with substituting for a bound variable.** -/
theorem LExpr.annotateFvars_substK (ann : Identifier T.IDMeta → Option LMonoTy)
    (v : LExprM T) : ∀ (k : Nat) (b : LExprM T),
      (LExpr.substK k (fun _ => v) b).annotateFvars ann =
        LExpr.substK k (fun _ => v.annotateFvars ann) (b.annotateFvars ann)
  | _, .const .. | _, .op .. | _, .read .. => by simp
  | k, .bvar m i => by
    simp only [LExpr.substK]
    split <;> simp_all
  | k, .abs m n ty e => by
    simp only [LExpr.substK, LExpr.annotateFvars, LExpr.annotateFvars_substK ann v (k + 1) e]
  | k, .quant m q n ty tr e => by
    simp only [LExpr.substK, LExpr.annotateFvars, LExpr.annotateFvars_substK ann v (k + 1) tr,
      LExpr.annotateFvars_substK ann v (k + 1) e]
  | k, .app m f a | k, .eq m f a => by
    simp only [LExpr.substK, LExpr.annotateFvars, LExpr.annotateFvars_substK ann v k f,
      LExpr.annotateFvars_substK ann v k a]
  | k, .ite m c t e => by
    simp only [LExpr.substK, LExpr.annotateFvars, LExpr.annotateFvars_substK ann v k c,
      LExpr.annotateFvars_substK ann v k t, LExpr.annotateFvars_substK ann v k e]

private theorem denote_cast_nil {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} {e₁ e₂ : LExprM T} {τ : LMonoTy} (he : e₁ = e₂)
    (h₁ : e₁.HasTypeA [] τ) (h₂ : e₂.HasTypeA [] τ) :
    LExpr.denote tc op fv vt .nil e₁ τ h₁ = LExpr.denote tc op fv vt .nil e₂ τ h₂ := by
  subst he; rfl

/-- **Denotation of a redex**: an application of an abstraction denotes the body under the
    denotation of the argument for the bound variable. -/
theorem LExpr.denote_app_abs {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    {fvarVal : FreeVarVal T tcInterp} {vt : TyVarVal} {m ma : T.Metadata} {n : String}
    {b v : LExprM T} {aty τ : LMonoTy}
    (h_app : LExpr.HasTypeA [] (.app m (.abs ma n (some aty) b) v) τ)
    (h_body : LExpr.HasTypeA [aty] b τ) (h_v : LExpr.HasTypeA [] v aty) :
    LExpr.denote tcInterp opInterp fvarVal vt .nil (.app m (.abs ma n (some aty) b) v) τ h_app =
      LExpr.denote tcInterp opInterp fvarVal vt
        (.cons (LExpr.denote tcInterp opInterp fvarVal vt .nil v aty h_v) .nil) b τ h_body := by
  rw [denote_app .nil (.abs h_body) h_v h_app, denote_abs .nil h_body]

/-- The free-variable occurrences of a substitution for a bound variable are those of the body
    and of the substituted expression. -/
theorem LExpr.mem_freeVars_substK {v : LExprM T} :
    ∀ {k : Nat} {b : LExprM T} {p},
      p ∈ (LExpr.substK k (fun _ => v) b).freeVars → p ∈ b.freeVars ∨ p ∈ v.freeVars :=
  fun h => (freeVars_substK_mem _ _ _ _ h).imp_right fun ⟨_, h⟩ => h


/-- The free-variable occurrences of the body are among those of a substitution for a bound
    variable. -/
theorem LExpr.freeVars_subset_substK {v : LExprM T} :
    ∀ {k : Nat} {b : LExprM T} {p},
      p ∈ b.freeVars → p ∈ (LExpr.substK k (fun _ => v) b).freeVars
  | _, .const .., _, h | _, .op .., _, h | _, .read .., _, h => by
    first | (simp at h; done) | simpa using h
  | _, .bvar .., _, h => by simp at h
  | k, .abs m n ty e, p, h => by
    simp only [LExpr.substK_abs, LExpr.freeVars_abs] at h ⊢
    exact LExpr.freeVars_subset_substK h
  | k, .quant m _ _ _ f a, p, h | k, .app m f a, p, h | k, .eq m f a, p, h => by
    simp only [LExpr.substK_quant, LExpr.substK_app, LExpr.substK_eq, LExpr.freeVars_quant,
      LExpr.freeVars_app, LExpr.freeVars_eq, List.mem_append] at h ⊢
    exact h.imp LExpr.freeVars_subset_substK LExpr.freeVars_subset_substK
  | k, .ite m c t e, p, h => by
    simp only [LExpr.substK_ite, LExpr.freeVars_ite, List.mem_append] at h ⊢
    exact h.imp (·.imp LExpr.freeVars_subset_substK LExpr.freeVars_subset_substK)
      LExpr.freeVars_subset_substK

/-- Substituting an expression with ground annotations for a bound variable keeps the ground
    annotations. -/
theorem LExpr.AnnGround.substK {v : LExprM T} (hv : v.AnnGround) :
    ∀ {k : Nat} {b : LExprM T}, b.AnnGround → (LExpr.substK k (fun _ => v) b).AnnGround
  | _, .const .., h | _, .op .., h | _, .read .., h => by simpa using h
  | k, .bvar m i, _ => by
    simp only [LExpr.substK_bvar]
    split <;> first | exact hv | trivial
  | _, .abs .., h => by
    rw [LExpr.substK_abs]
    exact ⟨h.1, LExpr.AnnGround.substK hv h.2⟩
  | _, .quant .., h => by
    rw [LExpr.substK_quant]
    exact ⟨h.1, LExpr.AnnGround.substK hv h.2.1, LExpr.AnnGround.substK hv h.2.2⟩
  | _, .app .., h => by
    rw [LExpr.substK_app]
    exact ⟨LExpr.AnnGround.substK hv h.1, LExpr.AnnGround.substK hv h.2⟩
  | _, .eq .., h => by
    rw [LExpr.substK_eq]
    exact ⟨LExpr.AnnGround.substK hv h.1, LExpr.AnnGround.substK hv h.2⟩
  | _, .ite .., h => by
    rw [LExpr.substK_ite]
    exact ⟨LExpr.AnnGround.substK hv h.1, LExpr.AnnGround.substK hv h.2.1,
      LExpr.AnnGround.substK hv h.2.2⟩

/-- Beta-substituting an expression with ground annotations for a bound variable keeps the
    ground annotations. -/
theorem LExpr.AnnGround.betaReduceK {v : LExprM T} (hv : v.AnnGround) :
    ∀ {k : Nat} {b : LExprM T}, b.AnnGround → (LExpr.betaReduceK k (fun _ => v) b).AnnGround := by
  intro k b
  induction b generalizing k <;> intro h <;> simp only [LExpr.betaReduceK_abs,
    LExpr.betaReduceK_quant, LExpr.betaReduceK_app, LExpr.betaReduceK_eq, LExpr.betaReduceK_ite]
  case const | op | read => simpa using h
  case bvar => simp only [LExpr.betaReduceK_bvar]; split <;> first
    | exact LExpr.AnnGround.liftBVars hv | (split <;> trivial)
  case abs ih => exact ⟨h.1, ih h.2⟩
  case quant iht ihe => exact ⟨h.1, iht h.2.1, ihe h.2.2⟩
  case app ihf iha | eq ihf iha => exact ⟨ihf h.1, iha h.2⟩
  case ite ihc iht ihe => exact ⟨ihc h.1, iht h.2.1, ihe h.2.2⟩

/-- The operators of a substitution for a bound variable are those of the body and of the
    substituted expression. -/
theorem LExpr.mem_getOps_substK {v : LExprM T} :
    ∀ {k : Nat} {b : LExprM T} {o},
      o ∈ LExpr.getOps (LExpr.substK k (fun _ => v) b) → o ∈ LExpr.getOps b ∨ o ∈ LExpr.getOps v
  | _, .const .., _, h | _, .op .., _, h | _, .read .., _, h => .inl (by
    first | (simp at h; done) | simpa using h)
  | k, .bvar m i, o, h => by
    simp only [LExpr.substK_bvar] at h
    split at h <;> first | exact .inr h | exact .inl h
  | k, .abs m n ty e, o, h => by
    simp only [LExpr.substK_abs, LExpr.getOps_abs] at h ⊢
    exact LExpr.mem_getOps_substK h
  | k, .quant m _ _ _ f a, o, h | k, .app m f a, o, h | k, .eq m f a, o, h => by
    simp only [LExpr.substK_quant, LExpr.substK_app, LExpr.substK_eq, LExpr.getOps_quant,
      LExpr.getOps_app, LExpr.getOps_eq, List.mem_append] at h ⊢
    exact h.elim (fun h => (LExpr.mem_getOps_substK h).imp_left .inl)
      fun h => (LExpr.mem_getOps_substK h).imp_left .inr
  | k, .ite m c t e, o, h => by
    simp only [LExpr.substK_ite, LExpr.getOps_ite, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact (LExpr.mem_getOps_substK h).imp_left (.inl ∘ .inl)
    · exact (LExpr.mem_getOps_substK h).imp_left (.inl ∘ .inr)
    · exact (LExpr.mem_getOps_substK h).imp_left .inr

variable [DecidableEq T.IDMeta]

/-- **Contracting a redex keeps the value** when the argument `v` evaluates to a value of the
    sort of the bound variable's annotation `aty` (so it has no loose bound variable): the
    contraction `b[v]` and the redex `(λ aty. b) v` both evaluate exactly when the body does
    with `v` for the bound variable, to its denotation. -/
theorem LExpr.denoteEval_subst_beta {M : ModeledFactory T} {σ : ValStore T} {m ma : T.Metadata}
    {n : String} {aty : LMonoTy} {b v : LExprM T} {w : SemValue}
    (hw : v.denoteEval M σ = some w) (hs : w.sort.toMonoTy = aty) :
    (LExpr.subst (fun _ => v) b).denoteEval M σ =
      (LExpr.app m (.abs ma n (some aty) b) v).denoteEval M σ := by
  obtain ⟨hdv, τv, hTv, hgv, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hw
  have hτv : (τv.substTyVars M.tyVarVal).toMonoTy = τv := hgv.substTyVars_eq _ refTyVarVal ▸ hgv
  obtain rfl : τv = aty := hτv.symm.trans hs
  let v' := v.annotateFvars σ.ann
  let b' := b.annotateFvars σ.ann
  have hlc' : v'.lcAt 0 = true := HasTypeA_nil_lcAt hTv
  have hann : (LExpr.subst (fun _ => v) b).annotateFvars σ.ann = LExpr.subst (fun _ => v') b' :=
    LExpr.annotateFvars_substK σ.ann v 0 b
  have htc : LExpr.typeCheck [] (LExpr.subst (fun _ => v') b') = LExpr.typeCheck [τv] b' :=
    LExpr.typeCheck_substK hlc' (LExpr.HasTypeA_to_typeCheck hTv) b' []
  have hdef : σ.Defines M.model.tcInterp (LExpr.subst (fun _ => v) b) ↔
      σ.Defines M.model.tcInterp (LExpr.app m (.abs ma n (some τv) b) v) := by
    simp only [ValStore.Defines, getVars_eq_freeVars_idents, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, forall_exists_index]
    refine ⟨fun hd x ty hx => ?_, fun hd x ty hx => hd x ty (by
      simpa only [LExpr.freeVars_app, LExpr.freeVars_abs, List.mem_append] using
        LExpr.mem_freeVars_substK hx)⟩
    simp only [LExpr.freeVars_app, LExpr.freeVars_abs, List.mem_append] at hx
    exact hx.elim (hd x ty <| LExpr.freeVars_subset_substK ·)
      (hdv x <| LExpr.mem_getVars_of_mem_freeVars ·)
  refine Option.ext fun u => ?_
  rw [LExpr.denoteEval_eq_some_iff, LExpr.denoteEval_eq_some_iff, hdef]
  refine and_congr_right fun _ => ?_
  letI := M.model.allInhabited
  constructor
  · rintro ⟨τ, hτ, hg, rfl⟩
    have hb : b'.HasTypeA [τv] τ :=
      LExpr.typeCheck_to_HasTypeA (htc ▸ hann ▸ LExpr.HasTypeA_to_typeCheck hτ)
    have hτ2 : (LExpr.app m (.abs ma n (some τv) b') v').HasTypeA [] τ := .app (.abs hb) hTv
    have hap : LExpr.app m (.abs ma n (some τv) b') v' =
        (LExpr.app m (.abs ma n (some τv) b) v).annotateFvars σ.ann := by
      rw [LExpr.annotateFvars_app, LExpr.annotateFvars_abs]
    refine ⟨τ, hap ▸ hτ2, hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    rw [denote_eqE _ _ _ _ .nil hann hτ (hann ▸ hτ), subst_denote _ _ _ _ hb hTv _ hlc']
    exact (LExpr.denote_app_abs hτ2 hb hTv).symm.trans (denote_cast_nil hap hτ2 _)

  · rintro ⟨τ, hτ, hg, rfl⟩
    have hap : LExpr.app m (.abs ma n (some τv) b') v' =
        (LExpr.app m (.abs ma n (some τv) b) v).annotateFvars σ.ann := by
      rw [LExpr.annotateFvars_app, LExpr.annotateFvars_abs]
    have hτ2 : (LExpr.app m (.abs ma n (some τv) b') v').HasTypeA [] τ := hap ▸ hτ
    have hb : b'.HasTypeA [τv] τ := by
      cases hτ2 with | app hf ha => cases hf with | abs hb' => exact HasTypeA_unique ha hTv ▸ hb'
    have hτ' : ((LExpr.subst (fun _ => v) b).annotateFvars σ.ann).HasTypeA [] τ :=
      hann ▸ LExpr.typeCheck_to_HasTypeA (htc.trans (LExpr.HasTypeA_to_typeCheck hb))
    refine ⟨τ, hτ', hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    rw [denote_eqE _ _ _ _ .nil hann hτ' (hann ▸ hτ'), subst_denote _ _ _ _ hb hTv _ hlc']
    exact (denote_cast_nil hap.symm hτ hτ2).trans (LExpr.denote_app_abs hτ2 hb hTv)

end Beta

end -- public section

end Lambda
