/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.LExpr
public import Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.LExprEval
import Strata.DL.Lambda.LExprEvalFuelProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.LExprWF
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LExprTProps
import Strata.DL.Lambda.LTyProps
import all Strata.DL.Lambda.LTy
import Strata.DL.Lambda.OperationalSemanticsProps
import Strata.Util.HListProps
import Strata.DL.Lambda.LSortProps
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst

/-!
## Laws of denotational evaluation

Properties of `LExpr.denoteEval` (`Strata.DL.Lambda.DenoteEval.LExprDenoteEval`) and of the
definitions it uses.

- `LSort.toMonoTy_injective` — a sort is determined by its monomorphic type
- `LExpr.annotateFvars_congr`, `LExpr.annotateFvars_eq_self_of_none`,
  `LExpr.annotateFvars_eq_self`, `LExpr.annotateFvars_eq_self_freeVars`,
  `LExpr.mem_freeVars_annotateFvars` — annotating free
  variables
- `LExpr.denoteEval_eq_some_iff` — characterization
- `LExpr.denoteEval_congr`, `LExpr.denoteEval_mono` — dependence on the store
- `LExpr.denoteEval_fvar`, `LExpr.denoteEval_fvar_none`, `LExpr.denoteEval_boolConst` —
  variables and Boolean literals
- `LExpr.denoteEval_mapFvarNames` — renaming free variables
- `LExpr.denoteEval_substFvarsBy` — substituting variables or Boolean literals holding the
  values of free variables
- `LExpr.denoteEval_substFvarsBy_eval` — substituting expressions that evaluate to the
  values of the variables they replace
- `LExpr.denoteEval_of_hasTypeA` — a well-typed expression evaluates
- `LSort.subst_toMonoTy`, `LMonoTy.IsGround.subst_eq` — a type substitution fixes sorts and
  ground types; `LExpr.denoteEval_applyTypeSubst` — a type substitution keeps the value of an
  expression when the model reads each replaced type variable as the sort of its replacement
- `LExpr.denoteEval_of_isValue` — a well-typed value (`isValue`) denotes one semantic
  value in every store
- `LExpr.denoteEval_ite_iff`, `LExpr.denoteEval_app_op_bool_iff`, `LExpr.denoteEval_app2_op`,
  `LExpr.denoteEval_app2_op_int_inv`, `LExpr.denoteEval_op_val`, `LExpr.denoteEval_app1_op_val`,
  `LExpr.denoteEval_app3_op_val`, `LExpr.denoteEval_app4_op_val` — conditionals, operators and
  operator applications
- `LExpr.denoteEval_const`, `LExpr.denoteEval_eq_true`, `LExpr.denoteEval_eq_false` —
  literals and equality
- `LExpr.denoteEval_replaceMetadata1`, `LExpr.denoteEvalResult_replaceMetadata1`,
  `LExpr.typeCheckWith_replaceMetadata1` — evaluation is invariant under replacing an
  expression's root metadata
- `LExpr.denoteEval_replaceMetadata`, `LExpr.denoteEvalResult_replaceMetadata` — evaluation
  is invariant under a full same-type metadata replacement (the basis of `Core.eraseLocs`
  value invariance)
- `FactoryG.Extends`, `Interp.restrict`, `ModeledFactory.restrict`,
  `ModeledFactory.restrictTo`, `LExpr.denoteEval_restrict`, `LExpr.denoteEval_restrictTo` — a
  model of a factory extending `F` is a model of `F`, and restricting a runtime factory to `F`
  keeps its evaluation
-/

namespace Lambda

public section

local macro "eqa " h:term:max : term => `(by simpa only [
  LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_read_identifier, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq] using $h)

local macro "eqs" : tactic => `(tactic| try simp only [
  LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar,
  LExpr.annotateFvars_read_identifier, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant,
  LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq,
  LExpr.mapFvarNames_const, LExpr.mapFvarNames_op, LExpr.mapFvarNames_bvar,
  LExpr.mapFvarNames_read_identifier, LExpr.mapFvarNames_abs, LExpr.mapFvarNames_quant,
  LExpr.mapFvarNames_app, LExpr.mapFvarNames_ite, LExpr.mapFvarNames_eq,
  LExpr.substFvarsBy_const, LExpr.substFvarsBy_op, LExpr.substFvarsBy_bvar,
  LExpr.substFvarsBy_read_identifier, LExpr.substFvarsBy_abs, LExpr.substFvarsBy_quant,
  LExpr.substFvarsBy_app, LExpr.substFvarsBy_ite, LExpr.substFvarsBy_eq,
  LocShape.toVar?_identifier, LocShape.ofVar_identifier, LocShape.mapChildren_identifier,
  LocShape.children_identifier])

/-! ### Semantic values -/

/-- Reading a value at its own interpretation and sort returns it. -/
theorem SemValue.read_self (v : SemValue) : v.read v.tc v.sort = some v.val := by
  simp [SemValue.read]

/-- Reading the Boolean value `b` at the Boolean sort returns `b`. -/
theorem SemValue.read_ofBool (tc : TyConstrInterp) (b : Bool) :
    (SemValue.ofBool tc b).read tc .bool = some b :=
  SemValue.read_self _

/-- Equal Boolean values under one interpretation come from equal Booleans. -/
theorem SemValue.ofBool_injective {tc : TyConstrInterp} {b₁ b₂ : Bool}
    (h : SemValue.ofBool tc b₁ = SemValue.ofBool tc b₂) : b₁ = b₂ := by
  cases h; rfl

/-- Equal integer values under one interpretation come from equal integers. -/
theorem SemValue.ofInt_injective {tc : TyConstrInterp} {i₁ i₂ : Int}
    (h : SemValue.ofInt tc i₁ = SemValue.ofInt tc i₂) : i₁ = i₂ := by
  cases h; rfl

/-- Equal bitvector values of one width under one interpretation come from equal bitvectors. -/
theorem SemValue.ofBitVec_injective {tc : TyConstrInterp} {n : Nat} {w₁ w₂ : BitVec n}
    (h : SemValue.ofBitVec tc n w₁ = SemValue.ofBitVec tc n w₂) : w₁ = w₂ := by
  cases h; rfl

/-- A value whose sort is `bitvec n` is a width-`n` bitvector. -/
theorem SemValue.exists_ofBitVec {v : SemValue} {n : Nat} (hs : v.sort.toMonoTy = .bitvec n) :
    ∃ w, v = SemValue.ofBitVec v.tc n w := by
  obtain ⟨tc, s, val⟩ := v
  obtain rfl : s = .bitvec n := LSort.toMonoTy_injective (t := .bitvec n) hs
  exact ⟨val, rfl⟩

/-- A value whose sort is `int` is an integer. -/
theorem SemValue.exists_ofInt {v : SemValue} (hs : v.sort.toMonoTy = .int) :
    ∃ i, v = SemValue.ofInt v.tc i := by
  obtain ⟨tc, s, val⟩ := v
  obtain rfl : s = .int := LSort.toMonoTy_injective (t := .int) hs
  exact ⟨val, rfl⟩

/-! ### Annotating free variables -/

variable {T : LExprParams}

/-- A free variable of `e` is among its variable names. -/
theorem LExpr.mem_getVars_of_mem_freeVars {e : LExprM T} {x : Identifier T.IDMeta}
    {ty : Option LMonoTy} (h : (x, ty) ∈ e.freeVars) : x ∈ LExpr.LExpr.getVars e := by
  rw [getVars_eq_freeVars_idents]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

/-- Annotating with no annotations is the identity. -/
private theorem LExpr.annotateFvars_none (e : LExprM T) :
    e.annotateFvars (fun _ => none) = e := by
  induction e <;> simp_all [LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq]

/-- Annotations that agree on the free variables of `e` annotate `e` alike. -/
theorem LExpr.annotateFvars_congr [DecidableEq T.IDMeta]
    {ann₁ ann₂ : Identifier T.IDMeta → Option LMonoTy} (e : LExprM T)
    (h : ∀ x ty, (x, ty) ∈ e.freeVars → ann₁ x = ann₂ x) :
    e.annotateFvars ann₁ = e.annotateFvars ann₂ := by
  induction e with
  | read m x ty => simp [h x ty (by simp)]
  | const | op | bvar => simp
  | abs m n ty e ih => simp only [LExpr.annotateFvars_abs]; rw [ih (by simpa [LExpr.freeVars] using h)]
  | quant m k n ty tr e ihtr ihe =>
    simp only [LExpr.freeVars_quant, List.mem_append] at h
    simp only [LExpr.annotateFvars_quant]
    rw [ihtr (fun x ty hx => h x ty (.inl hx)), ihe (fun x ty hx => h x ty (.inr hx))]
  | app m f a ihf iha =>
    simp only [LExpr.freeVars_app, List.mem_append] at h
    simp only [LExpr.annotateFvars_app]
    rw [ihf (fun x ty hx => h x ty (.inl hx)), iha (fun x ty hx => h x ty (.inr hx))]
  | ite m c t e ihc iht ihe =>
    simp only [LExpr.freeVars_ite, List.mem_append] at h
    simp only [LExpr.annotateFvars_ite]
    rw [ihc (fun x ty hx => h x ty (.inl (.inl hx))), iht (fun x ty hx => h x ty (.inl (.inr hx))),
      ihe (fun x ty hx => h x ty (.inr hx))]
  | eq m a b iha ihb =>
    simp only [LExpr.freeVars_eq, List.mem_append] at h
    simp only [LExpr.annotateFvars_eq]
    rw [iha (fun x ty hx => h x ty (.inl hx)), ihb (fun x ty hx => h x ty (.inr hx))]

/-- Annotating with annotations that agree with every annotation `e` carries, or give none,
    leaves `e` unchanged. -/
theorem LExpr.annotateFvars_eq_self_of_none [DecidableEq T.IDMeta]
    {ann : Identifier T.IDMeta → Option LMonoTy} (e : LExprM T)
    (h : ∀ x ty, (x, ty) ∈ e.freeVars → ann x = none ∨ ann x = ty) :
    e.annotateFvars ann = e := by
  induction e with
  | read m x ty =>
    simp only [LExpr.annotateFvars_read_identifier]
    rcases h x ty (by simp) with h | h <;> rw [h]
    cases ty <;> rfl
  | const | op | bvar => simp
  | abs m n ty e ih => simp only [LExpr.annotateFvars_abs]; rw [ih (by simpa [LExpr.freeVars] using h)]
  | quant m k n ty tr e ihtr ihe =>
    simp only [LExpr.freeVars_quant, List.mem_append] at h
    simp only [LExpr.annotateFvars_quant]
    rw [ihtr (fun x ty hx => h x ty (.inl hx)), ihe (fun x ty hx => h x ty (.inr hx))]
  | app m f a ihf iha =>
    simp only [LExpr.freeVars_app, List.mem_append] at h
    simp only [LExpr.annotateFvars_app]
    rw [ihf (fun x ty hx => h x ty (.inl hx)), iha (fun x ty hx => h x ty (.inr hx))]
  | ite m c t e ihc iht ihe =>
    simp only [LExpr.freeVars_ite, List.mem_append] at h
    simp only [LExpr.annotateFvars_ite]
    rw [ihc (fun x ty hx => h x ty (.inl (.inl hx))), iht (fun x ty hx => h x ty (.inl (.inr hx))),
      ihe (fun x ty hx => h x ty (.inr hx))]
  | eq m a b iha ihb =>
    simp only [LExpr.freeVars_eq, List.mem_append] at h
    simp only [LExpr.annotateFvars_eq]
    rw [iha (fun x ty hx => h x ty (.inl hx)), ihb (fun x ty hx => h x ty (.inr hx))]

/-- Annotating with annotations that every free-variable occurrence of `e` already carries
    leaves `e` unchanged. -/
theorem LExpr.annotateFvars_eq_self [DecidableEq T.IDMeta]
    {ann : Identifier T.IDMeta → Option LMonoTy} (e : LExprM T)
    (h : ∀ x ty, (x, ty) ∈ e.freeVars → ∃ τ, ty = some τ ∧ ann x = some τ) :
    e.annotateFvars ann = e :=
  LExpr.annotateFvars_eq_self_of_none e fun x ty hx => by
    obtain ⟨τ, rfl, hann⟩ := h x ty hx
    exact .inr hann

/-- If annotating with `ann` leaves `e` unchanged, every free-variable occurrence of `e` carries
    the annotation `ann` gives it, when `ann` gives one. -/
theorem LExpr.annotateFvars_eq_self_freeVars [DecidableEq T.IDMeta]
    {ann : Identifier T.IDMeta → Option LMonoTy} :
    ∀ {e : LExprM T}, e.annotateFvars ann = e →
      ∀ y a, (y, a) ∈ LExpr.freeVars e → ann y = none ∨ ann y = a := by
  intro e
  induction e with
  | const | op | bvar => intro _ y a hy; simp [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar] at hy
  | read m x ty =>
    intro h y a hy
    simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    simp only [LExpr.annotateFvars_read_identifier, LExpr.read.injEq, true_and] at h
    cases hx : ann y with
    | none => exact .inl rfl
    | some t => rw [hx] at h; exact .inr h
  | abs _ _ _ _ ih =>
    intro h y a hy
    simp only [LExpr.annotateFvars_abs, LExpr.abs.injEq] at h
    simp only [LExpr.freeVars_abs] at hy; exact ih h.2.2.2 y a hy
  | quant _ _ _ _ _ _ ih₁ ih₂ =>
    intro h y a hy
    simp only [LExpr.annotateFvars_quant, LExpr.quant.injEq] at h
    simp only [LExpr.freeVars_quant, List.mem_append] at hy
    exact hy.elim (ih₁ h.2.2.2.2.1 y a) (ih₂ h.2.2.2.2.2 y a)
  | app _ _ _ ih₁ ih₂ =>
    intro h y a hy
    simp only [LExpr.annotateFvars_app, LExpr.app.injEq] at h
    simp only [LExpr.freeVars_app, List.mem_append] at hy
    exact hy.elim (ih₁ h.2.1 y a) (ih₂ h.2.2 y a)
  | eq _ _ _ ih₁ ih₂ =>
    intro h y a hy
    simp only [LExpr.annotateFvars_eq, LExpr.eq.injEq] at h
    simp only [LExpr.freeVars_eq, List.mem_append] at hy
    exact hy.elim (ih₁ h.2.1 y a) (ih₂ h.2.2 y a)
  | ite _ _ _ _ ih₁ ih₂ ih₃ =>
    intro h y a hy
    simp only [LExpr.annotateFvars_ite, LExpr.ite.injEq] at h
    simp only [LExpr.freeVars_ite, List.mem_append] at hy
    exact hy.elim (fun hy => hy.elim (ih₁ h.2.1 y a) (ih₂ h.2.2.1 y a)) (ih₃ h.2.2.2 y a)

/-- Annotation keeps the free-variable names, and annotates every free variable `x`
whose `ann x` is defined with it. -/
theorem LExpr.mem_freeVars_annotateFvars [DecidableEq T.IDMeta]
    {ann : Identifier T.IDMeta → Option LMonoTy} {e : LExprM T}
    {x : Identifier T.IDMeta} {ty : Option LMonoTy}
    (h : (x, ty) ∈ (e.annotateFvars ann).freeVars) :
    (∃ ty', (x, ty') ∈ e.freeVars) ∧ (∀ t, ann x = some t → ty = some t) := by
  induction e with
  | read m y ty' =>
    simp only [LExpr.annotateFvars_read_identifier, LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨ty', by simp⟩, fun t ht => by simp [ht]⟩
  | const | op | bvar => simp [LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar] at h
  | abs m n ty' e ih =>
    simp only [LExpr.annotateFvars_abs, LExpr.freeVars_abs] at h
    simpa [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar, LExpr.freeVars_read_identifier, LExpr.freeVars_abs, LExpr.freeVars_quant, LExpr.freeVars_app, LExpr.freeVars_ite, LExpr.freeVars_eq] using ih h
  | quant m k n ty' tr e ihtr ihe =>
    simp only [LExpr.annotateFvars_quant, LExpr.freeVars_quant, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨⟨t, h1⟩, h2⟩ := ihtr h; exact ⟨⟨t, .inl h1⟩, h2⟩
    · obtain ⟨⟨t, h1⟩, h2⟩ := ihe h; exact ⟨⟨t, .inr h1⟩, h2⟩
  | app m f a ihf iha =>
    simp only [LExpr.annotateFvars_app, LExpr.freeVars_app, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨⟨t, h1⟩, h2⟩ := ihf h; exact ⟨⟨t, .inl h1⟩, h2⟩
    · obtain ⟨⟨t, h1⟩, h2⟩ := iha h; exact ⟨⟨t, .inr h1⟩, h2⟩
  | ite m c t e ihc iht ihe =>
    simp only [LExpr.annotateFvars_ite, LExpr.freeVars_ite, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · obtain ⟨⟨t, h1⟩, h2⟩ := ihc h; exact ⟨⟨t, .inl (.inl h1)⟩, h2⟩
    · obtain ⟨⟨t', h1⟩, h2⟩ := iht h; exact ⟨⟨t', .inl (.inr h1)⟩, h2⟩
    · obtain ⟨⟨t', h1⟩, h2⟩ := ihe h; exact ⟨⟨t', .inr h1⟩, h2⟩
  | eq m a b iha ihb =>
    simp only [LExpr.annotateFvars_eq, LExpr.freeVars_eq, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨⟨t, h1⟩, h2⟩ := iha h; exact ⟨⟨t, .inl h1⟩, h2⟩
    · obtain ⟨⟨t, h1⟩, h2⟩ := ihb h; exact ⟨⟨t, .inr h1⟩, h2⟩

/-! ### Evaluation -/

/-- The monomorphic type naming a sort is ground. -/
theorem LSort.toMonoTy_isGround (s : LSort) : s.toMonoTy.IsGround := by
  simp [LMonoTy.IsGround, LSort.toMonoTy_substTyVars]

/-- A ground type has no free type variable. -/
theorem LMonoTy.IsGround.freeVars_eq_nil {τ : LMonoTy} (h : τ.IsGround) : τ.freeVars = [] := by
  rw [← h]
  exact LSort.toMonoTy_freeVars _

/-- A ground type denotes the same sort under every type-variable valuation. -/
theorem LMonoTy.IsGround.substTyVars_eq {τ : LMonoTy} (h : τ.IsGround) (ρ ρ' : TyVarVal) :
    τ.substTyVars ρ = τ.substTyVars ρ' := by
  rw [← h, LSort.toMonoTy_substTyVars, LSort.toMonoTy_substTyVars]

/-- A type constructor applied to ground types is ground. -/
private theorem LMonoTy.IsGround.tcons {name : String} {args : List LMonoTy}
    (h : ∀ a ∈ args, a.IsGround) : (LMonoTy.tcons name args).IsGround := by
  have hmap : ∀ as : List LMonoTy, (∀ a ∈ as, a.IsGround) →
      LSort.toMonoTy.map (LMonoTy.substTyVars.map refTyVarVal as) = as := by
    intro as
    induction as with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hg
      simp only [LMonoTy.substTyVars.map, LSort.toMonoTy.map, List.cons.injEq]
      exact ⟨hg a List.mem_cons_self,
        ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))⟩
  simp only [LMonoTy.IsGround, LMonoTy.substTyVars, LSort.toMonoTy, LMonoTy.tcons.injEq,
    true_and]
  exact hmap args h

/-- Substituting for the free type variables of a type, ground types for all of them, gives a
    ground type. -/
theorem LMonoTy.subst_isGround {S : Subst} {ty : LMonoTy}
    (h : ∀ a ∈ LMonoTy.freeVars ty, (LMonoTy.subst S (.ftvar a)).IsGround) :
    (LMonoTy.subst S ty).IsGround := by
  induction ty with
  | ftvar x => exact h x (by simp only [LMonoTy.freeVars, List.mem_singleton])
  | bitvec n =>
    rw [LMonoTy.subst_bitvec]
    rfl
  | tcons name args ih =>
    rw [LMonoTy.subst_tcons, LMonoTys.subst_eq_map]
    apply LMonoTy.IsGround.tcons
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    refine ih b hb (fun v hv => h v ?_)
    exact LMonoTys.freeVars_mem_subset hb hv

/-- A type with no free type variable is ground. -/
theorem LMonoTy.IsGround.of_freeVars_eq_nil {τ : LMonoTy} (h : τ.freeVars = []) :
    τ.IsGround := by
  have := LMonoTy.subst_isGround (S := []) (ty := τ) (by simp [h])
  rwa [LMonoTy.subst_nil] at this

/-- A type whose free type variables are sent by `σ` and then by `S` to ground types is ground
    after `σ` and then `S` are applied. -/
theorem LMonoTy.subst_subst_isGround {S σ : Subst} {ty : LMonoTy}
    (h : ∀ a ∈ LMonoTy.freeVars ty,
      (LMonoTy.subst S (LMonoTy.subst σ (.ftvar a))).IsGround) :
    (LMonoTy.subst S (LMonoTy.subst σ ty)).IsGround := by
  induction ty with
  | ftvar x => exact h x (by simp only [LMonoTy.freeVars, List.mem_singleton])
  | bitvec n =>
    rw [LMonoTy.subst_bitvec, LMonoTy.subst_bitvec]
    rfl
  | tcons name args ih =>
    rw [LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.subst_tcons,
      LMonoTys.subst_eq_map]
    apply LMonoTy.IsGround.tcons
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    refine ih c hc (fun v hv => h v ?_)
    exact LMonoTys.freeVars_mem_subset hc hv

/-- A type substitution fixes a ground type. -/
theorem LMonoTy.IsGround.subst_eq {τ : LMonoTy} (h : τ.IsGround) (S : Subst) :
    LMonoTy.subst S τ = τ := by
  rw [← h]; exact LSort.subst_toMonoTy S _

/-- The arguments of a ground type constructor application are ground. -/
theorem LMonoTy.IsGround.of_tcons {n : String} :
    ∀ {args : List LMonoTy}, (LMonoTy.tcons n args).IsGround → ∀ a ∈ args, a.IsGround
  | [], _, _, h => by cases h
  | b :: bs, h, a, ha => by
    simp only [LMonoTy.IsGround, LMonoTy.substTyVars, LMonoTy.substTyVars.map, LSort.toMonoTy,
      LSort.toMonoTy.map, LMonoTy.tcons.injEq, true_and, List.cons.injEq] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · refine LMonoTy.IsGround.of_tcons (n := n) ?_ a ha
      simp only [LMonoTy.IsGround, LMonoTy.substTyVars, LSort.toMonoTy, h.2]

/-- A free type variable of a type with a ground instance has a ground instance. -/
theorem LMonoTy.IsGround.of_subst_ftvar {S : Subst} :
    ∀ {τ : LMonoTy}, (τ.subst S).IsGround → ∀ a ∈ τ.freeVars,
      ((LMonoTy.ftvar a).subst S).IsGround
  | .ftvar x, h, a, ha => by
    simp only [LMonoTy.freeVars, List.mem_singleton] at ha
    subst ha; exact h
  | .bitvec _, _, a, ha => by simp [LMonoTy.freeVars] at ha
  | .tcons n args, h, a, ha => by
    rw [LMonoTy.subst_tcons, LMonoTys.subst_eq_map] at h
    have hargs := LMonoTy.IsGround.of_tcons h
    simp only [LMonoTy.freeVars] at ha
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ args, a ∈ b.freeVars := by
      clear h hargs
      induction args with
      | nil => simp [LMonoTys.freeVars] at ha
      | cons c cs ih =>
        rw [LMonoTys.freeVars_of_cons, List.mem_append] at ha
        rcases ha with ha | ha
        · exact ⟨c, List.mem_cons_self, ha⟩
        · obtain ⟨b, hb, hab⟩ := ih ha
          exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩
    exact LMonoTy.IsGround.of_subst_ftvar (hargs _ (List.mem_map_of_mem hb)) a hab

/-- A type with a ground instance by `S_s` has a ground instance by every `S_t` instantiating,
    at ground types, the type variables `S_s` instantiates. -/
theorem LMonoTy.subst_isGround_of_dom {S_t S_s : Subst} {τ : LMonoTy}
    (h : (τ.subst S_s).IsGround) (hdom : ∀ x, S_t.find? x = none → S_s.find? x = none)
    (hg : ∀ x t, S_t.find? x = some t → t.IsGround) : (τ.subst S_t).IsGround := by
  refine LMonoTy.subst_isGround fun a ha => ?_
  have ha' := LMonoTy.IsGround.of_subst_ftvar h a ha
  rw [LMonoTy.subst_unfold] at ha' ⊢
  cases ht : S_t.find? a with
  | some t => simp only [ht]; exact hg a t ht
  | none =>
    simp only [hdom a ht] at ha'
    simp [LMonoTy.IsGround, LMonoTy.substTyVars, refTyVarVal, LSort.toMonoTy] at ha'

/-! ### Characterization -/

section Laws

variable [DecidableEq T.IDMeta]

/-- **Characterization of evaluation.**  `e` evaluates to `v` exactly when the store binds
every free variable of `e` to a value of the model, the annotated `e` has a ground type `τ`,
and `v` is its denotation at `τ`. -/
theorem LExpr.denoteEval_eq_some_iff {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {v : SemValue} :
    e.denoteEval M σ = some v ↔
      σ.Defines M.model.tcInterp e ∧
        ∃ τ, ∃ h : (e.annotateFvars σ.ann).HasTypeA [] τ, τ.IsGround ∧
          v = e.denoteEvalResult M σ τ h := by
  simp only [LExpr.denoteEval_core]
  by_cases hd : σ.Defines M.model.tcInterp e
  · simp only [hd, ↓reduceIte]
    split
    · rename_i τ hτ
      split
      · rename_i hg
        simp only [Option.some.injEq, true_and]
        constructor
        · rintro rfl; exact ⟨τ, _, hg, rfl⟩
        · rintro ⟨τ', h', -, rfl⟩
          have := HasTypeA_unique (LExpr.typeCheck_to_HasTypeA hτ) h'
          subst this
          rfl
      · rename_i hg
        simp only [reduceCtorEq, false_iff, true_and, not_exists, not_and]
        intro τ' h' hg'
        have := HasTypeA_unique (LExpr.typeCheck_to_HasTypeA hτ) h'
        subst this
        exact absurd hg' hg
    · rename_i hτ
      simp only [reduceCtorEq, false_iff, not_and, not_exists]
      intro _ τ h'
      have := LExpr.HasTypeA_to_typeCheck h'
      simp_all
  · simp only [hd, ↓reduceIte]
    simp

/-- An evaluated value belongs to the model's interpretation. -/
theorem LExpr.denoteEval_tc {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {v : SemValue} (h : e.denoteEval M σ = some v) :
    v.tc = M.model.tcInterp := by
  obtain ⟨_, _, _, _, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp h
  rfl

/-- If `e` evaluates, the store binds every free variable of `e` to a value of the model. -/
theorem LExpr.denoteEval_defines {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {v : SemValue} (h : e.denoteEval M σ = some v) :
    σ.Defines M.model.tcInterp e :=
  (LExpr.denoteEval_eq_some_iff.mp h).1

omit [DecidableEq T.IDMeta] in
/-- Two syntactically equal expressions have equal denotations under two free-variable
    valuations that agree on their free variables. -/
private theorem denote_ext_of_eq {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
    {fv₁ fv₂ : FreeVarVal T tc} {e₁ e₂ : LExprM T} {τ : LMonoTy} (he : e₁ = e₂)
    (hfv : ∀ name ty, (name, some ty) ∈ e₁.freeVars →
      fv₁ name (LMonoTy.substTyVars vt ty) = fv₂ name (LMonoTy.substTyVars vt ty))
    (h₁ : e₁.HasTypeA [] τ) (h₂ : e₂.HasTypeA [] τ) :
    LExpr.denote tc op fv₁ vt .nil e₁ τ h₁ = LExpr.denote tc op fv₂ vt .nil e₂ τ h₂ := by
  subst he
  exact denote_ext tc vt (fun _ _ _ => rfl) hfv (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) h₁ h₂

/-- Evaluation depends only on the store's bindings of the free variables. -/
theorem LExpr.denoteEval_congr {M : ModeledFactory T} {σ σ' : ValStore T}
    (e : LExprM T) (h : ∀ x ty, (x, ty) ∈ e.freeVars → σ x = σ' x) :
    e.denoteEval M σ = e.denoteEval M σ' := by
  have hann : e.annotateFvars σ.ann = e.annotateFvars σ'.ann :=
    LExpr.annotateFvars_congr e fun x ty hx => by simp [ValStore.ann, h x ty hx]
  have hdef : σ.Defines M.model.tcInterp e ↔ σ'.Defines M.model.tcInterp e := by
    simp only [ValStore.Defines, getVars_eq_freeVars_idents, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, forall_exists_index]
    constructor
    · intro hd x ty hx; rw [← h x ty hx]; exact hd x ty hx
    · intro hd x ty hx; rw [h x ty hx]; exact hd x ty hx
  have hfv : ∀ (σ₁ σ₂ : ValStore T), (∀ x ty, (x, ty) ∈ e.freeVars → σ₁ x = σ₂ x) →
      ∀ ann name ty, (name, some ty) ∈ (e.annotateFvars ann).freeVars →
      haveI := M.model.allInhabited
      σ₁.fvarVal M.model.tcInterp name (LMonoTy.substTyVars M.tyVarVal ty) =
        σ₂.fvarVal M.model.tcInterp name (LMonoTy.substTyVars M.tyVarVal ty) := by
    intro σ₁ σ₂ h12 ann name ty hmem
    obtain ⟨⟨ty', hmem'⟩, -⟩ := LExpr.mem_freeVars_annotateFvars hmem
    simp [ValStore.fvarVal, h12 name ty' hmem']
  apply Option.ext
  intro v
  rw [LExpr.denoteEval_eq_some_iff, LExpr.denoteEval_eq_some_iff, hdef]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨τ, hτ, hg, rfl⟩
    refine ⟨τ, hann ▸ hτ, hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    exact denote_ext_of_eq hann (hfv σ σ' h _) _ _
  · rintro ⟨τ, hτ, hg, rfl⟩
    refine ⟨τ, hann.symm ▸ hτ, hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    exact denote_ext_of_eq hann.symm (hfv σ' σ (fun x ty hx => (h x ty hx).symm) _) _ _

omit [DecidableEq T.IDMeta] in
/-- Denotations of equal expressions are heterogeneously equal. -/
private theorem denote_heq_of_eq {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} {e₁ e₂ : LExprM T} {τ : LMonoTy} (he : e₁ = e₂)
    (h₁ : e₁.HasTypeA [] τ) (h₂ : e₂.HasTypeA [] τ) :
    HEq (LExpr.denote tc op fv vt .nil e₁ τ h₁) (LExpr.denote tc op fv vt .nil e₂ τ h₂) := by
  subst he; rfl

omit [DecidableEq T.IDMeta] in
/-- Denotations of equal expressions at one type are equal. -/
private theorem denote_eq_of_eq {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} {e₁ e₂ : LExprM T} {τ : LMonoTy} (he : e₁ = e₂)
    (h₁ : e₁.HasTypeA [] τ) (h₂ : e₂.HasTypeA [] τ) :
    LExpr.denote tc op fv vt .nil e₁ τ h₁ = LExpr.denote tc op fv vt .nil e₂ τ h₂ := by
  subst he; rfl

local macro "danP " h:term:max : term => `(denote_eq_of_eq (by simp only [LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_read_identifier, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq] <;> rfl) (eqa $h) $h)

local macro "danA " h:term:max : term => `(denote_eq_of_eq (by simp only [LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_read_identifier, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq] <;> rfl) $h (eqa $h))

/-- Two semantic values under one interpretation are equal when their sorts are equal and
their contents are heterogeneously equal. -/
theorem SemValue.mk_eq_mk {tc : TyConstrInterp} {s₁ s₂ : LSort} {v₁ : SortDenote tc s₁}
    {v₂ : SortDenote tc s₂} (hs : s₁ = s₂) (hv : HEq v₁ v₂) :
    SemValue.mk tc s₁ v₁ = SemValue.mk tc s₂ v₂ := by
  subst hs; cases hv; rfl

omit [DecidableEq T.IDMeta] in
/-- Reading a stored value at its own sort and interpretation returns it. -/
private theorem ValStore.fvarVal_heq {tc : TyConstrInterp} [TyConstrInterp.AllInhabited tc]
    {σ : ValStore T} {x : Identifier T.IDMeta} {s : LSort} {v : SortDenote tc s} {s' : LSort}
    (hx : σ x = some ⟨tc, s, v⟩) (hs : s = s') :
    HEq (σ.fvarVal tc x s') v := by
  subst hs
  simp only [ValStore.fvarVal, hx, Option.bind_some]
  simp only [SemValue.read, and_self, ↓reduceDIte, Option.getD_some]
  exact cast_heq _ _

omit [DecidableEq T.IDMeta] in
/-- Reading a stored value at its own sort and interpretation returns it. -/
theorem ValStore.fvarVal_of_eq {tc : TyConstrInterp} [TyConstrInterp.AllInhabited tc]
    {σ : ValStore T} {x : Identifier T.IDMeta} {s : LSort} {v : SortDenote tc s}
    (hx : σ x = some ⟨tc, s, v⟩) : σ.fvarVal tc x s = v :=
  eq_of_heq (ValStore.fvarVal_heq hx rfl)

/-- A free variable evaluates to its stored value. -/
theorem LExpr.denoteEval_fvar {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {x : Identifier T.IDMeta} {ty : Option LMonoTy} {v : SemValue}
    (hx : σ x = some v) (hv : v.tc = M.model.tcInterp) :
    (LExpr.read m x ty : LExprM T).denoteEval M σ = some v := by
  obtain ⟨vtc, vs, vv⟩ := v
  simp only at hv
  subst hv
  rw [LExpr.denoteEval_eq_some_iff]
  have hann : (LExpr.read m x ty : LExprM T).annotateFvars σ.ann =
      .read m x (some vs.toMonoTy) := by
    simp [ValStore.ann, hx]
  have hy : ∀ y ∈ LExpr.LExpr.getVars (LExpr.read m x ty : LExprM T), y = x := by
    simp [LocShape.vars]
  refine ⟨fun y hy' => ⟨_, (hy y hy') ▸ hx, rfl⟩, vs.toMonoTy, hann ▸ .read (fun c hc => by simp at hc),
    LSort.toMonoTy_isGround vs, ?_⟩
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  symm
  apply SemValue.mk_eq_mk (LSort.toMonoTy_substTyVars _ _)
  refine (denote_heq_of_eq hann _ (.read (fun c hc => by simp at hc))).trans ?_
  rw [denote_fvar]
  letI := M.model.allInhabited
  exact ValStore.fvarVal_heq hx (LSort.toMonoTy_substTyVars _ _).symm

/-- A free variable that is unbound does not evaluate. -/
theorem LExpr.denoteEval_fvar_none {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {x : Identifier T.IDMeta} {ty : Option LMonoTy}
    (hx : σ x = none) :
    (LExpr.read m x ty : LExprM T).denoteEval M σ = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro v h
  obtain ⟨w, hw, -⟩ := LExpr.denoteEval_defines h x
      (by simp [LocShape.vars])
  simp_all

/-- A Boolean literal evaluates to its value. -/
theorem LExpr.denoteEval_boolConst {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {b : Bool} :
    (LExpr.const m (.boolConst b) : LExprM T).denoteEval M σ =
      some (SemValue.ofBool M.model.tcInterp b) := by
  rw [LExpr.denoteEval_eq_some_iff]
  have hc' : ((LExpr.const m (.boolConst b) : LExprM T).annotateFvars σ.ann).HasTypeA [] .bool := by
    eqs; exact .const rfl
  refine ⟨fun y hy => by simp at hy, .bool, hc', rfl, ?_⟩
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  rw [danA hc']
  unfold LExpr.denote
  rfl

/-- Evaluation is monotone under store extension. -/
theorem LExpr.denoteEval_mono {M : ModeledFactory T} {σ σ' : ValStore T}
    {e : LExprM T} {v : SemValue}
    (hext : ∀ x w, σ x = some w → σ' x = some w) (h : e.denoteEval M σ = some v) :
    e.denoteEval M σ' = some v := by
  rw [← h]
  symm
  apply LExpr.denoteEval_congr
  intro x ty hx
  obtain ⟨w, hw, -⟩ := LExpr.denoteEval_defines h x
    (LExpr.mem_getVars_of_mem_freeVars hx)
  rw [hw, hext x w hw]

end Laws

/-! ### Renaming free variables -/

/-- Renaming free variables does not change the result of type checking. -/
theorem typeCheck_mapFvarNames (g : Identifier T.IDMeta → Identifier T.IDMeta)
    (Δ : List LMonoTy) (e : LExprM T) :
    LExpr.typeCheck Δ (e.mapFvarNames g) = LExpr.typeCheck Δ e := by
  induction e generalizing Δ with
  | const | op | bvar => simp
  | read _ _ ty => cases ty <;> simp
  | abs _ _ ty _ ih => cases ty <;> simp [LExpr.mapFvarNames_abs, ih]
  | quant _ _ _ ty _ _ ih1 ih2 => cases ty <;> simp [LExpr.mapFvarNames_quant, ih1, ih2]
  | app _ _ _ ih1 ih2 => simp [LExpr.mapFvarNames_app, ih1, ih2]
  | ite _ _ _ _ ih1 ih2 ih3 => simp [LExpr.mapFvarNames_ite, ih1, ih2, ih3]
  | eq _ _ _ ih1 ih2 => simp [LExpr.mapFvarNames_eq, ih1, ih2]

/-- Renaming free variables preserves a typing derivation. -/
theorem LExpr.HasTypeA_mapFvarNames (g : Identifier T.IDMeta → Identifier T.IDMeta)
    {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy} (h : e.HasTypeA Δ τ) :
    (e.mapFvarNames g).HasTypeA Δ τ := by
  induction h with
  | const hw => eqs; exact .const hw
  | op => eqs; exact .op
  | read _ => eqs; exact .read (fun c hc => by simp at hc)
  | bvar h => eqs; exact .bvar h
  | abs _ ih => eqs; exact .abs ih
  | quant _ _ ih1 ih2 => eqs; exact .quant ih1 ih2
  | app _ _ ih1 ih2 => eqs; exact .app ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 => eqs; exact .ite ih1 ih2 ih3
  | eq _ _ ih1 ih2 => eqs; exact .eq ih1 ih2

/-- Renaming the free variables of `e` by `g` and reading them through `fv` denotes
like reading `e`'s free variables through `fv ∘ g`. -/
private theorem Denotes.mapFvarNames {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} (g : Identifier T.IDMeta → Identifier T.IDMeta)
    {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} {e : LExprM T} {τ : LMonoTy}
    {h : e.HasTypeA Δ τ} {v : TyDenote tc vt τ}
    (hd : Denotes tc op (fun x s => fv (g x) s) vt bv e τ h v) :
    Denotes tc op fv vt bv (e.mapFvarNames g) τ (LExpr.HasTypeA_mapFvarNames g h) v := by
  induction hd with
  | const => eqs; exact .const _
  | op => eqs; exact .op _
  | read => eqs; exact Denotes.read_var _
  | bvar => eqs; exact .bvar _
  | abs _ _ ih => eqs; exact .abs _ ih
  | app _ _ _ ih1 ih2 => eqs; exact .app _ ih1 ih2
  | ite_true _ _ _ ih1 ih2 => eqs; exact .ite_true _ ih1 ih2
  | ite_false _ _ _ ih1 ih2 => eqs; exact .ite_false _ ih1 ih2
  | eq_true _ _ _ ih1 ih2 => eqs; exact .eq_true _ ih1 ih2
  | eq_false _ _ _ hne ih1 ih2 => eqs; exact .eq_false _ ih1 ih2 hne
  | quant_all_true _ _ ih => eqs; exact .quant_all_true _ ih
  | quant_all_false _ w _ ih => eqs; exact .quant_all_false _ w ih
  | quant_exist_true _ w _ ih => eqs; exact .quant_exist_true _ w ih
  | quant_exist_false _ _ ih => eqs; exact .quant_exist_false _ ih

/-- The denotation of a renamed expression is the denotation of the original under the
valuation read through the renaming. -/
private theorem denote_mapFvarNames {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} (g : Identifier T.IDMeta → Identifier T.IDMeta)
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {e : LExprM T} {τ : LMonoTy}
    (h : e.HasTypeA Δ τ) (h' : (e.mapFvarNames g).HasTypeA Δ τ) :
    LExpr.denote tc op fv vt bv (e.mapFvarNames g) τ h' =
      LExpr.denote tc op (fun x s => fv (g x) s) vt bv e τ h :=
  (Denotes_denote (Denotes.mapFvarNames g (denote_Denotes _ _ _ _ bv e τ h))).symm

/-- The free variables of a renamed expression are the renamed free variables, with their
annotations. -/
theorem LExpr.freeVars_mapFvarNames [DecidableEq T.IDMeta]
    (g : Identifier T.IDMeta → Identifier T.IDMeta) (e : LExprM T) :
    (e.mapFvarNames g).freeVars = e.freeVars.map fun p => (g p.1, p.2) := by
  induction e <;> simp_all [LExpr.mapFvarNames_const, LExpr.mapFvarNames_op, LExpr.mapFvarNames_bvar, LExpr.mapFvarNames_abs, LExpr.mapFvarNames_quant, LExpr.mapFvarNames_app, LExpr.mapFvarNames_ite, LExpr.mapFvarNames_eq, LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar, LExpr.freeVars_quant, LExpr.freeVars_app, LExpr.freeVars_ite, LExpr.freeVars_eq]

/-- Annotating a renamed expression is renaming the expression annotated through the renaming. -/
theorem LExpr.annotateFvars_mapFvarNames (g : Identifier T.IDMeta → Identifier T.IDMeta)
    (ann : Identifier T.IDMeta → Option LMonoTy) (e : LExprM T) :
    (e.mapFvarNames g).annotateFvars ann = (e.annotateFvars (ann ∘ g)).mapFvarNames g := by
  induction e <;> simp_all [LExpr.mapFvarNames_const, LExpr.mapFvarNames_op, LExpr.mapFvarNames_bvar, LExpr.mapFvarNames_abs, LExpr.mapFvarNames_quant, LExpr.mapFvarNames_app, LExpr.mapFvarNames_ite, LExpr.mapFvarNames_eq, LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq]

/-- **Renaming law.**  Evaluating `e` with its free variables renamed by `g` is
evaluating `e` in the store read through `g`. -/
theorem LExpr.denoteEval_mapFvarNames [DecidableEq T.IDMeta] {M : ModeledFactory T}
    {σ : ValStore T} (g : Identifier T.IDMeta → Identifier T.IDMeta) (e : LExprM T) :
    (e.mapFvarNames g).denoteEval M σ = e.denoteEval M (σ ∘ g) := by
  have hann : (e.mapFvarNames g).annotateFvars σ.ann =
      (e.annotateFvars (ValStore.ann (σ ∘ g))).mapFvarNames g :=
    LExpr.annotateFvars_mapFvarNames g σ.ann e
  have hdef : σ.Defines M.model.tcInterp (e.mapFvarNames g) ↔
      ValStore.Defines (σ ∘ g) M.model.tcInterp e := by
    simp only [ValStore.Defines, getVars_eq_freeVars_idents, LExpr.freeVars_mapFvarNames,
      List.map_map, List.mem_map, Function.comp_apply, Prod.exists, exists_and_right,
      forall_exists_index,
      and_imp, exists_eq_right]
    constructor
    · intro h x ty hx; exact h (g x) x ty hx rfl
    · intro h x y ty hy hgx; subst hgx; exact h y ty hy
  apply Option.ext
  intro v
  rw [LExpr.denoteEval_eq_some_iff, LExpr.denoteEval_eq_some_iff, hdef]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨τ, hτ, hg, rfl⟩
    have hτ' : (e.annotateFvars (ValStore.ann (σ ∘ g))).HasTypeA [] τ := by
      rw [hann] at hτ
      exact (LExpr.HasTypeA_iff_typeCheck _ _ _).mpr
        (by rw [← LExpr.HasTypeA_to_typeCheck hτ]; exact (typeCheck_mapFvarNames g _ _).symm)
    refine ⟨τ, hτ', hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    refine eq_of_heq ((denote_heq_of_eq hann hτ (LExpr.HasTypeA_mapFvarNames g hτ')).trans ?_)
    rw [denote_mapFvarNames g .nil hτ']
    rfl
  · rintro ⟨τ, hτ, hg, rfl⟩
    have hτ' : ((e.mapFvarNames g).annotateFvars σ.ann).HasTypeA [] τ :=
      hann ▸ LExpr.HasTypeA_mapFvarNames g hτ
    refine ⟨τ, hτ', hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    symm
    refine eq_of_heq ((denote_heq_of_eq hann hτ' (LExpr.HasTypeA_mapFvarNames g hτ)).trans ?_)
    rw [denote_mapFvarNames g .nil hτ]
    rfl

/-! ### Substituting free variables -/

section Subst

/-- Substituting free variables by expressions whose type checks match their annotations does
not change the result of type checking. -/
theorem LExpr.typeCheck_substFvarsBy (look : Identifier T.IDMeta → Option (LExprM T)) :
    ∀ (e : LExprM T) (Δ : List LMonoTy),
      (∀ x tyo r, (x, tyo) ∈ e.freeVars → look x = some r → ∀ Δ', LExpr.typeCheck Δ' r = tyo) →
      LExpr.typeCheck Δ (e.substFvarsBy look) = LExpr.typeCheck Δ e := by
  intro e
  induction e with
  | const | op | bvar => intros; simp
  | read m x tyo =>
    intro Δ hl
    simp only [LExpr.substFvarsBy_read_identifier]
    cases h : look x with
    | none => rfl
    | some r =>
      simp only
      rw [typeCheck_replaceMetadata1, hl x tyo r (by simp) h Δ]
      cases tyo <;> simp
  | abs m n ty b ih =>
    intro Δ hl
    cases ty with
    | none => simp
    | some aty =>
      simp only [LExpr.substFvarsBy_abs, typeCheck_abs_some]
      rw [ih _ (fun x tyo r hx => hl x tyo r (by simpa [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar, LExpr.freeVars_read_identifier, LExpr.freeVars_abs, LExpr.freeVars_quant, LExpr.freeVars_app, LExpr.freeVars_ite, LExpr.freeVars_eq] using hx))]
  | quant m k n ty tr b ihtr ihb =>
    intro Δ hl
    simp only [LExpr.freeVars_quant, List.mem_append] at hl
    cases ty with
    | none => simp
    | some qty =>
      simp only [LExpr.substFvarsBy_quant, typeCheck_quant_some]
      rw [ihtr _ (fun x tyo r hx => hl x tyo r (.inl hx)),
          ihb _ (fun x tyo r hx => hl x tyo r (.inr hx))]
  | app m f a ihf iha =>
    intro Δ hl
    simp only [LExpr.freeVars_app, List.mem_append] at hl
    simp only [LExpr.substFvarsBy_app, typeCheck_app_eqn]
    rw [ihf _ (fun x tyo r hx => hl x tyo r (.inl hx)),
        iha _ (fun x tyo r hx => hl x tyo r (.inr hx))]
  | ite m c t e ihc iht ihe =>
    intro Δ hl
    simp only [LExpr.freeVars_ite, List.mem_append] at hl
    simp only [LExpr.substFvarsBy_ite, typeCheck_ite_eqn]
    rw [ihc _ (fun x tyo r hx => hl x tyo r (.inl (.inl hx))),
      iht _ (fun x tyo r hx => hl x tyo r (.inl (.inr hx))),
      ihe _ (fun x tyo r hx => hl x tyo r (.inr hx))]
  | eq m a b iha ihb =>
    intro Δ hl
    simp only [LExpr.freeVars_eq, List.mem_append] at hl
    simp only [LExpr.substFvarsBy_eq, typeCheck_eq_eqn]
    rw [iha _ (fun x tyo r hx => hl x tyo r (.inl hx)),
        ihb _ (fun x tyo r hx => hl x tyo r (.inr hx))]

/-- Substituting free variables by expressions whose type checks match their annotations
preserves a typing derivation. -/
theorem LExpr.HasTypeA_substFvarsBy {look : Identifier T.IDMeta → Option (LExprM T)}
    {e : LExprM T} {Δ : List LMonoTy} {τ : LMonoTy}
    (hl : ∀ x tyo r, (x, tyo) ∈ e.freeVars → look x = some r → ∀ Δ', LExpr.typeCheck Δ' r = tyo)
    (h : e.HasTypeA Δ τ) : (e.substFvarsBy look).HasTypeA Δ τ :=
  LExpr.typeCheck_to_HasTypeA
    ((LExpr.typeCheck_substFvarsBy look e Δ hl).trans (LExpr.HasTypeA_to_typeCheck h))

/-- Transport a denotation along an equality of expressions. -/
private theorem Denotes.of_expr_eq {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
    {fv : FreeVarVal T tc} {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} {e₁ e₂ : LExprM T}
    {τ : LMonoTy} {h₁ : e₁.HasTypeA Δ τ} {h₂ : e₂.HasTypeA Δ τ} {v : TyDenote tc vt τ}
    (he : e₁ = e₂) (hd : Denotes tc op fv vt bv e₂ τ h₂ v) : Denotes tc op fv vt bv e₁ τ h₁ v := by
  subst he; exact hd

/-- Denotation is invariant under a root-metadata replacement, lifted to `Denotes`. -/
private theorem Denotes.replaceMetadata1 {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
    {fv : FreeVarVal T tc} {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} (m : T.mono.base.Metadata)
    {e : LExprM T} {τ : LMonoTy} {h : (LExpr.replaceMetadata1 m e).HasTypeA Δ τ}
    {v : TyDenote tc vt τ}
    (hd : Denotes tc op fv vt bv e τ (HasTypeA_of_replaceMetadata1 m h) v) :
    Denotes tc op fv vt bv (LExpr.replaceMetadata1 m e) τ h v := by
  rw [Denotes_denote hd, ← denote_replaceMetadata1 _ _ _ _ bv m h]
  exact denote_Denotes _ _ _ _ bv (LExpr.replaceMetadata1 m e) τ h

/-- Substituting, for free variables, expressions that denote the variables' values
preserves the denotation. -/
private theorem Denotes.substFvarsBy {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
    {fv fv' : FreeVarVal T tc} (look : Identifier T.IDMeta → Option (LExprM T))
    {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} {e : LExprM T} {τ : LMonoTy}
    {h : e.HasTypeA Δ τ} {v : TyDenote tc vt τ}
    (hd : Denotes tc op fv vt bv e τ h v) :
    (∀ x tyo r, (x, tyo) ∈ e.freeVars → look x = some r → ∀ Δ', LExpr.typeCheck Δ' r = tyo) →
    (∀ x ty r, (x, some ty) ∈ e.freeVars → look x = some r →
      ∀ Δ' (bv' : BVarVal tc vt Δ') (hr : r.HasTypeA Δ' ty),
        Denotes tc op fv' vt bv' r ty hr (fv x (ty.substTyVars vt))) →
    (∀ x ty, (x, some ty) ∈ e.freeVars → look x = none →
      fv' x (ty.substTyVars vt) = fv x (ty.substTyVars vt)) →
    ∀ h' : (e.substFvarsBy look).HasTypeA Δ τ,
      Denotes tc op fv' vt bv (e.substFvarsBy look) τ h' v := by
  induction hd with
  | const => intros; eqs; exact .const _
  | op => intros; eqs; exact .op _
  | bvar => intros; eqs; exact .bvar _
  | read bv' =>
    rename_i m x ty _ _ _ _ _ _
    intro _ hden hfv h'
    cases hl : look x with
    | none =>
      have he : (LExpr.read m x (some ty) : LExprM T).substFvarsBy look = .read m x
          (some ty) := by
        simp [hl]
      refine Denotes.of_expr_eq he ?_ (h₂ := .read (fun c hc => by simp at hc))
      simp only [LocValuation.val_identInterp]
      rw [← hfv x ty (by simp) hl]
      exact Denotes.read_var _
    | some r =>
      have he : (LExpr.read m x (some ty) : LExprM T).substFvarsBy look =
          LExpr.replaceMetadata1 m r := by
        simp [hl]
      refine Denotes.of_expr_eq he (h₂ := he ▸ h') ?_
      exact Denotes.replaceMetadata1 m
        (hden x ty r (by simp) hl _ _
          (HasTypeA_of_replaceMetadata1 m (he ▸ h')))
  | abs bv' hbody ih =>
    rename_i m name aty rty body h_body _ f
    intro htc hden hfv h'
    have htc' : ∀ x tyo r, (x, tyo) ∈ body.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r
            (by simpa [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar, LExpr.freeVars_read_identifier, LExpr.freeVars_abs, LExpr.freeVars_quant, LExpr.freeVars_app, LExpr.freeVars_ite, LExpr.freeVars_eq] using hx)
    eqs; exact .abs _ fun x => ih x htc'
        (fun y ty r hy => hden y ty r (by simpa [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar, LExpr.freeVars_read_identifier, LExpr.freeVars_abs, LExpr.freeVars_quant, LExpr.freeVars_app, LExpr.freeVars_ite, LExpr.freeVars_eq] using hy))
      (fun y ty hy => hfv y ty (by simpa [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar, LExpr.freeVars_read_identifier, LExpr.freeVars_abs, LExpr.freeVars_quant, LExpr.freeVars_app, LExpr.freeVars_ite, LExpr.freeVars_eq] using hy))
      (LExpr.HasTypeA_substFvarsBy htc' h_body)
  | app bv' hfn harg ihfn iharg =>
    rename_i m fn arg aty τ h_fn h_arg _ vf va
    intro htc hden hfv h'
    simp only [LExpr.freeVars_app, List.mem_append] at htc hden hfv
    have htc1 : ∀ x tyo r, (x, tyo) ∈ fn.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inl hx)
    have htc2 : ∀ x tyo r, (x, tyo) ∈ arg.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .app _
      (ihfn htc1 (fun x ty r hx => hden x ty r (.inl hx)) (fun x ty hx => hfv x ty (.inl hx))
        (LExpr.HasTypeA_substFvarsBy htc1 h_fn))
      (iharg htc2 (fun x ty r hx => hden x ty r (.inr hx)) (fun x ty hx => hfv x ty (.inr hx))
        (LExpr.HasTypeA_substFvarsBy htc2 h_arg))
  | ite_true bv' hc ht ihc iht =>
    rename_i m c t e τ h_c h_t _ v
    intro htc hden hfv h'
    simp only [LExpr.freeVars_ite, List.mem_append] at htc hden hfv
    have htc1 : ∀ x tyo r, (x, tyo) ∈ c.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inl (.inl hx))
    have htc2 : ∀ x tyo r, (x, tyo) ∈ t.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inl (.inr hx))
    eqs; exact .ite_true _
      (ihc htc1 (fun x ty r hx => hden x ty r (.inl (.inl hx)))
        (fun x ty hx => hfv x ty (.inl (.inl hx))) (LExpr.HasTypeA_substFvarsBy htc1 h_c))
      (iht htc2 (fun x ty r hx => hden x ty r (.inl (.inr hx)))
        (fun x ty hx => hfv x ty (.inl (.inr hx))) (LExpr.HasTypeA_substFvarsBy htc2 h_t))
  | ite_false bv' hc he ihc ihe =>
    rename_i m c t e τ h_c h_e _ v
    intro htc hden hfv h'
    simp only [LExpr.freeVars_ite, List.mem_append] at htc hden hfv
    have htc1 : ∀ x tyo r, (x, tyo) ∈ c.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inl (.inl hx))
    have htc3 : ∀ x tyo r, (x, tyo) ∈ e.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .ite_false _
      (ihc htc1 (fun x ty r hx => hden x ty r (.inl (.inl hx)))
        (fun x ty hx => hfv x ty (.inl (.inl hx))) (LExpr.HasTypeA_substFvarsBy htc1 h_c))
      (ihe htc3 (fun x ty r hx => hden x ty r (.inr hx))
        (fun x ty hx => hfv x ty (.inr hx)) (LExpr.HasTypeA_substFvarsBy htc3 h_e))
  | eq_true bv' h1 h2 ih1 ih2 =>
    rename_i m e1 e2 τ' h_1 h_2 _ v
    intro htc hden hfv h'
    simp only [LExpr.freeVars_eq, List.mem_append] at htc hden hfv
    have htc1 : ∀ x tyo r, (x, tyo) ∈ e1.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inl hx)
    have htc2 : ∀ x tyo r, (x, tyo) ∈ e2.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .eq_true _
      (ih1 htc1 (fun x ty r hx => hden x ty r (.inl hx)) (fun x ty hx => hfv x ty (.inl hx))
        (LExpr.HasTypeA_substFvarsBy htc1 h_1))
      (ih2 htc2 (fun x ty r hx => hden x ty r (.inr hx)) (fun x ty hx => hfv x ty (.inr hx))
        (LExpr.HasTypeA_substFvarsBy htc2 h_2))
  | eq_false bv' h1 h2 hne ih1 ih2 =>
    rename_i m e1 e2 τ' h_1 h_2 _ v1 v2
    intro htc hden hfv h'
    simp only [LExpr.freeVars_eq, List.mem_append] at htc hden hfv
    have htc1 : ∀ x tyo r, (x, tyo) ∈ e1.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inl hx)
    have htc2 : ∀ x tyo r, (x, tyo) ∈ e2.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .eq_false _
      (ih1 htc1 (fun x ty r hx => hden x ty r (.inl hx)) (fun x ty hx => hfv x ty (.inl hx))
        (LExpr.HasTypeA_substFvarsBy htc1 h_1))
      (ih2 htc2 (fun x ty r hx => hden x ty r (.inr hx)) (fun x ty hx => hfv x ty (.inr hx))
        (LExpr.HasTypeA_substFvarsBy htc2 h_2)) hne
  | quant_all_true bv' hall ih =>
    rename_i m name qty tr body h_body _
    intro htc hden hfv h'
    simp only [LExpr.freeVars_quant, List.mem_append] at htc hden hfv
    have htc2 : ∀ x tyo r, (x, tyo) ∈ body.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .quant_all_true _ fun x => ih x htc2 (fun y ty r hy => hden y ty r (.inr hy))
      (fun y ty hy => hfv y ty (.inr hy)) (LExpr.HasTypeA_substFvarsBy htc2 h_body)
  | quant_all_false bv' w hbody ih =>
    rename_i m name qty tr body h_body _
    intro htc hden hfv h'
    simp only [LExpr.freeVars_quant, List.mem_append] at htc hden hfv
    have htc2 : ∀ x tyo r, (x, tyo) ∈ body.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .quant_all_false _ w (ih htc2 (fun y ty r hy => hden y ty r (.inr hy))
      (fun y ty hy => hfv y ty (.inr hy)) (LExpr.HasTypeA_substFvarsBy htc2 h_body))
  | quant_exist_true bv' w hbody ih =>
    rename_i m name qty tr body h_body _
    intro htc hden hfv h'
    simp only [LExpr.freeVars_quant, List.mem_append] at htc hden hfv
    have htc2 : ∀ x tyo r, (x, tyo) ∈ body.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .quant_exist_true _ w (ih htc2 (fun y ty r hy => hden y ty r (.inr hy))
      (fun y ty hy => hfv y ty (.inr hy)) (LExpr.HasTypeA_substFvarsBy htc2 h_body))
  | quant_exist_false bv' hall ih =>
    rename_i m name qty tr body h_body _
    intro htc hden hfv h'
    simp only [LExpr.freeVars_quant, List.mem_append] at htc hden hfv
    have htc2 : ∀ x tyo r, (x, tyo) ∈ body.freeVars → look x = some r → ∀ Δ',
        LExpr.typeCheck Δ' r = tyo := fun x tyo r hx => htc x tyo r (.inr hx)
    eqs; exact .quant_exist_false _ fun x => ih x htc2 (fun y ty r hy => hden y ty r (.inr hy))
      (fun y ty hy => hfv y ty (.inr hy)) (LExpr.HasTypeA_substFvarsBy htc2 h_body)

/-- Substituting free variables by expressions that denote their values (and leaving the
others at the same values) preserves the denotation. -/
theorem denote_substFvarsBy {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
    {fv fv' : FreeVarVal T tc} (look : Identifier T.IDMeta → Option (LExprM T))
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {e : LExprM T} {τ : LMonoTy}
    (htc : ∀ x tyo r, (x, tyo) ∈ e.freeVars → look x = some r → ∀ Δ',
      LExpr.typeCheck Δ' r = tyo)
    (hden : ∀ x ty r, (x, some ty) ∈ e.freeVars → look x = some r →
      ∀ Δ' (bv' : BVarVal tc vt Δ') (hr : r.HasTypeA Δ' ty),
        LExpr.denote tc op fv' vt bv' r ty hr = fv x (ty.substTyVars vt))
    (hfv : ∀ x ty, (x, some ty) ∈ e.freeVars → look x = none →
      fv' x (ty.substTyVars vt) = fv x (ty.substTyVars vt))
    (h : e.HasTypeA Δ τ) (h' : (e.substFvarsBy look).HasTypeA Δ τ) :
    LExpr.denote tc op fv' vt bv (e.substFvarsBy look) τ h' = LExpr.denote tc op fv vt bv e τ h :=
  (Denotes_denote (Denotes.substFvarsBy look (denote_Denotes _ _ _ _ bv e τ h) htc
    (fun x ty r hx hl Δ' bv' hr =>
      (hden x ty r hx hl Δ' bv' hr) ▸ denote_Denotes _ _ _ _ bv' r ty hr)
    hfv h')).symm

/-- Annotating commutes with a root-metadata replacement (neither looks at the root metadata). -/
private theorem LExpr.annotateFvars_replaceMetadata1 (ann : Identifier T.IDMeta → Option LMonoTy)
    (m : T.mono.base.Metadata) (e : LExprM T) :
    (LExpr.replaceMetadata1 m e).annotateFvars ann = LExpr.replaceMetadata1 m (e.annotateFvars ann) := by
  cases e <;> simp [LExpr.replaceMetadata1, LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq]

/-- `typeCheckWith` is invariant under a root-metadata replacement. -/
theorem LExpr.typeCheckWith_replaceMetadata1 (F : Factory T) (ctx : List LMonoTy)
    (m : T.Metadata) (e : LExprM T) :
    (LExpr.replaceMetadata1 m e).typeCheckWith F ctx = e.typeCheckWith F ctx := by
  unfold LExpr.typeCheckWith
  rw [typeCheck_replaceMetadata1,
    show (LExpr.replaceMetadata1 m e).opsConsistent F = e.opsConsistent F from by cases e <;> rfl]

/-- `denoteEvalResult` is invariant under a root-metadata replacement. -/
theorem LExpr.denoteEvalResult_replaceMetadata1 [DecidableEq T.IDMeta] (M : ModeledFactory T)
    (σ : ValStore T) (m : T.mono.base.Metadata) (e : LExprM T) (τ : LMonoTy)
    (h1 : ((LExpr.replaceMetadata1 m e).annotateFvars σ.ann).HasTypeA [] τ)
    (h2 : (e.annotateFvars σ.ann).HasTypeA [] τ) :
    (LExpr.replaceMetadata1 m e).denoteEvalResult M σ τ h1 = e.denoteEvalResult M σ τ h2 := by
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  simp only [LExpr.annotateFvars_replaceMetadata1]
  rw [denote_replaceMetadata1]

/-- `denoteEval` is invariant under a root-metadata replacement: the root metadata affects
neither the free variables, the annotated type check, nor the denotation. -/
theorem LExpr.denoteEval_replaceMetadata1 [DecidableEq T.IDMeta] (M : ModeledFactory T) (σ : ValStore T)
    (m : T.mono.base.Metadata) (e : LExprM T) :
    (LExpr.replaceMetadata1 m e).denoteEval M σ = e.denoteEval M σ := by
  have hgv : LExpr.LExpr.getVars (LExpr.replaceMetadata1 m e) = LExpr.LExpr.getVars e := by
    cases e <;> simp [LExpr.replaceMetadata1]
  have hdef : σ.Defines M.model.tcInterp (LExpr.replaceMetadata1 m e)
            ↔ σ.Defines M.model.tcInterp e := by
    unfold ValStore.Defines; rw [hgv]
  have hs : LExpr.typeCheck [] ((LExpr.replaceMetadata1 m e).annotateFvars σ.ann)
          = LExpr.typeCheck [] (e.annotateFvars σ.ann) := by
    rw [LExpr.annotateFvars_replaceMetadata1, typeCheck_replaceMetadata1]
  simp only [LExpr.denoteEval_core]
  rw [propext hdef]
  congr 1
  split
  · rename_i τ h1
    rw [hs] at h1
    split
    · rename_i hg
      split
      · rename_i τ' h2
        rw [h1] at h2
        obtain rfl := Option.some.inj h2
        split
        · exact congrArg some (LExpr.denoteEvalResult_replaceMetadata1 M σ m e τ _ _)
        · rename_i hg'
          exact absurd hg hg'
      · simp_all
    · rename_i hg
      split
      · rename_i τ' h2
        rw [h1] at h2
        obtain rfl := Option.some.inj h2
        split
        · rename_i hg'
          exact absurd hg' hg
        · rfl
      · simp_all
  · rename_i h1
    rw [hs] at h1
    split
    · rename_i τ' h2
      rw [h1] at h2
      simp at h2
    · rfl

/-- `annotateFvars` commutes with a full same-type metadata replacement. -/
private theorem LExpr.annotateFvars_replaceMetadata (ann : Identifier T.IDMeta → Option LMonoTy)
    (f : T.mono.base.Metadata → T.mono.base.Metadata) (e : LExprM T) :
    (LExpr.replaceMetadata e f).annotateFvars ann = LExpr.replaceMetadata (e.annotateFvars ann) f := by
  induction e <;> simp_all [LExpr.replaceMetadata, LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq]

/-- `denoteEvalResult` is invariant under a full same-type metadata replacement. -/
theorem LExpr.denoteEvalResult_replaceMetadata [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta]
    (M : ModeledFactory T)
    (σ : ValStore T) (f : T.mono.base.Metadata → T.mono.base.Metadata) (e : LExprM T) (τ : LMonoTy)
    (h1 : ((LExpr.replaceMetadata e f).annotateFvars σ.ann).HasTypeA [] τ)
    (h2 : (e.annotateFvars σ.ann).HasTypeA [] τ) :
    (LExpr.replaceMetadata e f).denoteEvalResult M σ τ h1 = e.denoteEvalResult M σ τ h2 := by
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  congr 1
  rw [denote_replaceMetadata (e₁ := annotateFvars σ.ann e) (f := f)]
  congr 1
  exact LExpr.annotateFvars_replaceMetadata σ.ann f e

/-- `denoteEval` is invariant under a full same-type metadata replacement: metadata affects
neither the free variables, the annotated type check, nor the denotation. -/
theorem LExpr.denoteEval_replaceMetadata [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta]
    (M : ModeledFactory T) (σ : ValStore T)
    (f : T.mono.base.Metadata → T.mono.base.Metadata) (e : LExprM T) :
    (LExpr.replaceMetadata e f).denoteEval M σ = e.denoteEval M σ := by
  have hgv : LExpr.LExpr.getVars (LExpr.replaceMetadata e f) = LExpr.LExpr.getVars e :=
    LExpr.Proofs.getVars_replaceMetadata e f
  have hdef : σ.Defines M.model.tcInterp (LExpr.replaceMetadata e f)
            ↔ σ.Defines M.model.tcInterp e := by
    unfold ValStore.Defines; rw [hgv]
  have hs : LExpr.typeCheck [] ((LExpr.replaceMetadata e f).annotateFvars σ.ann)
          = LExpr.typeCheck [] (e.annotateFvars σ.ann) := by
    rw [LExpr.annotateFvars_replaceMetadata, ← replaceMetadata_typeCheck]
  simp only [LExpr.denoteEval_core]
  rw [propext hdef]
  congr 1
  split
  · rename_i τ h1
    rw [hs] at h1
    split
    · rename_i hg
      split
      · rename_i τ' h2
        rw [h1] at h2
        obtain rfl := Option.some.inj h2
        split
        · exact congrArg some (LExpr.denoteEvalResult_replaceMetadata M σ f e τ _ _)
        · rename_i hg'
          exact absurd hg hg'
      · simp_all
    · rename_i hg
      split
      · rename_i τ' h2
        rw [h1] at h2
        obtain rfl := Option.some.inj h2
        split
        · rename_i hg'
          exact absurd hg' hg
        · rfl
      · simp_all
  · rename_i h1
    rw [hs] at h1
    split
    · rename_i τ' h2
      rw [h1] at h2
      simp at h2
    · rfl


/-- Annotating a substituted expression is substituting, by the annotated replacements, into
the expression annotated on its unsubstituted variables. -/
theorem LExpr.annotateFvars_substFvarsBy (look : Identifier T.IDMeta → Option (LExprM T))
    (ann ann' : Identifier T.IDMeta → Option LMonoTy) (e : LExprM T)
    (h : ∀ x ty, (x, ty) ∈ e.freeVars → look x = none → ann' x = ann x) :
    (e.substFvarsBy look).annotateFvars ann' =
      (e.annotateFvars ann).substFvarsBy fun x => (look x).map (·.annotateFvars ann') := by
  induction e with
  | const | op | bvar => simp
  | read m x ty =>
    cases hl : look x with
    | none =>
      simp [hl, h x ty (by simp) hl]
    | some r => simp [hl, LExpr.annotateFvars_replaceMetadata1]
  | abs m n ty b ih =>
    simp only [LExpr.substFvarsBy_abs, LExpr.annotateFvars_abs]
    rw [ih (fun x ty hx => h x ty (by simpa [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar, LExpr.freeVars_read_identifier, LExpr.freeVars_abs, LExpr.freeVars_quant, LExpr.freeVars_app, LExpr.freeVars_ite, LExpr.freeVars_eq] using hx))]
  | quant m k n ty tr b ihtr ihb =>
    simp only [LExpr.freeVars_quant, List.mem_append] at h
    simp only [LExpr.substFvarsBy_quant, LExpr.annotateFvars_quant]
    rw [ihtr (fun x ty hx => h x ty (.inl hx)), ihb (fun x ty hx => h x ty (.inr hx))]
  | app m f a ihf iha =>
    simp only [LExpr.freeVars_app, List.mem_append] at h
    simp only [LExpr.substFvarsBy_app, LExpr.annotateFvars_app]
    rw [ihf (fun x ty hx => h x ty (.inl hx)), iha (fun x ty hx => h x ty (.inr hx))]
  | ite m c t e ihc iht ihe =>
    simp only [LExpr.freeVars_ite, List.mem_append] at h
    simp only [LExpr.substFvarsBy_ite, LExpr.annotateFvars_ite]
    rw [ihc (fun x ty hx => h x ty (.inl (.inl hx))), iht (fun x ty hx => h x ty (.inl (.inr hx))),
      ihe (fun x ty hx => h x ty (.inr hx))]
  | eq m a b iha ihb =>
    simp only [LExpr.freeVars_eq, List.mem_append] at h
    simp only [LExpr.substFvarsBy_eq, LExpr.annotateFvars_eq]
    rw [iha (fun x ty hx => h x ty (.inl hx)), ihb (fun x ty hx => h x ty (.inr hx))]

/-- A free variable of a substitution result is an unsubstituted free variable, or a free
variable of a substituted expression. -/
theorem LExpr.mem_freeVars_substFvarsBy {look : Identifier T.IDMeta → Option (LExprM T)}
    {e : LExprM T} {x : Identifier T.IDMeta} {ty : Option LMonoTy}
    (hx : (x, ty) ∈ (e.substFvarsBy look).freeVars) :
    ((x, ty) ∈ e.freeVars ∧ look x = none) ∨
      ∃ y tyy r, (y, tyy) ∈ e.freeVars ∧ look y = some r ∧ (x, ty) ∈ r.freeVars := by
  induction e with
  | const | op | bvar => simp [LExpr.substFvarsBy_const, LExpr.substFvarsBy_op, LExpr.substFvarsBy_bvar, LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar] at hx
  | read m y tyy =>
    cases hl : look y with
    | none =>
      simp only [LExpr.substFvarsBy_read_identifier, hl] at hx
      simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .inl ⟨by simp, hl⟩
    | some r =>
      simp only [LExpr.substFvarsBy_read_identifier, hl] at hx
      rw [LExpr.freeVars_replaceMetadata1] at hx
      exact .inr ⟨y, tyy, r, by simp, hl, hx⟩
  | abs m n ty' b ih =>
    simp only [LExpr.substFvarsBy_abs, LExpr.freeVars_abs] at hx ⊢
    exact ih hx
  | quant m k n ty' tr b ihtr ihb =>
    simp only [LExpr.substFvarsBy_quant, LExpr.freeVars_quant, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · rcases ihtr hx with ⟨h1, h2⟩ | ⟨y, t, r, h1, h2, h3⟩
      · exact .inl ⟨.inl h1, h2⟩
      · exact .inr ⟨y, t, r, .inl h1, h2, h3⟩
    · rcases ihb hx with ⟨h1, h2⟩ | ⟨y, t, r, h1, h2, h3⟩
      · exact .inl ⟨.inr h1, h2⟩
      · exact .inr ⟨y, t, r, .inr h1, h2, h3⟩
  | app m f a ihf iha =>
    simp only [LExpr.substFvarsBy_app, LExpr.freeVars_app, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · rcases ihf hx with ⟨h1, h2⟩ | ⟨y, t, r, h1, h2, h3⟩
      · exact .inl ⟨.inl h1, h2⟩
      · exact .inr ⟨y, t, r, .inl h1, h2, h3⟩
    · rcases iha hx with ⟨h1, h2⟩ | ⟨y, t, r, h1, h2, h3⟩
      · exact .inl ⟨.inr h1, h2⟩
      · exact .inr ⟨y, t, r, .inr h1, h2, h3⟩
  | ite m c t e ihc iht ihe =>
    simp only [LExpr.substFvarsBy_ite, LExpr.freeVars_ite, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · rcases ihc hx with ⟨h1, h2⟩ | ⟨y, t, r, h1, h2, h3⟩
      · exact .inl ⟨.inl (.inl h1), h2⟩
      · exact .inr ⟨y, t, r, .inl (.inl h1), h2, h3⟩
    · rcases iht hx with ⟨h1, h2⟩ | ⟨y, t', r, h1, h2, h3⟩
      · exact .inl ⟨.inl (.inr h1), h2⟩
      · exact .inr ⟨y, t', r, .inl (.inr h1), h2, h3⟩
    · rcases ihe hx with ⟨h1, h2⟩ | ⟨y, t', r, h1, h2, h3⟩
      · exact .inl ⟨.inr h1, h2⟩
      · exact .inr ⟨y, t', r, .inr h1, h2, h3⟩
  | eq m a b iha ihb =>
    simp only [LExpr.substFvarsBy_eq, LExpr.freeVars_eq, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · rcases iha hx with ⟨h1, h2⟩ | ⟨y, t, r, h1, h2, h3⟩
      · exact .inl ⟨.inl h1, h2⟩
      · exact .inr ⟨y, t, r, .inl h1, h2, h3⟩
    · rcases ihb hx with ⟨h1, h2⟩ | ⟨y, t, r, h1, h2, h3⟩
      · exact .inl ⟨.inr h1, h2⟩
      · exact .inr ⟨y, t, r, .inr h1, h2, h3⟩

/-- An unsubstituted free variable remains free after substitution; a free variable of
a substituted expression becomes free. -/
theorem LExpr.mem_freeVars_substFvarsBy_of {look : Identifier T.IDMeta → Option (LExprM T)}
    {e : LExprM T} {x : Identifier T.IDMeta} {ty : Option LMonoTy}
    (hx : (x, ty) ∈ e.freeVars) :
    (look x = none → (x, ty) ∈ (e.substFvarsBy look).freeVars) ∧
      ∀ r, look x = some r → ∀ p ∈ r.freeVars, p ∈ (e.substFvarsBy look).freeVars := by
  induction e with
  | const | op | bvar => simp [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_bvar] at hx
  | read m y tyy =>
    simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨fun hl => by simp [hl], fun r hl p hp => ?_⟩
    simpa [LExpr.substFvarsBy_const, LExpr.substFvarsBy_op, LExpr.substFvarsBy_bvar, LExpr.substFvarsBy_read_identifier, LExpr.substFvarsBy_abs, LExpr.substFvarsBy_quant, LExpr.substFvarsBy_app, LExpr.substFvarsBy_ite, LExpr.substFvarsBy_eq, hl, LExpr.freeVars_replaceMetadata1] using hp
  | abs m n ty' b ih =>
    simp only [LExpr.substFvarsBy_abs, LExpr.freeVars_abs] at hx ⊢
    exact ih hx
  | quant m k n ty' tr b ihtr ihb =>
    simp only [LExpr.substFvarsBy_quant, LExpr.freeVars_quant, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact ⟨fun hl => .inl ((ihtr hx).1 hl), fun r hl p hp => .inl ((ihtr hx).2 r hl p hp)⟩
    · exact ⟨fun hl => .inr ((ihb hx).1 hl), fun r hl p hp => .inr ((ihb hx).2 r hl p hp)⟩
  | app m f a ihf iha =>
    simp only [LExpr.substFvarsBy_app, LExpr.freeVars_app, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact ⟨fun hl => .inl ((ihf hx).1 hl), fun r hl p hp => .inl ((ihf hx).2 r hl p hp)⟩
    · exact ⟨fun hl => .inr ((iha hx).1 hl), fun r hl p hp => .inr ((iha hx).2 r hl p hp)⟩
  | ite m c t e ihc iht ihe =>
    simp only [LExpr.substFvarsBy_ite, LExpr.freeVars_ite, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact ⟨fun hl => .inl (.inl ((ihc hx).1 hl)),
        fun r hl p hp => .inl (.inl ((ihc hx).2 r hl p hp))⟩
    · exact ⟨fun hl => .inl (.inr ((iht hx).1 hl)),
        fun r hl p hp => .inl (.inr ((iht hx).2 r hl p hp))⟩
    · exact ⟨fun hl => .inr ((ihe hx).1 hl), fun r hl p hp => .inr ((ihe hx).2 r hl p hp)⟩
  | eq m a b iha ihb =>
    simp only [LExpr.substFvarsBy_eq, LExpr.freeVars_eq, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact ⟨fun hl => .inl ((iha hx).1 hl), fun r hl p hp => .inl ((iha hx).2 r hl p hp)⟩
    · exact ⟨fun hl => .inr ((ihb hx).1 hl), fun r hl p hp => .inr ((ihb hx).2 r hl p hp)⟩

end Subst

section EvalSubst

variable [DecidableEq T.IDMeta]

/-- **Substitution law.**  Substituting, for free variables of `e`, variables that hold the
same values or Boolean literals equal to their values, preserves evaluation, when the
remaining free variables have the same values. -/
theorem LExpr.denoteEval_substFvarsBy {M : ModeledFactory T} {σ σ' : ValStore T}
    (look : Identifier T.IDMeta → Option (LExprM T)) (e : LExprM T)
    (hlook : ∀ x ty r, (x, ty) ∈ e.freeVars → look x = some r →
      (∃ m y tyo, r = .read m y tyo ∧ σ' y = σ x) ∨
      (∃ m b, r = .const m (.boolConst b) ∧ σ x = some (SemValue.ofBool M.model.tcInterp b)))
    (hrest : ∀ x ty, (x, ty) ∈ e.freeVars → look x = none → σ' x = σ x) :
    (e.substFvarsBy look).denoteEval M σ' = e.denoteEval M σ := by
  have hdef : σ'.Defines M.model.tcInterp (e.substFvarsBy look) ↔ σ.Defines M.model.tcInterp e := by
    simp only [ValStore.Defines, getVars_eq_freeVars_idents, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, forall_exists_index]
    constructor
    · intro hd x ty hx
      cases hl : look x with
      | none =>
        rw [← hrest x ty hx hl]
        exact hd x ty ((LExpr.mem_freeVars_substFvarsBy_of hx).1 hl)
      | some r =>
        rcases hlook x ty r hx hl with ⟨m, y, tyo, rfl, hy⟩ | ⟨m, b, rfl, hb⟩
        · rw [← hy]
          exact hd y tyo ((LExpr.mem_freeVars_substFvarsBy_of hx).2 _ hl _
            (by simp))
        · exact ⟨_, hb, rfl⟩
    · intro hd x ty hx
      rcases LExpr.mem_freeVars_substFvarsBy hx with ⟨hx', hl⟩ | ⟨y, tyy, r, hy, hl, hr⟩
      · rw [hrest x ty hx' hl]; exact hd x ty hx'
      · rcases hlook y tyy r hy hl with ⟨m, z, tyo, rfl, hz⟩ | ⟨m, b, rfl, -⟩
        · simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          rw [hz]; exact hd y tyy hy
        · simp [LExpr.freeVars_const] at hr
  apply Option.ext
  intro v
  rw [LExpr.denoteEval_eq_some_iff, LExpr.denoteEval_eq_some_iff, hdef]
  apply and_congr_right
  intro hd
  -- The annotated substitution result is the substitution into the annotated expression.
  let look' : Identifier T.IDMeta → Option (LExprM T) :=
    fun x => (look x).map (·.annotateFvars σ'.ann)
  have hann :
      (e.substFvarsBy look).annotateFvars σ'.ann = (e.annotateFvars σ.ann).substFvarsBy look' :=
    LExpr.annotateFvars_substFvarsBy look σ.ann σ'.ann e fun x ty hx hl => by
      simp [ValStore.ann, hrest x ty hx hl]
  -- Every free variable of `e` is bound in `σ`.
  have hbound : ∀ x ty, (x, ty) ∈ e.freeVars → ∃ w, σ x = some w ∧ w.tc = M.model.tcInterp :=
    fun x ty hx => hd x (LExpr.mem_getVars_of_mem_freeVars hx)
  -- What substituted occurrences in the annotated expression look like.
  have hocc : ∀ x tyo r', (x, tyo) ∈ (e.annotateFvars σ.ann).freeVars → look' x = some r' →
      ∃ w, σ x = some w ∧ w.tc = M.model.tcInterp ∧ tyo = some w.sort.toMonoTy ∧
        ((∃ m y, r' = .read m y (some w.sort.toMonoTy) ∧ σ' y = σ x) ∨
          ∃ m b, r' = .const m (.boolConst b) ∧ w = SemValue.ofBool M.model.tcInterp b) := by
    intro x tyo r' hx hl
    obtain ⟨⟨ty', hx'⟩, hann'⟩ := LExpr.mem_freeVars_annotateFvars hx
    obtain ⟨w, hw, hwtc⟩ := hbound x ty' hx'
    have htyo : tyo = some w.sort.toMonoTy := hann' _ (by simp [ValStore.ann, hw])
    simp only [look', Option.map_eq_some_iff] at hl
    obtain ⟨r, hl, rfl⟩ := hl
    refine ⟨w, hw, hwtc, htyo, ?_⟩
    rcases hlook x ty' r hx' hl with ⟨m, y, tyo', rfl, hy⟩ | ⟨m, b, rfl, hb⟩
    · refine .inl ⟨m, y, ?_, hy⟩
      simp [ValStore.ann, hy, hw]
    · rw [hw] at hb
      eqs; exact .inr ⟨m, b, rfl, Option.some.inj hb⟩
  have htc : ∀ x tyo r', (x, tyo) ∈ (e.annotateFvars σ.ann).freeVars → look' x = some r' →
      ∀ Δ', LExpr.typeCheck Δ' r' = tyo := by
    intro x tyo r' hx hl Δ'
    obtain ⟨w, -, -, rfl, (⟨m, y, rfl, -⟩ | ⟨m, b, rfl, rfl⟩)⟩ := hocc x tyo r' hx hl <;>
      first | (simp; done) | (simp only [typeCheck_const, Option.ite_none_right_eq_some, Option.some.injEq]; exact ⟨rfl, rfl⟩)
  have htyeq : LExpr.typeCheck [] ((e.substFvarsBy look).annotateFvars σ'.ann) =
      LExpr.typeCheck [] (e.annotateFvars σ.ann) := by
    rw [hann]; exact LExpr.typeCheck_substFvarsBy look' _ [] htc
  letI := M.model.allInhabited
  have hden : ∀ x ty r', (x, some ty) ∈ (e.annotateFvars σ.ann).freeVars → look' x = some r' →
      ∀ Δ' (bv' : BVarVal M.model.tcInterp M.tyVarVal Δ') (hr : r'.HasTypeA Δ' ty),
        LExpr.denote M.model.tcInterp M.model.opInterp (σ'.fvarVal M.model.tcInterp) M.tyVarVal
          bv' r' ty hr = σ.fvarVal M.model.tcInterp x (ty.substTyVars M.tyVarVal) := by
    intro x ty r' hx hl Δ' bv' hr
    obtain ⟨w, hw, hwtc, hty, hr'⟩ := hocc x _ r' hx hl
    simp only [Option.some.injEq] at hty
    subst hty
    rcases hr' with ⟨m, y, rfl, hy⟩ | ⟨m, b, rfl, rfl⟩
    · rw [denote_fvar]
      simp [ValStore.fvarVal, hy]
    · have : LExpr.denote M.model.tcInterp M.model.opInterp (σ'.fvarVal M.model.tcInterp)
          M.tyVarVal bv' (.const m (.boolConst b))
              (SemValue.ofBool M.model.tcInterp b).sort.toMonoTy
          hr = b := denote_boolConst _ _ _ _ bv' hr
      rw [this]
      show b = ((σ x).bind (·.read M.model.tcInterp LSort.bool)).getD default
      rw [hw, Option.bind_some, SemValue.read_ofBool]
      rfl
  have hfv : ∀ x ty, (x, some ty) ∈ (e.annotateFvars σ.ann).freeVars → look' x = none →
      σ'.fvarVal M.model.tcInterp x (ty.substTyVars M.tyVarVal) =
        σ.fvarVal M.model.tcInterp x (ty.substTyVars M.tyVarVal) := by
    intro x ty hx hl
    obtain ⟨⟨ty', hx'⟩, -⟩ := LExpr.mem_freeVars_annotateFvars hx
    simp only [look', Option.map_eq_none_iff] at hl
    simp [ValStore.fvarVal, hrest x ty' hx' hl]
  constructor
  · rintro ⟨τ, hτ, hg, rfl⟩
    have hτ' : (e.annotateFvars σ.ann).HasTypeA [] τ := LExpr.typeCheck_to_HasTypeA
      (htyeq ▸ LExpr.HasTypeA_to_typeCheck hτ)
    refine ⟨τ, hτ', hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    refine eq_of_heq ((denote_heq_of_eq hann hτ (LExpr.HasTypeA_substFvarsBy htc hτ')).trans ?_)
    exact heq_of_eq (denote_substFvarsBy look' .nil htc hden hfv hτ' _)
  · rintro ⟨τ, hτ, hg, rfl⟩
    have hτ' : ((e.substFvarsBy look).annotateFvars σ'.ann).HasTypeA [] τ :=
      LExpr.typeCheck_to_HasTypeA (htyeq.symm ▸ LExpr.HasTypeA_to_typeCheck hτ)
    refine ⟨τ, hτ', hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    symm
    refine eq_of_heq ((denote_heq_of_eq hann hτ' (LExpr.HasTypeA_substFvarsBy htc hτ)).trans ?_)
    exact heq_of_eq (denote_substFvarsBy look' .nil htc hden hfv hτ _)

/-- **Substituting expressions that evaluate to the values of the variables they replace.**
    Substituting, for free variables of `e`, expressions that evaluate in `σ'` to the values
    the variables have in `σ`, preserves evaluation, when the remaining free variables have the
    same values. -/
theorem LExpr.denoteEval_substFvarsBy_eval {M : ModeledFactory T} {σ σ' : ValStore T}
    (look : Identifier T.IDMeta → Option (LExprM T)) (e : LExprM T)
    (hlook : ∀ x ty r, (x, ty) ∈ e.freeVars → look x = some r →
      ∃ w, σ x = some w ∧ r.denoteEval M σ' = some w)
    (hrest : ∀ x ty, (x, ty) ∈ e.freeVars → look x = none → σ' x = σ x) :
    (e.substFvarsBy look).denoteEval M σ' = e.denoteEval M σ := by
  have hdef : σ'.Defines M.model.tcInterp (e.substFvarsBy look) ↔ σ.Defines M.model.tcInterp e := by
    simp only [ValStore.Defines, getVars_eq_freeVars_idents, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, forall_exists_index]
    constructor
    · intro hd x ty hx
      cases hl : look x with
      | none =>
        rw [← hrest x ty hx hl]
        exact hd x ty ((LExpr.mem_freeVars_substFvarsBy_of hx).1 hl)
      | some r =>
        obtain ⟨w, hw, hr⟩ := hlook x ty r hx hl
        exact ⟨w, hw, LExpr.denoteEval_tc hr⟩
    · intro hd x ty hx
      rcases LExpr.mem_freeVars_substFvarsBy hx with ⟨hx', hl⟩ | ⟨y, tyy, r, hy, hl, hr⟩
      · rw [hrest x ty hx' hl]; exact hd x ty hx'
      · obtain ⟨w, -, hrv⟩ := hlook y tyy r hy hl
        exact LExpr.denoteEval_defines hrv x (LExpr.mem_getVars_of_mem_freeVars hr)
  apply Option.ext
  intro v
  rw [LExpr.denoteEval_eq_some_iff, LExpr.denoteEval_eq_some_iff, hdef]
  apply and_congr_right
  intro hd
  let look' : Identifier T.IDMeta → Option (LExprM T) :=
    fun x => (look x).map (·.annotateFvars σ'.ann)
  have hann :
      (e.substFvarsBy look).annotateFvars σ'.ann = (e.annotateFvars σ.ann).substFvarsBy look' :=
    LExpr.annotateFvars_substFvarsBy look σ.ann σ'.ann e fun x ty hx hl => by
      simp [ValStore.ann, hrest x ty hx hl]
  -- A substituted occurrence: its annotation is the sort of its value, and the annotated
  -- replacement has that type and denotes that value.
  have hocc : ∀ x tyo r', (x, tyo) ∈ (e.annotateFvars σ.ann).freeVars → look' x = some r' →
      ∃ τ, ∃ h : r'.HasTypeA [] τ, τ.IsGround ∧ tyo = some τ ∧
        σ x = some ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
          letI := M.model.allInhabited
          LExpr.denote M.model.tcInterp M.model.opInterp (σ'.fvarVal M.model.tcInterp)
            M.tyVarVal .nil r' τ h⟩ := by
    intro x tyo r' hx hl
    obtain ⟨⟨ty', hx'⟩, hann'⟩ := LExpr.mem_freeVars_annotateFvars hx
    simp only [look', Option.map_eq_some_iff] at hl
    obtain ⟨r, hl, rfl⟩ := hl
    obtain ⟨w, hw, hrv⟩ := hlook x ty' r hx' hl
    obtain ⟨-, τ, h, hg, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hrv
    refine ⟨τ, h, hg, ?_, hw⟩
    have := hann' (LExpr.denoteEvalResult M σ' r τ h).sort.toMonoTy (by simp [ValStore.ann, hw])
    rw [this]
    simp only [LExpr.denoteEvalResult, LocState.ann_valStore, LocState.valuation_valStore]
    rw [LMonoTy.IsGround.substTyVars_eq hg M.tyVarVal refTyVarVal, hg]
  have htc : ∀ x tyo r', (x, tyo) ∈ (e.annotateFvars σ.ann).freeVars → look' x = some r' →
      ∀ Δ', LExpr.typeCheck Δ' r' = tyo := by
    intro x tyo r' hx hl Δ'
    obtain ⟨τ, h, -, rfl, -⟩ := hocc x tyo r' hx hl
    rw [typeCheck_of_lcAt (HasTypeA_nil_lcAt h)]
    exact LExpr.HasTypeA_to_typeCheck h
  have htyeq : LExpr.typeCheck [] ((e.substFvarsBy look).annotateFvars σ'.ann) =
      LExpr.typeCheck [] (e.annotateFvars σ.ann) := by
    rw [hann]; exact LExpr.typeCheck_substFvarsBy look' _ [] htc
  letI := M.model.allInhabited
  have hden : ∀ x ty r', (x, some ty) ∈ (e.annotateFvars σ.ann).freeVars → look' x = some r' →
      ∀ Δ' (bv' : BVarVal M.model.tcInterp M.tyVarVal Δ') (hr : r'.HasTypeA Δ' ty),
        LExpr.denote M.model.tcInterp M.model.opInterp (σ'.fvarVal M.model.tcInterp) M.tyVarVal
          bv' r' ty hr = σ.fvarVal M.model.tcInterp x (ty.substTyVars M.tyVarVal) := by
    intro x ty r' hx hl Δ' bv' hr
    obtain ⟨τ, h, -, hty, hw⟩ := hocc x _ r' hx hl
    simp only [Option.some.injEq] at hty
    subst hty
    rw [denote_irrel_of_lcAt M.model.tcInterp M.model.opInterp (σ'.fvarVal M.model.tcInterp)
      M.tyVarVal (HasTypeA_nil_lcAt h) hr h bv' .nil]
    simp only [ValStore.fvarVal, hw, Option.bind_some]
    rw [SemValue.read_self]
    rfl
  have hfv : ∀ x ty, (x, some ty) ∈ (e.annotateFvars σ.ann).freeVars → look' x = none →
      σ'.fvarVal M.model.tcInterp x (ty.substTyVars M.tyVarVal) =
        σ.fvarVal M.model.tcInterp x (ty.substTyVars M.tyVarVal) := by
    intro x ty hx hl
    obtain ⟨⟨ty', hx'⟩, -⟩ := LExpr.mem_freeVars_annotateFvars hx
    simp only [look', Option.map_eq_none_iff] at hl
    simp [ValStore.fvarVal, hrest x ty' hx' hl]
  constructor
  · rintro ⟨τ, hτ, hg, rfl⟩
    have hτ' : (e.annotateFvars σ.ann).HasTypeA [] τ := LExpr.typeCheck_to_HasTypeA
      (htyeq ▸ LExpr.HasTypeA_to_typeCheck hτ)
    refine ⟨τ, hτ', hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    refine eq_of_heq ((denote_heq_of_eq hann hτ (LExpr.HasTypeA_substFvarsBy htc hτ')).trans ?_)
    exact heq_of_eq (denote_substFvarsBy look' .nil htc hden hfv hτ' _)
  · rintro ⟨τ, hτ, hg, rfl⟩
    have hτ' : ((e.substFvarsBy look).annotateFvars σ'.ann).HasTypeA [] τ :=
      LExpr.typeCheck_to_HasTypeA (htyeq.symm ▸ LExpr.HasTypeA_to_typeCheck hτ)
    refine ⟨τ, hτ', hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    congr 1
    symm
    refine eq_of_heq ((denote_heq_of_eq hann hτ' (LExpr.HasTypeA_substFvarsBy htc hτ)).trans ?_)
    exact heq_of_eq (denote_substFvarsBy look' .nil htc hden hfv hτ _)

omit [DecidableEq T.IDMeta] in
/-- Annotating with the sorts of a store commutes with a type substitution. -/
theorem LExpr.annotateFvars_applyTypeSubst (S : Subst) (σ : ValStore T) (e : LExprM T) :
    (e.applyTypeSubst S).annotateFvars σ.ann = (e.annotateFvars σ.ann).applyTypeSubst S := by
  rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType,
    LExpr.applyTypeSubst_eq_replaceUserProvidedType]
  refine LExpr.annotateFvars_replaceUserProvidedType _ _ (fun x t hx => ?_) e
  simp only [ValStore.ann, Option.map_eq_some_iff] at hx
  obtain ⟨v, -, rfl⟩ := hx
  exact LSort.subst_toMonoTy S _

/-- **A type substitution keeps values** when the model reads each type variable it replaces
    as the sort of its replacement: an expression that evaluates keeps its value after the
    substitution. -/
theorem LExpr.denoteEval_applyTypeSubst {S : Subst} {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {v : SemValue}
    (hvt : ∀ a t, S.find? a = some t → LMonoTy.substTyVars M.tyVarVal t = M.tyVarVal a)
    (h : e.denoteEval M σ = some v) : (e.applyTypeSubst S).denoteEval M σ = some v := by
  obtain ⟨hd, τ, hτ, hg, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp h
  have hsub : LExpr.HasTypeA [] ((e.annotateFvars σ.ann).applyTypeSubst S)
      (LMonoTy.subst S τ) := by
    simpa using applyTypeSubst_typeCheck S hτ
  have hτ' : ((e.applyTypeSubst S).annotateFvars σ.ann).HasTypeA [] τ := by
    rw [LExpr.annotateFvars_applyTypeSubst, ← hg.subst_eq S]; exact hsub
  refine LExpr.denoteEval_eq_some_iff.mpr ⟨?_, τ, hτ', hg, ?_⟩
  · intro x hx
    rw [Lambda.getVars_applyTypeSubst] at hx
    exact hd x hx
  · have hvt' : M.tyVarVal = fun x => match S.find? x with
        | some t => LMonoTy.substTyVars M.tyVarVal t | none => M.tyVarVal x := by
      funext x
      split
      · rename_i t ht; exact (hvt x t ht).symm
      · rfl
    have h_td : TyDenote M.model.tcInterp M.tyVarVal (LMonoTy.subst S τ) =
        TyDenote M.model.tcInterp M.tyVarVal τ := by rw [hg.subst_eq]
    letI := M.model.allInhabited
    have hden := denote_applyTypeSubst M.model.tcInterp M.model.opInterp
      (σ.fvarVal M.model.tcInterp) hvt' hτ hsub h_td
    unfold LExpr.denoteEvalResult
    refine SemValue.mk_eq_mk rfl (HEq.symm ?_)
    refine (denote_heq_congr (LExpr.annotateFvars_applyTypeSubst S σ e) (hg.subst_eq S).symm
      hτ' hsub).trans ?_
    rw [LocState.valuation_valStore, hden]
    exact cast_heq _ _

end EvalSubst

/-! ### Compound expressions -/

section Compound

variable [DecidableEq T.IDMeta]

local macro "danP " h:term:max : term => `(denote_eq_of_eq (by simp only [LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_read_identifier, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq] <;> rfl) (eqa $h) $h)

local macro "danA " h:term:max : term => `(denote_eq_of_eq (by simp only [LExpr.annotateFvars_const, LExpr.annotateFvars_op, LExpr.annotateFvars_bvar, LExpr.annotateFvars_read_identifier, LExpr.annotateFvars_abs, LExpr.annotateFvars_quant, LExpr.annotateFvars_app, LExpr.annotateFvars_ite, LExpr.annotateFvars_eq] <;> rfl) $h (eqa $h))

/-- A well-typed annotation at a ground type in a store binding every free variable
evaluates to its denotation. -/
theorem LExpr.denoteEval_of_hasTypeA {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {τ : LMonoTy} (hd : σ.Defines M.model.tcInterp e)
    (h : (e.annotateFvars σ.ann).HasTypeA [] τ) (hg : τ.IsGround) :
    e.denoteEval M σ = some (e.denoteEvalResult M σ τ h) :=
  LExpr.denoteEval_eq_some_iff.mpr ⟨hd, τ, h, hg, rfl⟩

/-- A store that binds every free variable of `e` binds those of an expression whose free
variables are among them. -/
theorem ValStore.Defines.mono {σ : ValStore T} {tc : TyConstrInterp} {e e' : LExprM T}
    (hd : σ.Defines tc e) (h : ∀ x ty, (x, ty) ∈ e'.freeVars → ∃ ty', (x, ty') ∈ e.freeVars) :
    σ.Defines tc e' := by
  intro x hx
  simp only [getVars_eq_freeVars_idents, List.mem_map] at hx
  obtain ⟨⟨x', ty⟩, hx, rfl⟩ := hx
  obtain ⟨ty', hx'⟩ := h x' ty hx
  exact hd x' (LExpr.mem_getVars_of_mem_freeVars hx')

/-- A ground type is determined by its sort. -/
theorem LMonoTy.IsGround.eq_of_substTyVars_eq {τ₁ τ₂ : LMonoTy} {ρ : TyVarVal}
    (h₁ : τ₁.IsGround) (h₂ : τ₂.IsGround) (h : τ₁.substTyVars ρ = τ₂.substTyVars ρ) :
    τ₁ = τ₂ := by
  rw [← h₁, ← h₂, h₁.substTyVars_eq refTyVarVal ρ, h₂.substTyVars_eq refTyVarVal ρ, h]

/-- **Conditional law.**  A conditional evaluates exactly when its condition evaluates
to a Boolean and both branches evaluate to values of the same sort; it yields the
selected branch's value. -/
theorem LExpr.denoteEval_ite_iff {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {c t e : LExprM T} {v : SemValue} :
    (LExpr.ite m c t e).denoteEval M σ = some v ↔
      ∃ b vt ve, c.denoteEval M σ = some (SemValue.ofBool M.model.tcInterp b) ∧
        t.denoteEval M σ = some vt ∧ e.denoteEval M σ = some ve ∧ vt.sort = ve.sort ∧
        v = if b then vt else ve := by
  letI := M.model.allInhabited
  have hsub : ∀ {d : LExprM T}, (∀ x ty, (x, ty) ∈ d.freeVars →
      (x, ty) ∈ (LExpr.ite m c t e : LExprM T).freeVars) →
      σ.Defines M.model.tcInterp (LExpr.ite m c t e) → σ.Defines M.model.tcInterp d :=
    fun hd' hd => hd.mono fun x ty hx => ⟨ty, hd' x ty hx⟩
  constructor
  · intro h
    obtain ⟨hd, τ, hτ, hg, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp h
    obtain ⟨hc, ht, he⟩ := HasTypeA.ite_inv (eqa hτ)
    have hdc := hsub (d := c) (fun x ty hx => by simp [LExpr.freeVars_ite, hx]) hd
    have hdt := hsub (d := t) (fun x ty hx => by simp [LExpr.freeVars_ite, hx]) hd
    have hde := hsub (d := e) (fun x ty hx => by simp [LExpr.freeVars_ite, hx]) hd
    refine ⟨LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil _ .bool hc, _, _, LExpr.denoteEval_of_hasTypeA hdc hc rfl,
      LExpr.denoteEval_of_hasTypeA hdt ht hg, LExpr.denoteEval_of_hasTypeA hde he hg, rfl, ?_⟩
    have hden := denote_Denotes M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (c.annotateFvars σ.ann) .bool hc
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    rw [danA hτ]
    cases hb : (LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil _ .bool hc : Bool)
    · rw [hb] at hden
      have hdenIte := Denotes_denote (Denotes.ite_false (h := eqa hτ) .nil hden
        (denote_Denotes _ _ _ _ .nil _ _ he))
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (SemValue.mk M.model.tcInterp _) hdenIte.symm
    · rw [hb] at hden
      have hdenIte := Denotes_denote (Denotes.ite_true (h := eqa hτ) .nil hden
        (denote_Denotes _ _ _ _ .nil _ _ ht))
      simp only [↓reduceIte]
      exact congrArg (SemValue.mk M.model.tcInterp _) hdenIte.symm
  · rintro ⟨b, vt, ve, hc, ht, he, hs, rfl⟩
    obtain ⟨hdc, τc, hτc, hgc, hvc⟩ := LExpr.denoteEval_eq_some_iff.mp hc
    obtain ⟨hdt, τt, hτt, hgt, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp ht
    obtain ⟨hde, τe, hτe, hge, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp he
    have hτcb : τc = .bool := by
      have : τc.substTyVars M.tyVarVal = LSort.bool := by
        have := congrArg SemValue.sort hvc
        exact this.symm
      exact hgc.eq_of_substTyVars_eq rfl this
    subst hτcb
    have hτte : τt = τe := hgt.eq_of_substTyVars_eq hge hs
    subst hτte
    have hτ : ((LExpr.ite m c t e : LExprM T).annotateFvars σ.ann).HasTypeA [] τt := by
      eqs; exact .ite hτc hτt hτe
    have hd : σ.Defines M.model.tcInterp (LExpr.ite m c t e) := by
      intro x hx
      simp only [getVars_eq_freeVars_idents, LExpr.freeVars_ite, List.map_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hdc x (by rwa [getVars_eq_freeVars_idents])
      · exact hdt x (by rwa [getVars_eq_freeVars_idents])
      · exact hde x (by rwa [getVars_eq_freeVars_idents])
    rw [LExpr.denoteEval_of_hasTypeA hd hτ hgt]
    have hbv : (LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil _ .bool hτc : Bool) = b := by
      unfold LExpr.denoteEvalResult SemValue.ofBool at hvc
      try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvc
      obtain ⟨-, -, hv⟩ := SemValue.mk.inj hvc
      exact (eq_of_heq hv).symm
    have hden := denote_Denotes M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (c.annotateFvars σ.ann) .bool hτc
    rw [hbv] at hden
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    rw [danA hτ]
    cases b
    · have hdenIte := Denotes_denote (Denotes.ite_false (h := (eqa hτ)) .nil hden
        (denote_Denotes _ _ _ _ .nil _ _ hτe))
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun x => some (SemValue.mk M.model.tcInterp _ x)) hdenIte.symm
    · have hdenIte := Denotes_denote (Denotes.ite_true (h := (eqa hτ)) .nil hden
        (denote_Denotes _ _ _ _ .nil _ _ hτt))
      simp only [↓reduceIte]
      exact congrArg (fun x => some (SemValue.mk M.model.tcInterp _ x)) hdenIte.symm

/-- An expression evaluates to the element `w` of a ground type `τ`'s sort exactly when its
annotation is well-typed at `τ` and denotes `w`. -/
theorem LExpr.denoteEval_eq_mk_iff {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {τ : LMonoTy} (hg : τ.IsGround)
    {w : SortDenote M.model.tcInterp (τ.substTyVars M.tyVarVal)} :
    e.denoteEval M σ = some ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal, w⟩ ↔
      σ.Defines M.model.tcInterp e ∧ ∃ h : (e.annotateFvars σ.ann).HasTypeA [] τ,
        (letI := M.model.allInhabited
         LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
          M.tyVarVal .nil _ τ h) = w := by
  rw [LExpr.denoteEval_eq_some_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨τ', hτ', hg', hv⟩
    unfold LExpr.denoteEvalResult at hv
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hv
    obtain ⟨-, hs, hv⟩ := SemValue.mk.inj hv
    obtain rfl : τ' = τ := hg'.eq_of_substTyVars_eq hg hs.symm
    exact ⟨hτ', (eq_of_heq hv).symm⟩
  · rintro ⟨h, hw⟩
    refine ⟨τ, h, hg, ?_⟩
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    rw [← hw]

/-- An expression evaluates to a Boolean exactly when its annotation is well-typed at
`bool` and denotes that Boolean. -/
theorem LExpr.denoteEval_eq_ofBool_iff {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {b : Bool} :
    e.denoteEval M σ = some (SemValue.ofBool M.model.tcInterp b) ↔
      σ.Defines M.model.tcInterp e ∧ ∃ h : (e.annotateFvars σ.ann).HasTypeA [] .bool,
        (letI := M.model.allInhabited
         LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
          M.tyVarVal .nil _ .bool h : Bool) = b :=
  LExpr.denoteEval_eq_mk_iff (τ := .bool) rfl

/-- **Unary Boolean operator law.**  An operator annotated `bool → bool` applied to a
Boolean-valued argument evaluates to the operator's interpretation at the argument. -/
theorem LExpr.denoteEval_app_op_bool_iff {M : ModeledFactory T} {σ : ValStore T}
    {m m' : T.Metadata} {o : Identifier T.IDMeta} {e : LExprM T} {b' : Bool} :
    (LExpr.app m (.op m' o (some (LMonoTy.arrow .bool .bool))) e).denoteEval M σ =
        some (SemValue.ofBool M.model.tcInterp b') ↔
      ∃ b, e.denoteEval M σ = some (SemValue.ofBool M.model.tcInterp b) ∧
        b' = (M.model.opInterp o.name (LSort.mkArrow .bool [.bool]) : Bool → Bool) b := by
  letI := M.model.allInhabited
  have hdef : σ.Defines M.model.tcInterp
      (LExpr.app m (.op m' o (some (LMonoTy.arrow .bool .bool))) e) ↔
      σ.Defines M.model.tcInterp e := by
    simp [ValStore.Defines, getVars_eq_freeVars_idents]
  rw [LExpr.denoteEval_eq_ofBool_iff, hdef]
  constructor
  · rintro ⟨hd, h, hb⟩
    obtain ⟨aty, hfn, harg⟩ := HasTypeA.app_inv (eqa h)
    have : aty = .bool := by
      have := HasTypeA.op_inv hfn
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at this
      exact this
    subst this
    refine ⟨_, LExpr.denoteEval_eq_ofBool_iff.mpr ⟨hd, harg, rfl⟩, ?_⟩
    rw [← hb, danA h]
    exact (Denotes_denote (Denotes.app (h := eqa h) .nil (Denotes.op (h := hfn) .nil)
      (denote_Denotes M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil _ _ harg))).symm
  · rintro ⟨b, he, rfl⟩
    obtain ⟨hd, harg, hb⟩ := LExpr.denoteEval_eq_ofBool_iff.mp he
    have h : ((LExpr.app m (.op m' o (some (LMonoTy.arrow .bool .bool))) e).annotateFvars
        σ.ann).HasTypeA [] .bool := by eqs; exact .app .op harg
    refine ⟨hd, h, ?_⟩
    have hden := denote_Denotes M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil _ _ harg
    have hdenApp := Denotes_denote (Denotes.app (h := (eqa h)) .nil (Denotes.op (h := .op) .nil) hden)
    rw [← hb, danA h]
    exact hdenApp.symm

/-- **Binary operator law.**  An operator annotated `a → b → c`, at ground types, applied to
arguments of sorts `a` and `b` evaluates to a value of sort `c`. -/
theorem LExpr.denoteEval_app2_op {M : ModeledFactory T} {σ : ValStore T}
    {m m' m'' : T.Metadata} {o : Identifier T.IDMeta} {x y : LExprM T} {a b c : LMonoTy}
    {vx vy : SemValue} (hga : a.IsGround) (hgb : b.IsGround) (hgc : c.IsGround)
    (hx : x.denoteEval M σ = some vx) (hxs : vx.sort = a.substTyVars M.tyVarVal)
    (hy : y.denoteEval M σ = some vy) (hys : vy.sort = b.substTyVars M.tyVarVal) :
    ∃ v, (LExpr.app m (.app m' (.op m'' o (some (LMonoTy.arrow a (LMonoTy.arrow b c)))) x)
        y).denoteEval
        M σ = some v ∧ v.sort = c.substTyVars M.tyVarVal := by
  obtain ⟨hdx, τx, hτx, hgx, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hx
  obtain ⟨hdy, τy, hτy, hgy, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hy
  have hτxa : τx = a := hgx.eq_of_substTyVars_eq hga hxs
  have hτyb : τy = b := hgy.eq_of_substTyVars_eq hgb hys
  subst hτxa hτyb
  have h : ((LExpr.app m (.app m' (.op m'' o (some (LMonoTy.arrow τx (LMonoTy.arrow τy c)))) x)
      y).annotateFvars
      σ.ann).HasTypeA [] c := by eqs; exact .app (.app .op hτx) hτy
  have hd : σ.Defines M.model.tcInterp
      (LExpr.app m (.app m' (.op m'' o (some (LMonoTy.arrow τx (LMonoTy.arrow τy c)))) x) y) := by
    intro z hz
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars, List.nil_append, List.map_append,
      List.mem_append] at hz
    rcases hz with hz | hz
    · exact hdx z (by rwa [getVars_eq_freeVars_idents])
    · exact hdy z (by rwa [getVars_eq_freeVars_idents])
  exact ⟨_, LExpr.denoteEval_of_hasTypeA hd h hgc, rfl⟩

/-- The type of a literal is ground. -/
theorem LConst.ty_isGround (c : LConst) : c.ty.IsGround := by
  cases h : c.wt
  · rw [LConst.ty_of_not_wt h]; rfl
  · rw [LConst.ty_of_wt h]; exact LSort.toMonoTy_isGround _

/-- A well-typed literal (`LConst.wt`, which holds of every primitive literal)
evaluates to its value. -/
theorem LExpr.denoteEval_const {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {c : LConst} (hc : c.wt = true := by rfl) :
    (LExpr.const m c : LExprM T).denoteEval M σ =
      some (SemValue.ofConst M.model.tcInterp M.model.opInterp c) := by
  rw [LExpr.denoteEval_eq_some_iff]
  have hc' : ((LExpr.const m c : LExprM T).annotateFvars σ.ann).HasTypeA [] c.ty := by
    eqs; exact .const hc
  refine ⟨fun y hy => by simp at hy, c.ty, hc',
    LConst.ty_isGround c, ?_⟩
  rw [LExpr.denoteEvalResult_core]
  apply SemValue.mk_eq_mk ((LConst.ty_isGround c).substTyVars_eq _ _)
  rw [danA hc']
  show HEq _ (LExpr.denote _ _ _ _ _ (.const m c) _ _)
  rw [denote_const]
  show HEq _ (denoteConst M.model.tcInterp M.model.opInterp M.tyVarVal c)
  have hs := congrArg (SortDenote M.model.tcInterp)
    ((LConst.ty_isGround c).substTyVars_eq M.tyVarVal refTyVarVal)
  exact (heq_of_eq (denoteConst_cast_vt _ _ _ _ c hs)).trans (cast_heq _ _)

/-- A literal that evaluates is well typed. -/
theorem LExpr.denoteEval_const_wt {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {c : LConst} {v : SemValue}
    (h : (LExpr.const m c : LExprM T).denoteEval M σ = some v) : c.wt = true := by
  obtain ⟨-, τ, hτ, -, -⟩ := LExpr.denoteEval_eq_some_iff.mp h
  eqs; exact HasTypeA.const_wt (eqa hτ)

/-- An integer literal evaluates to its value. -/
theorem LExpr.denoteEval_intConst {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {i : Int} :
    (LExpr.const m (.intConst i) : LExprM T).denoteEval M σ =
      some (SemValue.ofInt M.model.tcInterp i) :=
  LExpr.denoteEval_const

/-- **Equality law.**  An equality of two expressions evaluating to the same value
evaluates to `true`. -/
theorem LExpr.denoteEval_eq_true {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {a b : LExprM T} {v : SemValue}
    (ha : a.denoteEval M σ = some v) (hb : b.denoteEval M σ = some v) :
    (LExpr.eq m a b).denoteEval M σ = some (SemValue.ofBool M.model.tcInterp true) := by
  letI := M.model.allInhabited
  obtain ⟨hda, τa, hτa, hga, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp ha
  obtain ⟨hdb, τb, hτb, hgb, hvb⟩ := LExpr.denoteEval_eq_some_iff.mp hb
  have hτ : τb = τa :=
    hgb.eq_of_substTyVars_eq hga (congrArg SemValue.sort hvb).symm
  subst hτ
  have hden : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil (a.annotateFvars σ.ann) τb hτa =
      LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil (b.annotateFvars σ.ann) τb hτb := by
    unfold LExpr.denoteEvalResult at hvb
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvb
    exact eq_of_heq (SemValue.mk.inj hvb).2.2
  have hd : σ.Defines M.model.tcInterp (LExpr.eq m a b) := by
    intro x hx
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars_eq, List.map_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hda x (by rwa [getVars_eq_freeVars_idents])
    · exact hdb x (by rwa [getVars_eq_freeVars_idents])
  have h : ((LExpr.eq m a b : LExprM T).annotateFvars σ.ann).HasTypeA [] .bool := by
    eqs; exact .eq hτa hτb
  refine LExpr.denoteEval_eq_ofBool_iff.mpr ⟨hd, h, ?_⟩
  rw [danA h]
  exact denote_eq_true .nil hτa hτb (eqa h) hden

/-- **Disequality law.**  An equality of two expressions evaluating to distinct values of the
same sort evaluates to `false`. -/
theorem LExpr.denoteEval_eq_false {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {a b : LExprM T} {va vb : SemValue}
    (ha : a.denoteEval M σ = some va) (hb : b.denoteEval M σ = some vb)
    (hs : va.sort = vb.sort) (hne : va ≠ vb) :
    (LExpr.eq m a b).denoteEval M σ = some (SemValue.ofBool M.model.tcInterp false) := by
  letI := M.model.allInhabited
  obtain ⟨hda, τa, hτa, hga, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp ha
  obtain ⟨hdb, τb, hτb, hgb, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hb
  have hτ : τb = τa := hgb.eq_of_substTyVars_eq hga hs.symm
  subst hτ
  have hden : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil (a.annotateFvars σ.ann) τb hτa ≠
      LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
        M.tyVarVal .nil (b.annotateFvars σ.ann) τb hτb := by
    intro h
    apply hne
    unfold LExpr.denoteEvalResult
    try simp only [LocState.ann_valStore, LocState.valuation_valStore]
    rw [h]
  have hd : σ.Defines M.model.tcInterp (LExpr.eq m a b) := by
    intro x hx
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars_eq, List.map_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hda x (by rwa [getVars_eq_freeVars_idents])
    · exact hdb x (by rwa [getVars_eq_freeVars_idents])
  have h : ((LExpr.eq m a b : LExprM T).annotateFvars σ.ann).HasTypeA [] .bool := by
    eqs; exact .eq hτa hτb
  refine LExpr.denoteEval_eq_ofBool_iff.mpr ⟨hd, h, ?_⟩
  rw [danA h]
  exact denote_eq_false .nil hτa hτb (eqa h) hden

/-- An expression evaluates to the integer `i` exactly when its annotation is
well-typed at `int` and denotes `i`. -/
theorem LExpr.denoteEval_eq_ofInt_iff {M : ModeledFactory T} {σ : ValStore T}
    {e : LExprM T} {i : Int} :
    e.denoteEval M σ = some (SemValue.ofInt M.model.tcInterp i) ↔
      σ.Defines M.model.tcInterp e ∧ ∃ h : (e.annotateFvars σ.ann).HasTypeA [] .int,
        (letI := M.model.allInhabited
         LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
          M.tyVarVal .nil _ .int h : Int) = i :=
  LExpr.denoteEval_eq_mk_iff (τ := .int) rfl

/-- **Constant operator law.**  An operator annotated with a ground type `a` evaluates to the
operator's interpretation at `a`'s sort. -/
theorem LExpr.denoteEval_op_val {M : ModeledFactory T} {σ : ValStore T}
    {m : T.Metadata} {o : Identifier T.IDMeta} {a : LMonoTy} (ha : a.IsGround) :
    (LExpr.op m o (some a) : LExprM T).denoteEval M σ =
      some ⟨M.model.tcInterp, a.substTyVars M.tyVarVal,
        M.model.opInterp o.name (a.substTyVars M.tyVarVal)⟩ := by
  letI := M.model.allInhabited
  have h : ((LExpr.op m o (some a) : LExprM T).annotateFvars σ.ann).HasTypeA [] a := by
    eqs; exact .op
  have hd : σ.Defines M.model.tcInterp (LExpr.op m o (some a) : LExprM T) := fun y hy => by
    simp at hy
  rw [LExpr.denoteEval_of_hasTypeA hd h ha]
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  rw [danA h]
  unfold LExpr.denote
  rfl

/-- **Binary operator law.**  An operator annotated `a → b → c`, at ground types, applied
to arguments with values of sorts `a` and `b` evaluates to the operator's interpretation
at the two values. -/
theorem LExpr.denoteEval_app2_op_val {M : ModeledFactory T} {σ : ValStore T}
    {m m' m'' : T.Metadata} {o : Identifier T.IDMeta} {x y : LExprM T} {a b c : LMonoTy}
    (ha : a.IsGround) (hb : b.IsGround) (hc : c.IsGround)
    {va : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal)}
    {vb : SortDenote M.model.tcInterp (b.substTyVars M.tyVarVal)}
    (hx : x.denoteEval M σ = some ⟨M.model.tcInterp, a.substTyVars M.tyVarVal, va⟩)
    (hy : y.denoteEval M σ = some ⟨M.model.tcInterp, b.substTyVars M.tyVarVal, vb⟩) :
    (LExpr.app m (.app m' (.op m'' o (some (LMonoTy.arrow a (LMonoTy.arrow b c)))) x)
        y).denoteEval M σ =
      some ⟨M.model.tcInterp, c.substTyVars M.tyVarVal,
        (M.model.opInterp o.name
            ((LMonoTy.arrow a (LMonoTy.arrow b c)).substTyVars M.tyVarVal)
          : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (b.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (c.substTyVars M.tyVarVal)) va vb⟩ := by
  letI := M.model.allInhabited
  obtain ⟨hdx, τx, hτx, hgx, hvx⟩ := LExpr.denoteEval_eq_some_iff.mp hx
  obtain ⟨hdy, τy, hτy, hgy, hvy⟩ := LExpr.denoteEval_eq_some_iff.mp hy
  obtain rfl : τx = a := hgx.eq_of_substTyVars_eq ha (congrArg SemValue.sort hvx).symm
  obtain rfl : τy = b := hgy.eq_of_substTyVars_eq hb (congrArg SemValue.sort hvy).symm
  have hax : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (x.annotateFvars σ.ann) τx hτx = va := by
    unfold LExpr.denoteEvalResult at hvx
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvx
    exact (eq_of_heq (SemValue.mk.inj hvx).2.2).symm
  have hby : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (y.annotateFvars σ.ann) τy hτy = vb := by
    unfold LExpr.denoteEvalResult at hvy
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvy
    exact (eq_of_heq (SemValue.mk.inj hvy).2.2).symm
  have hop' : LExpr.HasTypeA [] (LExpr.op m'' o (some (LMonoTy.arrow τx (LMonoTy.arrow τy c))) :
      LExprM T) (.arrow τx (.arrow τy c)) := .op
  have happ' : LExpr.HasTypeA [] (LExpr.app m' (.op m'' o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy c)))) (x.annotateFvars σ.ann))
      (.arrow τy c) := .app hop' hτx
  have h' : LExpr.HasTypeA [] (LExpr.app m (.app m' (.op m'' o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy c)))) (x.annotateFvars σ.ann))
      (y.annotateFvars σ.ann)) c := .app happ' hτy
  have hd : σ.Defines M.model.tcInterp
      (LExpr.app m (.app m' (.op m'' o (some (LMonoTy.arrow τx (LMonoTy.arrow τy c)))) x) y) := by
    intro z hz
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars, List.nil_append, List.map_append,
      List.mem_append] at hz
    rcases hz with hz | hz
    · exact hdx z (by rwa [getVars_eq_freeVars_idents])
    · exact hdy z (by rwa [getVars_eq_freeVars_idents])
  rw [LExpr.denoteEval_of_hasTypeA hd (eqa h') hc]
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  congr 2
  refine (danP h').trans ?_
  rw [denote_app .nil happ' hτy h', denote_app .nil hop' hτx happ', denote_op, hax, hby]

/-- **Unary operator law.**  An operator annotated `a → c`, at ground types, applied to an
argument with a value of sort `a` evaluates to the operator's interpretation at that value. -/
theorem LExpr.denoteEval_app1_op_val {M : ModeledFactory T} {σ : ValStore T}
    {m m' : T.Metadata} {o : Identifier T.IDMeta} {x : LExprM T} {a c : LMonoTy}
    (ha : a.IsGround) (hc : c.IsGround)
    {va : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal)}
    (hx : x.denoteEval M σ = some ⟨M.model.tcInterp, a.substTyVars M.tyVarVal, va⟩) :
    (LExpr.app m (.op m' o (some (LMonoTy.arrow a c))) x).denoteEval M σ =
      some ⟨M.model.tcInterp, c.substTyVars M.tyVarVal,
        (M.model.opInterp o.name ((LMonoTy.arrow a c).substTyVars M.tyVarVal)
          : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (c.substTyVars M.tyVarVal)) va⟩ := by
  letI := M.model.allInhabited
  obtain ⟨hdx, τx, hτx, hgx, hvx⟩ := LExpr.denoteEval_eq_some_iff.mp hx
  obtain rfl : τx = a := hgx.eq_of_substTyVars_eq ha (congrArg SemValue.sort hvx).symm
  have hax : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (x.annotateFvars σ.ann) τx hτx = va := by
    unfold LExpr.denoteEvalResult at hvx
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvx
    exact (eq_of_heq (SemValue.mk.inj hvx).2.2).symm
  have hop' : LExpr.HasTypeA [] (LExpr.op m' o (some (LMonoTy.arrow τx c)) : LExprM T)
      (.arrow τx c) := .op
  have h' : LExpr.HasTypeA [] (LExpr.app m (.op m' o (some (LMonoTy.arrow τx c)))
      (x.annotateFvars σ.ann)) c := .app hop' hτx
  have hd : σ.Defines M.model.tcInterp
      (LExpr.app m (.op m' o (some (LMonoTy.arrow τx c))) x) := by
    intro z hz
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars_op, LExpr.freeVars_app, List.nil_append] at hz
    exact hdx z (by rwa [getVars_eq_freeVars_idents])
  rw [LExpr.denoteEval_of_hasTypeA hd (eqa h') hc]
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  congr 2
  refine (danP h').trans ?_
  rw [denote_app .nil hop' hτx h', denote_op, hax]

/-- **Ternary operator law.**  An operator annotated `a → b → c → d`, at ground types,
applied to arguments with values of sorts `a`, `b` and `c` evaluates to the operator's
interpretation at the three values. -/
theorem LExpr.denoteEval_app3_op_val {M : ModeledFactory T} {σ : ValStore T}
    {m m₁ m₂ m₃ : T.Metadata} {o : Identifier T.IDMeta} {x y z : LExprM T}
    {a b c d : LMonoTy}
    (ha : a.IsGround) (hb : b.IsGround) (hc : c.IsGround) (hd : d.IsGround)
    {va : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal)}
    {vb : SortDenote M.model.tcInterp (b.substTyVars M.tyVarVal)}
    {vc : SortDenote M.model.tcInterp (c.substTyVars M.tyVarVal)}
    (hx : x.denoteEval M σ = some ⟨M.model.tcInterp, a.substTyVars M.tyVarVal, va⟩)
    (hy : y.denoteEval M σ = some ⟨M.model.tcInterp, b.substTyVars M.tyVarVal, vb⟩)
    (hz : z.denoteEval M σ = some ⟨M.model.tcInterp, c.substTyVars M.tyVarVal, vc⟩) :
    (LExpr.app m (.app m₁ (.app m₂ (.op m₃ o
        (some (LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c d))))) x) y) z).denoteEval
        M σ =
      some ⟨M.model.tcInterp, d.substTyVars M.tyVarVal,
        (M.model.opInterp o.name
            ((LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c d))).substTyVars M.tyVarVal)
          : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (b.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (c.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (d.substTyVars M.tyVarVal)) va vb vc⟩ := by
  letI := M.model.allInhabited
  obtain ⟨hdx, τx, hτx, hgx, hvx⟩ := LExpr.denoteEval_eq_some_iff.mp hx
  obtain ⟨hdy, τy, hτy, hgy, hvy⟩ := LExpr.denoteEval_eq_some_iff.mp hy
  obtain ⟨hdz, τz, hτz, hgz, hvz⟩ := LExpr.denoteEval_eq_some_iff.mp hz
  obtain rfl : τx = a := hgx.eq_of_substTyVars_eq ha (congrArg SemValue.sort hvx).symm
  obtain rfl : τy = b := hgy.eq_of_substTyVars_eq hb (congrArg SemValue.sort hvy).symm
  obtain rfl : τz = c := hgz.eq_of_substTyVars_eq hc (congrArg SemValue.sort hvz).symm
  have hax : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (x.annotateFvars σ.ann) τx hτx = va := by
    unfold LExpr.denoteEvalResult at hvx
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvx
    exact (eq_of_heq (SemValue.mk.inj hvx).2.2).symm
  have hby : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (y.annotateFvars σ.ann) τy hτy = vb := by
    unfold LExpr.denoteEvalResult at hvy
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvy
    exact (eq_of_heq (SemValue.mk.inj hvy).2.2).symm
  have hcz : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (z.annotateFvars σ.ann) τz hτz = vc := by
    unfold LExpr.denoteEvalResult at hvz
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvz
    exact (eq_of_heq (SemValue.mk.inj hvz).2.2).symm
  have hop' : LExpr.HasTypeA [] (LExpr.op m₃ o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy (LMonoTy.arrow τz d)))) : LExprM T)
      (.arrow τx (.arrow τy (.arrow τz d))) := .op
  have happ1 : LExpr.HasTypeA [] (LExpr.app m₂ (.op m₃ o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy (LMonoTy.arrow τz d)))))
      (x.annotateFvars σ.ann)) (.arrow τy (.arrow τz d)) := .app hop' hτx
  have happ2 : LExpr.HasTypeA [] (LExpr.app m₁ (LExpr.app m₂ (.op m₃ o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy (LMonoTy.arrow τz d)))))
      (x.annotateFvars σ.ann)) (y.annotateFvars σ.ann)) (.arrow τz d) := .app happ1 hτy
  have h' : LExpr.HasTypeA [] (LExpr.app m (LExpr.app m₁ (LExpr.app m₂ (.op m₃ o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy (LMonoTy.arrow τz d)))))
      (x.annotateFvars σ.ann)) (y.annotateFvars σ.ann)) (z.annotateFvars σ.ann)) d :=
    .app happ2 hτz
  have hdef : σ.Defines M.model.tcInterp
      (LExpr.app m (.app m₁ (.app m₂ (.op m₃ o
        (some (LMonoTy.arrow τx (LMonoTy.arrow τy (LMonoTy.arrow τz d))))) x) y) z) := by
    intro w hw
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars, List.nil_append, List.map_append,
      List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · exact hdx w (by rwa [getVars_eq_freeVars_idents])
    · exact hdy w (by rwa [getVars_eq_freeVars_idents])
    · exact hdz w (by rwa [getVars_eq_freeVars_idents])
  rw [LExpr.denoteEval_of_hasTypeA hdef (eqa h') hd]
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  refine congrArg (fun v => some (SemValue.mk M.model.tcInterp (d.substTyVars M.tyVarVal) v)) ?_
  refine (danP h').trans ?_
  rw [denote_app .nil happ2 hτz h', denote_app .nil happ1 hτy happ2,
    denote_app .nil hop' hτx happ1, denote_op, hax, hby, hcz]

/-- **Quaternary operator law.**  An operator annotated `a → b → c → d → e`, at ground types,
applied to arguments with values of sorts `a`, `b`, `c` and `d` evaluates to the operator's
interpretation at the four values. -/
theorem LExpr.denoteEval_app4_op_val {M : ModeledFactory T} {σ : ValStore T}
    {m m₁ m₂ m₃ m₄ : T.Metadata} {o : Identifier T.IDMeta} {x y z w : LExprM T}
    {a b c d e : LMonoTy}
    (ha : a.IsGround) (hb : b.IsGround) (hc : c.IsGround) (hd : d.IsGround) (he : e.IsGround)
    {va : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal)}
    {vb : SortDenote M.model.tcInterp (b.substTyVars M.tyVarVal)}
    {vc : SortDenote M.model.tcInterp (c.substTyVars M.tyVarVal)}
    {vd : SortDenote M.model.tcInterp (d.substTyVars M.tyVarVal)}
    (hx : x.denoteEval M σ = some ⟨M.model.tcInterp, a.substTyVars M.tyVarVal, va⟩)
    (hy : y.denoteEval M σ = some ⟨M.model.tcInterp, b.substTyVars M.tyVarVal, vb⟩)
    (hz : z.denoteEval M σ = some ⟨M.model.tcInterp, c.substTyVars M.tyVarVal, vc⟩)
    (hw : w.denoteEval M σ = some ⟨M.model.tcInterp, d.substTyVars M.tyVarVal, vd⟩) :
    (LExpr.app m (.app m₁ (.app m₂ (.app m₃ (.op m₄ o
        (some (LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c (LMonoTy.arrow d e))))))
          x) y) z) w).denoteEval M σ =
      some ⟨M.model.tcInterp, e.substTyVars M.tyVarVal,
        (M.model.opInterp o.name
            ((LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c (LMonoTy.arrow d e)))).substTyVars
              M.tyVarVal)
          : SortDenote M.model.tcInterp (a.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (b.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (c.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (d.substTyVars M.tyVarVal) →
            SortDenote M.model.tcInterp (e.substTyVars M.tyVarVal)) va vb vc vd⟩ := by
  letI := M.model.allInhabited
  obtain ⟨hdx, τx, hτx, hgx, hvx⟩ := LExpr.denoteEval_eq_some_iff.mp hx
  obtain ⟨hdy, τy, hτy, hgy, hvy⟩ := LExpr.denoteEval_eq_some_iff.mp hy
  obtain ⟨hdz, τz, hτz, hgz, hvz⟩ := LExpr.denoteEval_eq_some_iff.mp hz
  obtain ⟨hdw, τw, hτw, hgw, hvw⟩ := LExpr.denoteEval_eq_some_iff.mp hw
  obtain rfl : τx = a := hgx.eq_of_substTyVars_eq ha (congrArg SemValue.sort hvx).symm
  obtain rfl : τy = b := hgy.eq_of_substTyVars_eq hb (congrArg SemValue.sort hvy).symm
  obtain rfl : τz = c := hgz.eq_of_substTyVars_eq hc (congrArg SemValue.sort hvz).symm
  obtain rfl : τw = d := hgw.eq_of_substTyVars_eq hd (congrArg SemValue.sort hvw).symm
  have hax : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (x.annotateFvars σ.ann) τx hτx = va := by
    unfold LExpr.denoteEvalResult at hvx
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvx
    exact (eq_of_heq (SemValue.mk.inj hvx).2.2).symm
  have hby : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (y.annotateFvars σ.ann) τy hτy = vb := by
    unfold LExpr.denoteEvalResult at hvy
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvy
    exact (eq_of_heq (SemValue.mk.inj hvy).2.2).symm
  have hcz : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (z.annotateFvars σ.ann) τz hτz = vc := by
    unfold LExpr.denoteEvalResult at hvz
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvz
    exact (eq_of_heq (SemValue.mk.inj hvz).2.2).symm
  have hdw' : LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
      M.tyVarVal .nil (w.annotateFvars σ.ann) τw hτw = vd := by
    unfold LExpr.denoteEvalResult at hvw
    try simp only [LocState.ann_valStore, LocState.valuation_valStore] at hvw
    exact (eq_of_heq (SemValue.mk.inj hvw).2.2).symm
  have hop' : LExpr.HasTypeA [] (LExpr.op m₄ o (some (LMonoTy.arrow τx (LMonoTy.arrow τy
      (LMonoTy.arrow τz (LMonoTy.arrow τw e))))) : LExprM T)
      (.arrow τx (.arrow τy (.arrow τz (.arrow τw e)))) := .op
  have happ1 : LExpr.HasTypeA [] (LExpr.app m₃ (.op m₄ o (some (LMonoTy.arrow τx
      (LMonoTy.arrow τy (LMonoTy.arrow τz (LMonoTy.arrow τw e)))))) (x.annotateFvars σ.ann))
      (.arrow τy (.arrow τz (.arrow τw e))) := .app hop' hτx
  have happ2 : LExpr.HasTypeA [] (LExpr.app m₂ (LExpr.app m₃ (.op m₄ o (some (LMonoTy.arrow τx
      (LMonoTy.arrow τy (LMonoTy.arrow τz (LMonoTy.arrow τw e)))))) (x.annotateFvars σ.ann))
      (y.annotateFvars σ.ann)) (.arrow τz (.arrow τw e)) := .app happ1 hτy
  have happ3 : LExpr.HasTypeA [] (LExpr.app m₁ (LExpr.app m₂ (LExpr.app m₃ (.op m₄ o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy (LMonoTy.arrow τz (LMonoTy.arrow τw e))))))
      (x.annotateFvars σ.ann)) (y.annotateFvars σ.ann)) (z.annotateFvars σ.ann))
      (.arrow τw e) := .app happ2 hτz
  have h' : LExpr.HasTypeA [] (LExpr.app m (LExpr.app m₁ (LExpr.app m₂ (LExpr.app m₃ (.op m₄ o
      (some (LMonoTy.arrow τx (LMonoTy.arrow τy (LMonoTy.arrow τz (LMonoTy.arrow τw e))))))
      (x.annotateFvars σ.ann)) (y.annotateFvars σ.ann)) (z.annotateFvars σ.ann))
      (w.annotateFvars σ.ann)) e := .app happ3 hτw
  have hdef : σ.Defines M.model.tcInterp
      (LExpr.app m (.app m₁ (.app m₂ (.app m₃ (.op m₄ o (some (LMonoTy.arrow τx
        (LMonoTy.arrow τy (LMonoTy.arrow τz (LMonoTy.arrow τw e)))))) x) y) z) w) := by
    intro v hv
    simp only [getVars_eq_freeVars_idents, LExpr.freeVars, List.nil_append, List.map_append,
      List.mem_append] at hv
    rcases hv with ((hv | hv) | hv) | hv
    · exact hdx v (by rwa [getVars_eq_freeVars_idents])
    · exact hdy v (by rwa [getVars_eq_freeVars_idents])
    · exact hdz v (by rwa [getVars_eq_freeVars_idents])
    · exact hdw v (by rwa [getVars_eq_freeVars_idents])
  rw [LExpr.denoteEval_of_hasTypeA hdef (eqa h') he]
  unfold LExpr.denoteEvalResult
  try simp only [LocState.ann_valStore, LocState.valuation_valStore]
  refine congrArg some (congrArg (SemValue.mk M.model.tcInterp (e.substTyVars M.tyVarVal)) ?_)
  refine (danP h').trans ?_
  rw [denote_app .nil happ3 hτw h', denote_app .nil happ2 hτz happ3,
    denote_app .nil happ1 hτy happ2, denote_app .nil hop' hτx happ1, denote_op, hax, hby, hcz,
    hdw']

/-- **Binary integer operator law.**  An operator annotated `int → int → c`, at a ground
result type `c`, applied to two integer-valued arguments evaluates to the operator's
interpretation at the two integers. -/
theorem LExpr.denoteEval_app2_op_int {M : ModeledFactory T} {σ : ValStore T}
    {m m' m'' : T.Metadata} {o : Identifier T.IDMeta} {x y : LExprM T} {c : LMonoTy}
    (hc : c.IsGround) {a b : Int}
    (hx : x.denoteEval M σ = some (SemValue.ofInt M.model.tcInterp a))
    (hy : y.denoteEval M σ = some (SemValue.ofInt M.model.tcInterp b)) :
    (LExpr.app m (.app m' (.op m'' o (some (LMonoTy.arrow .int (LMonoTy.arrow .int c)))) x)
        y).denoteEval M σ =
      some ⟨M.model.tcInterp, c.substTyVars M.tyVarVal,
        (M.model.opInterp o.name (LSort.mkArrow (c.substTyVars M.tyVarVal) [.int, .int])
          : Int → Int → SortDenote M.model.tcInterp (c.substTyVars M.tyVarVal)) a b⟩ :=
  LExpr.denoteEval_app2_op_val (a := .int) (b := .int) rfl rfl hc hx hy

/-- **Inversion of a binary integer operator.**  An operator annotated `int → int → c` applied to
    two arguments evaluates only when both arguments evaluate to integers. -/
theorem LExpr.denoteEval_app2_op_int_inv
    {M : ModeledFactory T} {σ : ValStore T} {m m' m'' : T.Metadata} {o : Identifier T.IDMeta}
    {x y : LExprM T} {c : LMonoTy} {v : SemValue}
    (h : (LExpr.app m (.app m' (.op m'' o (some (LMonoTy.arrow .int (LMonoTy.arrow .int c)))) x)
        y).denoteEval M σ = some v) :
    ∃ a b, x.denoteEval M σ = some (SemValue.ofInt M.model.tcInterp a) ∧
      y.denoteEval M σ = some (SemValue.ofInt M.model.tcInterp b) := by
  obtain ⟨hd, τ, ht, -, -⟩ := LExpr.denoteEval_eq_some_iff.mp h
  obtain ⟨ay, hf, hy⟩ := HasTypeA.app_inv (eqa ht)
  obtain ⟨ax, hop, hx⟩ := HasTypeA.app_inv hf
  cases HasTypeA.op_inv hop
  exact ⟨_, _, LExpr.denoteEval_eq_ofInt_iff.mpr
      ⟨hd.mono fun z ty hz => ⟨ty, by simp [LExpr.freeVars_op, LExpr.freeVars_app, hz]⟩, hx, rfl⟩,
    LExpr.denoteEval_eq_ofInt_iff.mpr
      ⟨hd.mono fun z ty hz => ⟨ty, by simp [LExpr.freeVars_op, LExpr.freeVars_app, hz]⟩, hy, rfl⟩⟩

/-- A well-typed value (`isValue`) at a ground type `τ` evaluates, in every store, to one
semantic value of the model's interpretation whose sort is `τ`. -/
theorem LExpr.denoteEval_of_isValue {M : ModeledFactory T} {v : LExprM T} {τ : LMonoTy}
    (hv : LExpr.isValue M.factory v = true) (hT : v.HasTypeA [] τ) (hg : τ.IsGround) :
    ∃ sv : SemValue, sv.tc = M.model.tcInterp ∧ sv.sort.toMonoTy = τ ∧
      ∀ σ : ValStore T, v.denoteEval M σ = some sv := by
  have hfv : v.freeVars = [] := by
    have h := isValue_getVars_nil M.factory v hv
    rw [getVars_eq_freeVars_idents, List.map_eq_nil_iff] at h
    exact h
  let σ₀ : ValStore T := fun _ => none
  have hd : σ₀.Defines M.model.tcInterp v := fun x hx => by
    rw [getVars_eq_freeVars_idents, hfv] at hx
    cases hx
  have hann : v.annotateFvars σ₀.ann = v := by
    have : σ₀.ann = fun _ => none := rfl
    rw [this, LExpr.annotateFvars_none]
  have hT' : (v.annotateFvars σ₀.ann).HasTypeA [] τ := by rw [hann]; exact hT
  refine ⟨v.denoteEvalResult M σ₀ τ hT', rfl, ?_, fun σ => ?_⟩
  · show (τ.substTyVars M.tyVarVal).toMonoTy = τ
    rw [hg.substTyVars_eq M.tyVarVal refTyVarVal]
    exact hg
  rw [LExpr.denoteEval_congr v (σ' := σ₀) (fun x ty hx => by simp [hfv] at hx)]
  exact LExpr.denoteEval_of_hasTypeA hd hT' hg

end Compound

/-! ### Restricting a model to a factory it extends

A factory `F'` extends `F` (`FactoryG.Extends`) when it keeps every function of `F` and adds no
constructor to a datatype of `F`.  A model of `F'` is then a model of `F` with the same
interpretation (`Interp.restrict`), and a runtime factory over `F'` restricts to one over `F`
that evaluates every expression as it does (`ModeledFactory.restrict`,
`LExpr.denoteEval_restrict`): evaluation reads only the interpretation. -/

section Restrict

/-- The factory `F'` extends the factory `F`: every function of `F` is a function of `F'`, and
    a constructor of `F'` whose result sort is a datatype sort of `F` is a constructor of `F`. -/
structure FactoryG.Extends (F F' : @Factory T) : Prop where
  /-- Every function of `F` is a function of `F'`. -/
  mem : ∀ f ∈ F.toArray, f ∈ F'.toArray
  /-- `F'` adds no constructor to a datatype of `F`. -/
  constr : ∀ f ∈ F'.toArray, f.isConstr = true → ∀ vt : TyVarVal,
    F.IsDatatypeSort (LMonoTy.substTyVars vt f.output) → f ∈ F.toArray

/-- Every factory extends itself. -/
theorem FactoryG.Extends.refl (F : @Factory T) : F.Extends F :=
  ⟨fun _ h => h, fun _ h _ _ _ => h⟩

/-- A factory that keeps the functions of `F` and adds no constructor extends `F`. -/
theorem FactoryG.Extends.of_new_not_constr {F F' : @Factory T}
    (hmem : ∀ f ∈ F.toArray, f ∈ F'.toArray)
    (hnew : ∀ f ∈ F'.toArray, f ∉ F.toArray → f.isConstr = false) : F.Extends F' :=
  ⟨hmem, fun f hf hc _ _ => Classical.byContradiction fun hn => by
    simp [hnew f hf hn] at hc⟩

/-- Adding a function that is not a constructor extends a factory. -/
theorem FactoryG.Extends.pushIfNew {F : @Factory T} {fn : LFunc T} (h : fn.isConstr = false) :
    F.Extends (F.pushIfNew fn) := by
  refine .of_new_not_constr (fun f hf => ?_) (fun f hf hn => ?_)
  · rw [FactoryG.toArray_pushIfNew]
    split
    · exact hf
    · exact Array.mem_push_of_mem _ hf
  · rw [FactoryG.toArray_pushIfNew] at hf
    split at hf
    · exact absurd hf hn
    · rcases Array.mem_push.1 hf with hf | rfl
      · exact absurd hf hn
      · exact h

/-- `FactoryG.Extends` is transitive. -/
theorem FactoryG.Extends.trans {F F' F'' : @Factory T} (h : F.Extends F') (h' : F'.Extends F'') :
    F.Extends F'' := by
  refine ⟨fun f hf => h'.mem f (h.mem f hf), fun f hf hc vt hs => ?_⟩
  obtain ⟨g, hg, hgc, vt', hvt'⟩ := hs
  exact h.constr f (h'.constr f hf hc vt ⟨g, h.mem g hg, hgc, vt', hvt'⟩) hc vt
    ⟨g, hg, hgc, vt', hvt'⟩

/-- A function `F` finds under a name, the factory `F'` extending it finds too. -/
theorem FactoryG.Extends.getElem? {F F' : @Factory T} (h : F.Extends F') {n : String}
    {g : LFunc T} (hg : F[n]? = some g) : F'[n]? = some g := by
  obtain ⟨hm, hn⟩ := FactoryG.getElem?_eq_some_iff'.1 hg
  exact FactoryG.getElem?_eq_some_iff'.2 ⟨h.mem g hm, hn⟩

/-- A name of `F` is a name of a factory extending it. -/
theorem FactoryG.Extends.mem_name {F F' : @Factory T} (h : F.Extends F') {n : String}
    (hn : n ∈ F) : n ∈ F' :=
  FactoryG.getElem?_some_implies_mem (h.getElem? (FactoryG.getElem?_of_mem hn))

/-- A constructor of `F` at a ground signature is one of a factory extending `F`. -/
theorem FactoryG.Extends.isGroundConstr {F F' : @Factory T} (h : F.Extends F') (n : String)
    (as : List LSort) (s : LSort) :
    F.isGroundConstr n as s = true → F'.isGroundConstr n as s = true := by
  unfold FactoryG.isGroundConstr
  cases hF : F[n]? with
  | none => simp
  | some f => rw [h.getElem? hF]; exact id

/-- A factory extending `F` finds the function of `F` under its name. -/
theorem FactoryG.Extends.getElem {F F' : @Factory T} (h : F.Extends F') {n : String}
    (hn : n ∈ F) : F'[n]'(h.mem_name hn) = F[n]'hn := by
  have h' := h.getElem? (FactoryG.getElem?_of_mem hn)
  rw [FactoryG.getElem?_of_mem (h.mem_name hn)] at h'
  exact Option.some.inj h'

variable {tc : TyConstrInterp} {op : OpInterp tc}

/-- An interpretation consistent with the constructors of a factory extending `F` is
    consistent with those of `F`. -/
theorem FactoryG.Extends.constrInterpConsistent {F F' : @Factory T} (h : F.Extends F')
    (hc : ConstrInterpConsistent tc op F') : ConstrInterpConsistent tc op F where
  constr_disjoint f1 f2 h1 h2 := hc.constr_disjoint f1 f2 (h.mem f1 h1) (h.mem f2 h2)
  constr_injective f hf := hc.constr_injective f (h.mem f hf)
  constr_induction P hP s v hs := by
    refine hc.constr_induction (fun s x => F.IsDatatypeSort s → P s x) ?_ s v
      (let ⟨g, hg, hgc, vt, hvt⟩ := hs; ⟨g, h.mem g hg, hgc, vt, hvt⟩) hs
    intro f hf hcon vt args hargs hsF
    refine hP f (h.constr f hf hcon vt hsF) hcon vt args (hargs.imp ?_)
    intro s x hx hsF'
    exact hx (let ⟨g, hg, hgc, vt, hvt⟩ := hsF'; ⟨g, h.mem g hg, hgc, vt, hvt⟩) hsF'

variable [DecidableEq T.IDMeta]

/-- An interpretation consistent with the bodies and evaluators of a factory extending `F` is
    consistent with those of `F`. -/
theorem FactoryG.Extends.interpConsistent {F F' : @Factory T} (h : F.Extends F')
    (hc : FactoryG.InterpConsistent tc op F') : FactoryG.InterpConsistent tc op F := by
  refine ⟨fun n hn body hb => ?_, fun n hn ce hce => ?_⟩
  · have hb' := hc.1 n (h.mem_name hn) body (by rw [h.getElem hn]; exact hb)
    rwa [h.getElem hn] at hb'
  · have hce' := hc.2 n (h.mem_name hn) ce (by rw [h.getElem hn]; exact hce)
    rw [h.getElem hn] at hce'
    exact LFuncG.InterpConsistentEval.mono (fun _ he => LExpr.ctorsIn_mono h.isGroundConstr he)
      hce'

/-- An interpretation satisfying the axioms of a factory extending `F` satisfies those of
    `F`. -/
theorem FactoryG.Extends.axiomsSatisfied {F F' : @Factory T} (h : F.Extends F')
    (hc : FactoryG.AxiomsSatisfied tc op F') : FactoryG.AxiomsSatisfied tc op F := by
  intro n hn ax hax
  exact hc n (h.mem_name hn) ax (by rw [h.getElem hn]; exact hax)

/-- **A model of a factory extending `F` is a model of `F`**, with the same interpretation. -/
@[expose] def Interp.restrict {F F' : @Factory T} (h : F.Extends F') (M : Interp F') :
    Interp F where
  tcInterp := M.tcInterp
  opInterp := M.opInterp
  allInhabited := M.allInhabited
  interpConsistent := h.interpConsistent M.interpConsistent
  axiomsSatisfied := h.axiomsSatisfied M.axiomsSatisfied
  constrConsistent := h.constrInterpConsistent M.constrConsistent

/-- The runtime factory over `F` that interprets as `M` does, for a factory `F` that `M`'s
    factory extends. -/
@[expose] def ModeledFactory.restrict (M : ModeledFactory T) {F : @Factory T}
    (h : F.Extends M.factory) : ModeledFactory T where
  factory := F
  model := M.model.restrict h
  tyVarVal := M.tyVarVal

/-- **A restricted runtime factory evaluates every expression as the original one.** -/
theorem LExpr.denoteEval_restrict (M : ModeledFactory T) {F : @Factory T}
    (h : F.Extends M.factory) :
    LExpr.denoteEval (L := Identifier T.IDMeta) (S := ValStore T) (M.restrict h) =
      LExpr.denoteEval (L := Identifier T.IDMeta) (S := ValStore T) M := by
  rfl

/-- The runtime factory `M` restricted to `F` when `M`'s factory extends `F`
    (`ModeledFactory.restrict`), and `M` itself otherwise. -/
@[expose] noncomputable def ModeledFactory.restrictTo (F : @Factory T) (M : ModeledFactory T) :
    ModeledFactory T :=
  open Classical in
  if h : F.Extends M.factory then M.restrict h else M

/-- `ModeledFactory.restrictTo` restricts a runtime factory whose factory extends `F`. -/
theorem ModeledFactory.restrictTo_of_extends {F : @Factory T} {M : ModeledFactory T}
    (h : F.Extends M.factory) : M.restrictTo F = M.restrict h := by
  simp [ModeledFactory.restrictTo, h]

/-- `ModeledFactory.restrictTo` keeps the interpretation of type constructors. -/
theorem ModeledFactory.restrictTo_tcInterp (F : @Factory T) (M : ModeledFactory T) :
    (M.restrictTo F).model.tcInterp = M.model.tcInterp := by
  by_cases h : F.Extends M.factory
  · rw [ModeledFactory.restrictTo_of_extends h]; rfl
  · rw [ModeledFactory.restrictTo, dite_eq_right h]

/-- **A runtime factory restricted to `F` evaluates every expression as the original one.** -/
theorem LExpr.denoteEval_restrictTo (F : @Factory T) (M : ModeledFactory T) :
    LExpr.denoteEval (L := Identifier T.IDMeta) (S := ValStore T) (M.restrictTo F) =
      LExpr.denoteEval (L := Identifier T.IDMeta) (S := ValStore T) M := by
  by_cases h : F.Extends M.factory
  · rw [ModeledFactory.restrictTo_of_extends h]; exact LExpr.denoteEval_restrict M h
  · rw [ModeledFactory.restrictTo, dite_eq_right h]

end Restrict

/-- **A type a typing gives an expression without annotated type variables has none**, when
    the types of the bound variables have none. -/
theorem LExpr.HasTypeA.freeVars_eq_nil {T : LExprParams} {Δ : List LMonoTy} {e : LExprM T}
    {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ) (hΔ : ∀ t ∈ Δ, t.freeVars = [])
    (he : annotTyVars e = []) : τ.freeVars = [] := by
  induction h with
  | const => rename_i c _; rw [← (LConst.ty_isGround c)]; exact LSort.toMonoTy_freeVars _
  | op | read => simpa [annotTyVars, exprAnnotTys] using he
  | bvar hi => exact hΔ _ (List.mem_of_getElem? hi)
  | abs _ ih =>
    simp only [annotTyVars, exprAnnotTys, Option.toList_some, List.cons_append,
      List.nil_append, List.flatMap_cons, List.append_eq_nil_iff] at he
    have := ih (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact he.1
      · exact hΔ t ht) (by simpa [annotTyVars] using he.2)
    simp [LMonoTy.freeVars, LMonoTys.freeVars, he.1, this]
  | quant | eq => simp [LMonoTy.freeVars, LMonoTys.freeVars]
  | app _ _ ihf _ =>
    simp only [annotTyVars, exprAnnotTys, List.flatMap_append, List.append_eq_nil_iff] at he
    have := ihf hΔ he.1
    simp only [LMonoTy.freeVars, LMonoTys.freeVars, List.append_nil,
      List.append_eq_nil_iff] at this
    exact this.2
  | ite _ _ _ _ iht _ =>
    simp only [annotTyVars, exprAnnotTys, List.flatMap_append, List.append_eq_nil_iff] at he
    exact iht hΔ he.1.2

end -- public section

end Lambda
