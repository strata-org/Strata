/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Expressions
public import Strata.Languages.Core.Factory
public import Strata.DL.Imperative.Store
public import Strata.DL.Imperative.Stmt
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubst
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.Languages.Core.Expressions
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.IntBoolFactory

/-! # Properties of Core expressions

The negation `HasBoolOps.not` of a Core expression reads no variable the expression does not
read (`Core.not_getFvars`), has no annotated free-variable occurrence the expression does not
have (`Core.not_getTypedFvars`), and refers only to the operators of the expression and the
built-in `Bool.Not` (`Core.not_getOps`); a comparison `a < b` of expressions reads, annotates and
refers only to theirs and the built-in `Int.Lt` (`Core.lt_getFvars`, `Core.lt_getTypedFvars`,
`Core.lt_getOps`), and neither adds an annotation type variable (`Core.not_annotTyVars`,
`Core.lt_annotTyVars`).  `EqModuloMeta.beq` on Core expressions, on `Option`s of them and on
products is `true` exactly when the metadata-erased operands are equal — it ignores metadata,
not values (`eqModuloMeta_beq_iff`, `eqModuloMeta_beq_option_iff`, `eqModuloMeta_beq_prod_iff`).
A variable reference that evaluates gives the stored value of the variable
(`Expression.eval_mkFvar_some`).  Substituting for free variables expressions that evaluate to
their values keeps the value of an expression (`Expression.eval_substFvars_of_lookup`).  A type
substitution substitutes the types of the annotated free-variable occurrences
(`Expression.typedFvars_applyTypeSubst`). -/

namespace Core

public section

open Imperative

/-- The negation of an expression reads only the variables the expression reads. -/
theorem not_getFvars (g : Expression.Expr) :
    ∀ x ∈ HasFvars.getFvars (HasBoolOps.not g), x ∈ HasFvars.getFvars g := by
  intro x hx
  simp only [HasBoolOps.not] at hx
  split at hx
  -- The located `not` folds both bool-literal arms into one, so `split` yields two cases.
  · simp [HasFvars.getFvars, Lambda.LExpr.boolConst] at hx
  · simpa [HasFvars.getFvars, Lambda.LExpr.LExpr.getVars, Lambda.WFLFunc.opExpr,
      Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr] using hx

/-- The negation of an expression has only the annotated free-variable occurrences of the
    expression. -/
theorem not_getTypedFvars (g : Expression.Expr) :
    ∀ p ∈ HasFvars.getTypedFvars (HasBoolOps.not g), p ∈ HasFvars.getTypedFvars g := by
  intro p hp
  simp only [HasBoolOps.not] at hp
  split at hp
  · simp [HasFvars.getTypedFvars, Expression.typedFvars, Lambda.LExpr.boolConst] at hp
  · simpa [HasFvars.getTypedFvars, Expression.typedFvars,
      Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr] using hp

/-- The negation of an expression refers only to the operators of the expression and to the
    built-in `Bool.Not`. -/
theorem not_getOps (g : Expression.Expr) :
    ∀ o ∈ HasOps.getOps (HasBoolOps.not g), o ∈ HasOps.getOps g ∨ o = ⟨"Bool.Not", ()⟩ := by
  intro o ho
  simp only [HasBoolOps.not] at ho
  split at ho
  · simp [HasOps.getOps, Lambda.LExpr.boolConst] at ho
  · simp only [HasOps.getOps, Lambda.LExpr.getOps, List.mem_append] at ho
    rcases ho with ho | ho
    · right
      simpa [Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr,
        Lambda.LExpr.getOps, Lambda.boolNotFunc, Lambda.unaryOp] using ho
    · exact .inl ho

/-- The comparison `a < b` of expressions reads only the variables they read. -/
theorem lt_getFvars (a b : Expression.Expr) :
    ∀ x ∈ HasFvars.getFvars (HasIntOps.lt a b),
      x ∈ HasFvars.getFvars a ∨ x ∈ HasFvars.getFvars b := by
  intro x hx
  simpa [HasIntOps.lt, HasFvars.getFvars, Lambda.LExpr.LExpr.getVars, Lambda.WFLFunc.opExpr,
    Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr] using hx

/-- The comparison `a < b` of expressions has only their annotated free-variable
    occurrences. -/
theorem lt_getTypedFvars (a b : Expression.Expr) :
    ∀ p ∈ HasFvars.getTypedFvars (HasIntOps.lt a b),
      p ∈ HasFvars.getTypedFvars a ∨ p ∈ HasFvars.getTypedFvars b := by
  intro p hp
  simpa [HasIntOps.lt, HasFvars.getTypedFvars, Expression.typedFvars, Lambda.LExpr.freeVars,
    Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr] using hp

/-- The comparison `a < b` of expressions refers only to their operators and to the built-in
    `Int.Lt`. -/
theorem lt_getOps (a b : Expression.Expr) :
    ∀ o ∈ HasOps.getOps (HasIntOps.lt a b),
      o ∈ HasOps.getOps a ∨ o ∈ HasOps.getOps b ∨ o = ⟨"Int.Lt", ()⟩ := by
  intro o ho
  simp only [HasIntOps.lt, HasOps.getOps, Lambda.LExpr.getOps, List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · right; right
    simpa [Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr,
      Lambda.LExpr.getOps, Lambda.intLtFunc, Lambda.binaryOp] using ho
  · exact .inl ho
  · exact .inr (.inl ho)

/-- The negation of an expression has the annotation type variables of the expression. -/
theorem not_annotTyVars (g : Expression.Expr) :
    ∀ v ∈ Lambda.annotTyVars (HasBoolOps.not g), v ∈ Lambda.annotTyVars g := by
  intro v hv
  simp only [HasBoolOps.not] at hv
  split at hv
  · simp [Lambda.annotTyVars, Lambda.LExpr.boolConst] at hv
  · simpa [Lambda.annotTyVars, Lambda.exprAnnotTys, Lambda.WFLFunc.opExpr,
      Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr, Lambda.boolNotFunc, Lambda.unaryOp,
      ListMap.values, Lambda.LMonoTy.destructArrow, Lambda.LMonoTy.mkArrow, Lambda.LMonoTy.bool,
      Lambda.LMonoTy.arrow, Lambda.LMonoTy.freeVars, Lambda.LMonoTys.freeVars] using hv

/-- The comparison `a < b` of expressions has the annotation type variables of `a` and `b`. -/
theorem lt_annotTyVars (a b : Expression.Expr) :
    ∀ v ∈ Lambda.annotTyVars (HasIntOps.lt a b),
      v ∈ Lambda.annotTyVars a ∨ v ∈ Lambda.annotTyVars b := by
  intro v hv
  simpa [HasIntOps.lt, Lambda.annotTyVars, Lambda.exprAnnotTys, Lambda.WFLFunc.opExpr,
    Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr, Lambda.intLtFunc, Lambda.binaryOp,
    ListMap.values, Lambda.LMonoTy.destructArrow, Lambda.LMonoTy.mkArrow, Lambda.LMonoTy.bool,
    Lambda.LMonoTy.int, Lambda.LMonoTy.arrow, Lambda.LMonoTy.freeVars,
    Lambda.LMonoTys.freeVars] using hv

/-- `EqModuloMeta.beq` on Core expressions is `true` exactly when the metadata-erased
expressions are equal: it ignores metadata, not values. -/
theorem eqModuloMeta_beq_iff (a b : Core.CoreExpr) :
    Lambda.LExpr.EqModuloMeta.beq a b = true ↔ a.eraseMetadata = b.eraseMetadata :=
  Lambda.LExpr.beq_eq a.eraseMetadata b.eraseMetadata

/-- `EqModuloMeta.beq` on `Option` of Core expressions ignores metadata, not values. -/
theorem eqModuloMeta_beq_option_iff (a b : Option (Core.CoreExpr)) :
    Lambda.LExpr.EqModuloMeta.beq a b = true ↔
      a.map Lambda.LExpr.eraseMetadata = b.map Lambda.LExpr.eraseMetadata := by
  cases a with
  | none => cases b <;> simp [Lambda.LExpr.EqModuloMeta.beq]
  | some x => cases b with
    | none => simp [Lambda.LExpr.EqModuloMeta.beq]
    | some y =>
      simp only [Option.map_some, Option.some.injEq]
      exact eqModuloMeta_beq_iff x y

/-- `EqModuloMeta.beq` on a product is the conjunction of the component comparisons, so by the
component iffs it too ignores metadata, not values. -/
theorem eqModuloMeta_beq_prod_iff {α β : Type _}
    [Lambda.LExpr.EqModuloMeta α] [Lambda.LExpr.EqModuloMeta β] (p q : α × β) :
    Lambda.LExpr.EqModuloMeta.beq p q = true ↔
      Lambda.LExpr.EqModuloMeta.beq p.1 q.1 = true ∧ Lambda.LExpr.EqModuloMeta.beq p.2 q.2 = true := by
  simp only [Lambda.LExpr.EqModuloMeta.beq, Bool.and_eq_true]

/-- A variable reference that evaluates gives the stored value of the variable, which belongs to
    the factory. -/
theorem Expression.eval_mkFvar_some {f : Expression.Factory}
    {σ : Expression.Ident → Option Expression.Val}
    {x : Expression.Ident} {v : Expression.Val}
    (h : Expression.eval f σ (HasFvar.mkFvar x) = some v) :
    σ x = some v ∧ HasVal.value f v := by
  have hmemFree : (x, none) ∈
      Lambda.LExpr.freeVars (HasFvar.mkFvar x : Expression.Expr) := by
    simp [HasFvar.mkFvar]
  obtain ⟨w, hw, hwtc⟩ := Lambda.LExpr.denoteEval_defines h x
    (Lambda.LExpr.mem_getVars_of_mem_freeVars (ty := none) hmemFree)
  have hev : Expression.eval f σ (HasFvar.mkFvar x) = some w :=
    Lambda.LExpr.denoteEval_fvar hw hwtc
  rw [hev] at h
  cases h
  exact ⟨hw, hwtc⟩

/-- Stores agreeing on the free variables of an expression evaluate it alike. -/
theorem Expression.eval_congr {fac : Expression.Factory} {σ σ' : SemanticStore Expression}
    (e : Expression.Expr)
    (h : ∀ y ∈ HasFvars.getFvars (P := Expression) e, σ' y = σ y) :
    Expression.eval fac σ' e = Expression.eval fac σ e :=
  Lambda.LExpr.denoteEval_congr e fun x _ hx => h x (Lambda.LExpr.mem_getVars_of_mem_freeVars hx)

/-- **Evaluation after a substitution.**  Substituting, in `e`, for each free variable `x` the
    map `sm` maps, an expression that evaluates at `τ` to the value `x` has at `σ` (where `x` is
    bound), gives an expression that evaluates at `τ` as `e` does at `σ`, when the other free
    variables of `e` have the same values at `τ` as at `σ`. -/
theorem Expression.eval_substFvars_of_lookup {fac : Expression.Factory}
    {τ σ : SemanticStore Expression}
    (e : Expression.Expr) (sm : Map Expression.Ident Expression.Expr)
    (hlook : ∀ x ∈ HasFvars.getFvars (P := Expression) e, ∀ r, Map.find? sm x = some r →
      (σ x).isSome ∧ Expression.eval fac τ r = σ x)
    (hrest : ∀ x ∈ HasFvars.getFvars (P := Expression) e, Map.find? sm x = none → τ x = σ x) :
    Expression.eval fac τ (Lambda.LExpr.substFvars e sm) = Expression.eval fac σ e := by
  show Lambda.LExpr.denoteEval fac τ (Lambda.LExpr.substFvars e sm) =
    Lambda.LExpr.denoteEval fac σ e
  rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)]
  exact Lambda.LExpr.denoteEval_substFvarsBy_of_denoteEval _ e
    (fun x _ r hx hl => hlook x (Lambda.LExpr.mem_getVars_of_mem_freeVars hx) r hl)
    (fun x _ hx hl => hrest x (Lambda.LExpr.mem_getVars_of_mem_freeVars hx) hl)

/-- An expression substituted with references to variables refers to operators of its own
    only. -/
theorem Expression.getOps_substFvars_of_fvars {e : Expression.Expr}
    {sm : Map Expression.Ident Expression.Expr}
    (hsm : ∀ y r, Map.find? sm y = some r → Lambda.LExpr.getOps r = [])
    {o : Expression.Ident}
    (ho : o ∈ HasOps.getOps (P := Expression) (Lambda.LExpr.substFvars e sm)) :
    o ∈ HasOps.getOps (P := Expression) e := by
  rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)] at ho
  rcases Lambda.LExpr.getOps_substFvarsBy_mem e _ o ho with h | ⟨y, r, hr, hor⟩
  · exact h
  · rw [hsm y r hr] at hor; cases hor

/-- An annotated free-variable occurrence is a free-variable occurrence annotated with a
    monotype. -/
theorem Expression.mem_typedFvars {e : Expression.Expr} {x : Expression.Ident} {t : Expression.Ty}
    (h : (x, t) ∈ HasFvars.getTypedFvars (P := Expression) e) :
    ∃ T, (x, some T) ∈ Lambda.LExpr.freeVars e ∧ t = .forAll [] T := by
  simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap] at h
  obtain ⟨⟨x', τ?⟩, hm, hxt⟩ := h
  cases τ? with
  | none => simp at hxt
  | some T =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hxt
    obtain ⟨rfl, rfl⟩ := hxt
    exact ⟨T, hm, rfl⟩

/-- The annotated free variables of a Core expression are exactly its free-variable occurrences
    annotated with a monotype, as monomorphic type schemes. -/
theorem Expression.mem_typedFvars_iff {e : Expression.Expr} {x : Expression.Ident}
    {t : Expression.Ty} :
    (x, t) ∈ HasFvars.getTypedFvars (P := Expression) e ↔
      ∃ τ, (x, some τ) ∈ Lambda.LExpr.freeVars e ∧ t = .forAll [] τ :=
  ⟨Expression.mem_typedFvars, fun ⟨τ, h, ht⟩ => ht ▸ List.mem_filterMap.2 ⟨(x, some τ), h, rfl⟩⟩

/-- A free variable of an expression is the name of some pair of its free variables. -/
theorem Expression.exists_mem_freeVars {e : Expression.Expr} {x : Expression.Ident}
    (hx : x ∈ HasFvars.getFvars (P := Expression) e) : ∃ ty, (x, ty) ∈ Lambda.LExpr.freeVars e := by
  have h : x ∈ (Lambda.LExpr.freeVars e).map Prod.fst :=
    Eq.mp (congrArg (x ∈ ·) (Lambda.getVars_eq_freeVars_idents (T := CoreLParams) e)) hx
  obtain ⟨⟨x', ty⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨ty, hm⟩

/-- The Boolean literal `true` has no annotated free variables. -/
theorem true_getTypedFvars :
    HasFvars.getTypedFvars (P := Expression) (HasBool.tt : Expression.Expr) = [] := by
  simp [HasBool.tt, Core.true, HasFvars.getTypedFvars, Expression.typedFvars,
    Lambda.LExpr.boolConst]

/-- The Boolean literal `true` has no annotation type variables. -/
theorem true_annotTyVars : Lambda.annotTyVars (HasBool.tt : Expression.Expr) = [] := by
  simp [HasBool.tt, Core.true, Lambda.annotTyVars, Lambda.LExpr.boolConst]

/-- Substituting types leaves the Boolean literal `true` unchanged. -/
theorem mapExprTys_subst_true (S : Lambda.Subst) :
    Lambda.mapExprTys (T := CoreLParams) (Lambda.LMonoTy.subst S) (HasBool.tt (P := Expression)) =
      HasBool.tt (P := Expression) := by
  simp [HasBool.tt, Core.true, Lambda.mapExprTys, Lambda.LExpr.boolConst]

section SubstTypes

open Lambda

/-- Substituting types commutes with negation. -/
theorem mapExprTys_subst_not (S : Lambda.Subst) (e : Expression.Expr) :
    mapExprTys (LMonoTy.subst S) (HasBoolOps.not (P := Expression) e) =
      HasBoolOps.not (P := Expression) (mapExprTys (LMonoTy.subst S) e) := by
  have hop : mapExprTys (LMonoTy.subst S) (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
      (Lambda.boolNotFunc (T := CoreLParams)).opExpr := by
    have hty : (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
        .op default ⟨"Bool.Not", default⟩ (some (.arrow .bool .bool)) := rfl
    rw [hty]
    simp only [mapExprTys, LExpr.replaceUserProvidedType, Option.map_some, LMonoTy.arrow,
      LMonoTy.subst_tcons_pair, LMonoTy.subst_bool]
  cases e with
  | const m c =>
    cases c
    case boolConst => simp [HasBoolOps.not, mapExprTys, LExpr.boolConst]
    all_goals
      simp only [HasBoolOps.not, mapExprTys, LExpr.replaceUserProvidedType] at hop ⊢
      rw [hop]
  | _ =>
    simp only [HasBoolOps.not, mapExprTys, LExpr.replaceUserProvidedType] at hop ⊢
    rw [hop]

/-- Substituting types commutes with integer comparison. -/
theorem mapExprTys_subst_lt (S : Lambda.Subst) (a b : Expression.Expr) :
    mapExprTys (LMonoTy.subst S) (HasIntOps.lt (P := Expression) a b) =
      HasIntOps.lt (P := Expression) (mapExprTys (LMonoTy.subst S) a)
        (mapExprTys (LMonoTy.subst S) b) := by
  have hty : (Lambda.intLtFunc (T := CoreLParams)).opExpr =
      .op default ⟨"Int.Lt", default⟩ (some (.arrow .int (.arrow .int .bool))) := rfl
  simp only [HasIntOps.lt, mapExprTys, LExpr.replaceUserProvidedType, hty, Option.map_some,
    LMonoTy.arrow, LMonoTy.subst_tcons_pair, LMonoTy.subst_bool, LMonoTy.subst_int]

/-- Substituting types keeps a variable annotated with the integer type. -/
theorem mapExprTys_subst_mkTypedFvar_int (S : Lambda.Subst) (x : Expression.Ident) :
    mapExprTys (LMonoTy.subst S) (HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy) =
      HasFvar.mkTypedFvar (P := Expression) x HasInt.intTy := by
  simp only [HasFvar.mkTypedFvar, HasInt.intTy, mapExprTys, LExpr.replaceUserProvidedType,
    LTy.toMonoType?, Option.map_some]
  exact congrArg _ (congrArg some (LMonoTy.subst_int S))

end SubstTypes

/-- Applying a type substitution substitutes the types of the annotated free variables. -/
theorem Expression.typedFvars_applyTypeSubst (S : Lambda.Subst) (e : Expression.Expr) :
    Expression.typedFvars (e.applyTypeSubst S) =
      (Expression.typedFvars e).map (fun p => (p.1, Lambda.LTy.subst S p.2)) := by
  simp only [Expression.typedFvars]
  rw [Lambda.LExpr.applyTypeSubst_eq_replaceUserProvidedType,
    Lambda.LExpr.freeVars_replaceUserProvidedType]
  simp only [List.map_filterMap, List.filterMap_map]
  congr 1
  funext p
  rcases p with ⟨x, _ | t⟩ <;> simp [Lambda.LTy.subst_forAll_nil S]

/-- An expression without free variables annotates none of them under any typing. -/
theorem Expression.typedFvars_nil {e : Expression.Expr} (h : e.freeVars = [])
    (Γ : Imperative.VarTyping Expression) :
    Imperative.VarTyping.annotates Γ (Imperative.HasFvars.getTypedFvars (P := Expression) e) := by
  intro x ty hx
  simp [Imperative.HasFvars.getTypedFvars, Expression.typedFvars, h] at hx

end -- public section

end Core
