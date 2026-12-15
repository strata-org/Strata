/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingItems
public import Strata.Transform.Simplify.ExprCorrect
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.CallOfLFuncDenote
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Util.ListMapProps
import all Strata.DL.Lambda.Denote.ReachesModMeta
import all Strata.Transform.Simplify.SimpWF
import all Strata.Transform.Simplify.ExprCorrect

/-! # Reductions keep expressions typed over a typing context

A reduction step under a factory keeps an expression's type (`step_hasTypeA`) and its operator
annotations consistent with the factory (`step_opsConsistent`) when the factory's evaluators keep
both at the calls a simplification makes (`EvalWellTypedAtCalls`, `EvalOpsConsistentAtCalls`);
both are instances of the Lambda step lemmas `Step.type_preservedWith` and
`Step.OpsConsistent_preservedWith`. A step keeps the items of `ItemsOK` when the factory's
inlined bodies and evaluator results bring in only items that are OK (`StepItemsOK`,
`step_itemsOK`).

An expression is `Good` when it is typed, operator-consistent and has OK items. A step keeps an
expression `Good` when the factory is `FoldOK` (`step_good`), and so does simplifying an
expression with a context whose recorded values are `Good` (`simplifyExpr_good`).

Key definitions: `StepItemsOK`, `Good`, `FoldOK`.
Key theorems: `step_hasTypeA`, `step_opsConsistent`, `step_itemsOK`, `step_good`,
`simplifyExpr_good`. -/

public section

namespace Core.SimplifyTyping

open Lambda Core.Specification.Analysis.WPPipeline

/-- A single step preserves typing when the factory's evaluators return typed results at the
    calls a simplification makes (`EvalWellTypedAtCalls`), on an operator-consistent expression
    whose free variables are annotated as the typed environment gives them. -/
theorem step_hasTypeA
    {F : Lambda.Factory CoreLParams} {env : Lambda.Env CoreLParams}
    {e₁ e₂ : Expression.Expr} {τ : LMonoTy}
    (hstep : Step F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (hFwt : FactoryG.WellTyped F)
    (hFeval : EvalWellTypedAtCalls F)
    (hOps : OpsConsistent F e₁)
    (hEnvLC : ∀ (x : CoreIdent) (e : Expression.Expr), env x = some e → LExpr.lcAt 0 e = true)
    (tyMap : Map CoreIdent LMonoTy)
    (hEnvWt : ∀ x e ty, env x = some e → Map.find? tyMap x = some ty → LExpr.HasTypeA [] e ty)
    (hEnvCover : ∀ x e, env x = some e → ∃ ty, Map.find? tyMap x = some ty)
    (hAnnot : fvars_annotated_by tyMap e₁)
    : LExpr.HasTypeA [] e₂ τ :=
  Step.type_preservedWith hstep h₁ hFwt hFeval hOps hEnvLC ⟨tyMap, hEnvWt, hEnvCover⟩ hAnnot

/-- A single step preserves `OpsConsistent` when function bodies are operator-consistent at the
    type substitutions inlining computes and the evaluators return operator-consistent results at
    the calls a simplification makes (`EvalOpsConsistentAtCalls`). -/
theorem step_opsConsistent
    {F : Lambda.Factory CoreLParams} {env : Lambda.Env CoreLParams}
    {e₁ e₂ : Expression.Expr}
    (hstep : Step F env e₁ e₂)
    (hOps : OpsConsistent F e₁)
    (hEnvOps : ∀ (x : CoreIdent) (e : Expression.Expr), env x = some e → OpsConsistent F e)
    (hFBodyOps : ∀ (f : String), (hf : f ∈ F) → ∀ body callee args S, (F[f]).body = some body →
      (F[f]).computeTypeSubst callee args = some S → OpsConsistent F (body.applyTypeSubst S))
    (hFEvalOps : EvalOpsConsistentAtCalls F)
    : OpsConsistent F e₂ :=
  Step.OpsConsistent_preservedWith hstep hOps hEnvOps hFBodyOps
    fun e _ e' args fn ceval _ hcall heval hresult hOpsE => by
      obtain ⟨md, name, ty, h_callee, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
      have h_callee_ops := getLFuncCall_go_OpsConsistent_callee (acc := []) hOpsE
      rw [show getLFuncCall.go e [] = getLFuncCall e from rfl,
        callOfLFunc_getLFuncCall hcall] at h_callee_ops
      subst h_callee
      exact hFEvalOps _ name ty fn ceval _ args e' h_get heval h_callee_ops hresult.symm
        (OpsConsistent_callOfLFunc_args hOpsE hcall)

/-! ## Items -/

/-- The items of the head and of the arguments of an application spine are items of the
    application. -/
theorem items_getLFuncCall (e : Expression.Expr) :
    (∀ i ∈ items (getLFuncCall e).1, i ∈ items e) ∧
      ∀ a ∈ (getLFuncCall e).2, ∀ i ∈ items a, i ∈ items e := by
  have hgo : ∀ (e : Expression.Expr) acc, (∀ i ∈ items (getLFuncCall.go e acc).1, i ∈ items e) ∧
      ∀ a ∈ (getLFuncCall.go e acc).2, a ∈ acc ∨ ∀ i ∈ items a, i ∈ items e := by
    intro e acc
    fun_induction getLFuncCall.go e acc with
    | case1 acc m m' e' arg1 arg2 ih =>
      refine ⟨fun i hi => ?_, fun a ha => ?_⟩
      · simp only [items, List.mem_append]; exact .inl (.inl (ih.1 i hi))
      · rcases ih.2 a ha with h | h
        · simp only [List.cons_append, List.nil_append, List.mem_cons] at h
          rcases h with rfl | rfl | h
          · exact .inr fun i hi => by simp only [items, List.mem_append]; exact .inl (.inr hi)
          · exact .inr fun i hi => by simp only [items, List.mem_append]; exact .inr hi
          · exact .inl h
        · exact .inr fun i hi => by simp only [items, List.mem_append]; exact .inl (.inl (h i hi))
    | case2 acc m m' fn fnty arg1 =>
      refine ⟨fun i hi => by simp only [items, List.mem_append]; exact .inl hi, fun a ha => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
      rcases ha with rfl | h
      · exact .inr fun i hi => by simp only [items, List.mem_append]; exact .inr hi
      · exact .inl h
    | case3 e acc => exact ⟨fun i hi => hi, fun a ha => .inl ha⟩
  have h := hgo e []
  exact ⟨h.1, fun a ha => (h.2 a ha).resolve_left List.not_mem_nil⟩

/-- The items of the callee and of the arguments of a call are items of the call. -/
theorem items_callOfLFunc {F : Lambda.Factory CoreLParams} {e callee : Expression.Expr}
    {args : List Expression.Expr} {fn : LFunc CoreLParams}
    (hcall : F.callOfLFunc e = some (callee, args, fn)) :
    (∀ i ∈ items callee, i ∈ items e) ∧ ∀ a ∈ args, ∀ i ∈ items a, i ∈ items e := by
  have h := items_getLFuncCall e
  rw [callOfLFunc_getLFuncCall hcall] at h
  exact h

/-- What a step under `F` asks of `F` to keep the items of an expression OK over `C` and `ts`:
    at a typed, operator-consistent call whose items are OK, the inlined body, at the type
    substitution the call computes, has as items only free variables among the function's
    parameters and items that are OK, and an evaluator's result has items that are OK. -/
structure StepItemsOK (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes)
    (F : Lambda.Factory CoreLParams) : Prop where
  body : ∀ (e callee b : Expression.Expr) args fn S τ, F.callOfLFunc e = some (callee, args, fn) →
    fn.body = some b → fn.computeTypeSubst callee args = some S → LExpr.HasTypeA [] e τ →
    OpsConsistent F e → ItemsOK C ts e → ∀ i ∈ items (b.applyTypeSubst S),
      (∃ x ty, i = .fvar x ty ∧ x ∈ fn.inputs.keys) ∨ ItemOK C ts i
  eval : ∀ (e callee e' : Expression.Expr) args fn ceval (m : ExpressionMetadata) τ,
    F.callOfLFunc e = some (callee, args, fn) → fn.concreteEval = some ceval →
    some e' = ceval m callee.opTy? args → LExpr.HasTypeA [] e τ → OpsConsistent F e →
    ItemsOK C ts e → ItemsOK C ts e'

/-- A key of a list zipped with a list as long has a value in the zipped map. -/
private theorem find?_zip_of_mem {ks : List CoreIdent} {vs : List Expression.Expr}
    (hl : ks.length = vs.length) {x : CoreIdent} (hx : x ∈ ks) :
    ∃ v, Map.find? (ks.zip vs) x = some v := by
  induction ks generalizing vs with
  | nil => cases hx
  | cons k ks ih =>
    cases vs with
    | nil => cases hl
    | cons v vs =>
      simp only [List.zip_cons_cons, Map.find?]
      split
      · exact ⟨v, rfl⟩
      · rename_i hk
        exact ih (Nat.succ.inj hl) ((List.mem_cons.1 hx).resolve_left (Ne.symm hk))

/-- **A step keeps the items of an expression OK** over `C` and `ts`, for a typed,
    operator-consistent expression, when the environment's values have OK items and the
    factory's inlined bodies and evaluators bring in only OK items (`StepItemsOK`). -/
theorem step_itemsOK {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {F : Lambda.Factory CoreLParams} {env : Lambda.Env CoreLParams}
    {e₁ e₂ : Expression.Expr} {τ : LMonoTy}
    (hstep : Step F env e₁ e₂) (h₁ : LExpr.HasTypeA [] e₁ τ) (hOps : OpsConsistent F e₁)
    (hI : ItemsOK C ts e₁) (hEnv : ∀ x v, env x = some v → ItemsOK C ts v)
    (hF : StepItemsOK C ts F) : ItemsOK C ts e₂ := by
  induction hstep generalizing τ with
  | expand_fvar x e henv =>
    intro i hi
    rw [items_replaceMetadata1] at hi
    exact hEnv x e henv i hi
  | beta e1 v2 eres heq =>
    subst heq
    obtain ⟨_, h_abs, h_arg⟩ := HasTypeA.app_inv h₁
    obtain ⟨_, _, -, -, h_body⟩ := HasTypeA.abs_inv_opt h_abs
    rw [LExpr.betaReduce_eq_subst_of_lc (by simpa using HasTypeA_lcAt h_body)
      (HasTypeA_nil_lcAt h_arg)]
    intro i hi
    rcases items_substK 0 _ e1 i hi with h | ⟨_, h⟩
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inr h))
    · exact hI i (by simp only [items, List.mem_append]; exact .inr h)
  | reduce_2 e1 e2 e2' hstep ih =>
    have ⟨_, _, h_arg⟩ := HasTypeA.app_inv h₁
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with hi | hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl hi)
    · exact ih h_arg hOps.2 (fun i hi =>
        hI i (by simp only [items, List.mem_append]; exact .inr hi))
        i hi
  | reduce_1 e1 e1' e2 hstep ih =>
    have ⟨_, h_fn, _⟩ := HasTypeA.app_inv h₁
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ih h_fn hOps.1 (fun i hi => hI i (by simp only [items, List.mem_append]; exact .inl hi))
        i hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inr hi)
  | ite_reduce_then ethen eelse =>
    exact fun i hi => hI i (by simp only [items, List.mem_append]; exact .inl (.inr hi))
  | ite_reduce_else ethen eelse =>
    exact fun i hi => hI i (by simp only [items, List.mem_append]; exact .inr hi)
  | ite_reduce_cond econd econd' ethen eelse hstep ih =>
    have ⟨h_c, _, _⟩ := HasTypeA.ite_inv h₁
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact ih h_c hOps.1
        (fun i hi => hI i (by simp only [items, List.mem_append]; exact .inl (.inl hi))) i hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inr hi))
    · exact hI i (by simp only [items, List.mem_append]; exact .inr hi)
  | ite_reduce_then_branch econd ethen ethen' eelse hstep ih =>
    have ⟨_, h_t, _⟩ := HasTypeA.ite_inv h₁
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inl hi))
    · exact ih h_t hOps.2.1
        (fun i hi => hI i (by simp only [items, List.mem_append]; exact .inl (.inr hi))) i hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inr hi)
  | ite_reduce_else_branch econd ethen eelse eelse' hstep ih =>
    have ⟨_, _, h_e⟩ := HasTypeA.ite_inv h₁
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inl hi))
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inr hi))
    · exact ih h_e hOps.2.2
        (fun i hi => hI i (by simp only [items, List.mem_append]; exact .inr hi)) i hi
  | eq_reduce_true e1 e2 heql =>
    intro i hi
    simp only [items, List.mem_singleton] at hi
    subst hi; rfl
  | eq_reduce_false e1 e2 heql =>
    intro i hi
    simp only [items, List.mem_singleton] at hi
    subst hi; rfl
  | eq_reduce_lhs e1 e1' e2 hstep ih =>
    have ⟨_, _, h_1, _⟩ := HasTypeA.eq_inv h₁
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ih h_1 hOps.1 (fun i hi => hI i (by simp only [items, List.mem_append]; exact .inl hi))
        i hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inr hi)
  | eq_reduce_rhs e1 e2 e2' hstep ih =>
    have ⟨_, _, _, h_2⟩ := HasTypeA.eq_inv h₁
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with hi | hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl hi)
    · exact ih h_2 hOps.2 (fun i hi => hI i (by simp only [items, List.mem_append]; exact .inr hi))
        i hi
  | expand_fn e callee fnbody new_body args fn tySubst hcall hbody htysubst heq =>
    subst heq
    have hargs := (items_callOfLFunc hcall).2
    have hlen : fn.inputs.keys.length = args.length := by
      rw [ListMap.keys_eq_map_fst]
      exact (List.length_map _).trans (FactoryG.callOfLFunc_arity hcall).symm
    intro i hi
    rcases items_substFvarsLifting _ _ i hi with ⟨hi, hnot⟩ | ⟨x, v, hv, hi⟩
    · rcases hF.body e callee fnbody args fn tySubst τ hcall hbody htysubst h₁ hOps hI i hi with
        ⟨x, ty, rfl, hx⟩ | h
      · obtain ⟨v, hv⟩ := find?_zip_of_mem hlen hx
        rw [hnot x ty rfl] at hv; cases hv
      · exact h
    · have hm := Map.find?_mem _ _ _ hv
      exact hI i (hargs v (List.of_mem_zip hm).2 i hi)
  | eval_fn e callee e' args fn denotefn hcall heval hresult =>
    exact hF.eval e callee e' args fn denotefn _ τ hcall heval hresult h₁ hOps hI
  | abs_subst_fvars body x hfv =>
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with hi | hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl hi)
    · rcases items_substFvarsFromEnv env body i hi with h | ⟨y, v, hv, h⟩
      · exact hI i (by simp only [items, List.mem_append]; exact .inr h)
      · exact hEnv y v hv i h
  | quant_subst_fvars_body tr body x hfv =>
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inl hi))
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inr hi))
    · rcases items_substFvarsFromEnv env body i hi with h | ⟨y, v, hv, h⟩
      · exact hI i (by simp only [items, List.mem_append]; exact .inr h)
      · exact hEnv y v hv i h
  | quant_subst_fvars_trigger tr body x hfv =>
    intro i hi
    simp only [items, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inl hi))
    · rcases items_substFvarsFromEnv env tr i hi with h | ⟨y, v, hv, h⟩
      · exact hI i (by simp only [items, List.mem_append]; exact .inl (.inr h))
      · exact hEnv y v hv i h
    · exact hI i (by simp only [items, List.mem_append]; exact .inr hi)

/-! ## Expressions typed over a context -/

/-- `e` is typed at `τ`, annotates its operators at instances of their signatures in `F`, and has
    items that are OK over `C` and `ts`. -/
@[expose] def Good (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes)
    (F : Lambda.Factory CoreLParams) (τ : LMonoTy) (e : Expression.Expr) : Prop :=
  LExpr.HasTypeA [] e τ ∧ OpsConsistent F e ∧ ItemsOK C ts e

/-- Every entry of `values` is `Good` at the monotype `ts` gives its variable. -/
@[expose] def ValuesOK (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes)
    (F : Lambda.Factory CoreLParams) (values : Map CoreIdent Expression.Expr) : Prop :=
  ∀ x v, (x, v) ∈ values.toList →
    ∃ τ, ts.find? x = some (.forAll [] τ) ∧ Good C ts F τ v

/-- What reductions under `F` ask of `F` to keep expressions `Good` over `C`: function bodies and
    the evaluators at the calls a simplification makes keep typing and operator consistency, and
    bodies and evaluators bring in only OK items, in every scope. -/
structure FoldOK (C : LContext CoreLParams) (F : Lambda.Factory CoreLParams) : Prop where
  wt : FactoryG.WellTyped F
  evalWt : EvalWellTypedAtCalls F
  bodyOps : ∀ (f : String), (hf : f ∈ F) → ∀ body callee args S, (F[f]).body = some body →
    (F[f]).computeTypeSubst callee args = some S → OpsConsistent F (body.applyTypeSubst S)
  evalOps : EvalOpsConsistentAtCalls F
  items : ∀ ts, StepItemsOK C ts F

/-- A typed expression annotates every free variable. -/
private theorem freeVars_isSome_of_hasTypeA {Δ : List LMonoTy} {e : Expression.Expr}
    {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ) : ∀ x ty, (x, ty) ∈ LExpr.freeVars e → ty.isSome := by
  induction h <;> simp_all <;> grind

/-- **A step keeps an expression `Good`** when the environment's values are `Good` at the types
    `ts` gives their variables, all of them among `ks`, and the factory is `FoldOK`. -/
theorem step_good {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {F : Lambda.Factory CoreLParams} {env : Lambda.Env CoreLParams} {ks : List CoreIdent}
    {e₁ e₂ : Expression.Expr} {τ : LMonoTy} (hstep : Step F env e₁ e₂) (hF : FoldOK C F)
    (hEnv : ∀ x v, env x = some v → x ∈ ks ∧ ∃ τ', ts.find? x = some (.forAll [] τ') ∧
      Good C ts F τ' v)
    (h : Good C ts F τ e₁) : Good C ts F τ e₂ := by
  obtain ⟨ht, ho, hi⟩ := h
  have hfind := Simplify.find?_monoTyMap (fun y => ts.find? y) ks
  refine ⟨step_hasTypeA hstep ht hF.wt hF.evalWt ho (fun x v hx => ?_)
    (Simplify.monoTyMap (fun y => ts.find? y) ks) (fun x v t hx ht' => ?_) (fun x v hx => ?_) ?_,
    step_opsConsistent hstep ho (fun x v hx => (hEnv x v hx).2.choose_spec.2.2.1) hF.bodyOps
      hF.evalOps,
    step_itemsOK hstep ht ho hi (fun x v hx => (hEnv x v hx).2.choose_spec.2.2.2) (hF.items ts)⟩
  · obtain ⟨-, τ', -, hg⟩ := hEnv x v hx
    exact HasTypeA_nil_lcAt hg.1
  · obtain ⟨hk, τ', hts, hg⟩ := hEnv x v hx
    simp only [hfind, hk, ↓reduceIte, hts, LTy.toMonoType?, Option.bind_some,
      Option.some.injEq] at ht'
    exact ht' ▸ hg.1
  · obtain ⟨hk, τ', hts, -⟩ := hEnv x v hx
    exact ⟨τ', by simp only [hfind, hk, ↓reduceIte, hts]; rfl⟩
  · refine fvars_annotated_by_of_annotated fun x ty hx => ?_
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (freeVars_isSome_of_hasTypeA ht x ty hx)
    refine ⟨t, rfl, fun t' ht' => ?_⟩
    have hts := (hi _ ((mem_freeVars_iff e₁ x _).1 hx) t rfl).1
    rw [hfind, hts] at ht'
    split at ht' <;> cases ht' <;> rfl

/-- **A reduction up to metadata keeps an expression `Good`**, under the conditions of
    `step_good`. -/
private theorem reachesModMeta_good {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {F : Lambda.Factory CoreLParams} {env : Lambda.Env CoreLParams} {ks : List CoreIdent}
    {e e' : Expression.Expr} {τ : LMonoTy} (hr : ReachesModMeta F env e e') (hF : FoldOK C F)
    (hEnv : ∀ x v, env x = some v → x ∈ ks ∧ ∃ τ', ts.find? x = some (.forAll [] τ') ∧
      Good C ts F τ' v)
    (h : Good C ts F τ e) : Good C ts F τ e' := by
  have hstar : ∀ a b, StepStar F env a b → Good C ts F τ a → Good C ts F τ b := by
    intro a b hs
    unfold StepStar at hs
    induction hs with
    | refl => exact id
    | step a b c hab _ ih => exact fun ha => ih (step_good hab hF hEnv ha)
  obtain ⟨e₁, hs, he⟩ := hr e rfl
  have h₁ := hstar _ _ hs h
  refine ⟨HasTypeA_of_eraseMetadata_eq he h₁.1, OpsConsistent_of_eraseMetadata_eq he h₁.2.1,
    fun i hi => ?_⟩
  rw [← items_of_eraseMetadata_eq he] at hi
  exact h₁.2.2 i hi

/-- **Simplifying keeps an expression `Good`** over `C` and `ts`, when the context's recorded
    values are and its fold factory is `FoldOK`. -/
theorem simplifyExpr_good {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {ctx : Simplify.Ctx}
    (hok : ctx.foldFactory = Simplify.withoutInline ctx.carriers ctx.factory ∧
      FactoryWF ctx.foldFactory) (hF : FoldOK C ctx.foldFactory)
    (hv : ValuesOK C ts ctx.foldFactory ctx.values) {τ : LMonoTy} {e : Expression.Expr}
    (he : Good C ts ctx.foldFactory τ e) :
    Good C ts ctx.foldFactory τ (Simplify.simplifyExpr ctx e) :=
  Simplify.simplifyExpr_inv hok (fun hsub hr hq =>
    reachesModMeta_good (ks := ctx.values.keys) hr hF
    (fun x v hx => by
      have hx' : Map.find? ctx.values x = some v := hsub x v hx
      exact ⟨Map.find?_mem_keys _ hx', hv x v (Map.find?_mem _ _ _ hx')⟩) hq) he

end Core.SimplifyTyping

end
