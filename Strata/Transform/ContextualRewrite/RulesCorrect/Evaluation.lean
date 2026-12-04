/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.DL.Lambda.Denote.CallOfLFuncDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.FactoryProps

/-! # The evaluation rule is sound

The evaluation rule (`evalRule`) rewrites an application of a function with a concrete
evaluator to the evaluator's result. It gives sound steps in every model consistent with the
function table's evaluators (`EvalEnv.Model`, that is `Factory.InterpConsistent`), with no
other assumption on the table or the evaluators (`evalRule_sound`, and `evaluationRules_sound`
for the theory): the rule calls the evaluator once, with the
application's annotation as the instance of the function's type, and checks at rewrite time
everything the consistency condition (`LFunc.InterpConsistentEval`) asks of the arguments and
the result. The application type checks with no loose bound variable, so its arguments are
closed and typed at the instance's input types; the result type checks against the table at
the application's type (`LExpr.typeCheckWith`), so it is typed, its operators are consistent
with the table, and it has the application's type; and it mentions only free variables of the
arguments, with their annotations.

A result the evaluator builds with an operator that has no type annotation does not type
check, so the rule does not fire on it. -/

namespace Core.ContextualRewrite

open Lambda Imperative

/-- The arguments `getLFuncCall.go` collects mention only free variables of the term or of the
    arguments collected before. -/
private theorem getLFuncCall_go_freeVars {e : Expression.Expr} {acc : List Expression.Expr}
    {op : Expression.Expr} {args : List Expression.Expr}
    (h : getLFuncCall.go e acc = (op, args)) {a : Expression.Expr} (ha : a ∈ args)
    {p : CoreIdent × Option LMonoTy} (hp : p ∈ LExpr.freeVars a) :
    p ∈ LExpr.freeVars e ∨ ∃ b ∈ acc, p ∈ LExpr.freeVars b := by
  fun_induction getLFuncCall.go e acc with
  | case1 acc m m' e' arg1 arg2 ih =>
    rcases ih h with h1 | ⟨b, hb, hpb⟩
    · exact Or.inl (by simp [LExpr.freeVars, h1])
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact Or.inl (by simp [LExpr.freeVars, hpb])
      · exact Or.inl (by simp [LExpr.freeVars, hpb])
      · exact Or.inr ⟨b, hb, hpb⟩
  | case2 acc m m' fn fnty arg1 =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Or.inl (by simp [LExpr.freeVars, hp])
    · exact Or.inr ⟨a, ha, hp⟩
  | case3 e acc _ _ =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Or.inr ⟨a, ha, hp⟩

/-- The arguments of a call mention only free variables of the call. -/
private theorem callOfLFunc_freeVars {F : Lambda.Factory CoreLParams} {e opE : Expression.Expr}
    {args : List Expression.Expr} {fn : LFunc CoreLParams}
    (h : F.callOfLFunc e = some (opE, args, fn)) {a : Expression.Expr} (ha : a ∈ args)
    {p : CoreIdent × Option LMonoTy} (hp : p ∈ LExpr.freeVars a) : p ∈ LExpr.freeVars e := by
  have hget := callOfLFunc_getLFuncCall h
  unfold getLFuncCall at hget
  rcases getLFuncCall_go_freeVars hget ha hp with h1 | ⟨b, hb, _⟩
  · exact h1
  · simp at hb

/-- What the evaluation rule checks when it fires. -/
private theorem evalRule_apply {ev : EvalEnv} {e r : Expression.Expr}
    {hs : List Expression.Expr} (h : evalRule.apply ev e = some (r, hs)) :
    hs = [] ∧ ∃ opE args fn ceval ty, ev.functions.callOfLFunc e = some (opE, args, fn) ∧
      fn.concreteEval = some ceval ∧ opConsistent ev.functions opE = true ∧
      ceval e.metadata opE.opTy? args = some r ∧ LExpr.typeCheck [] e = some ty ∧
      LExpr.typeCheckWith ev.functions [] r = some ty ∧
      ∀ p ∈ LExpr.freeVars r, ∃ a ∈ args, p ∈ LExpr.freeVars a := by
  simp only [evalRule, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨opE, args, fn⟩, hcall, ceval, hce, h⟩ := h
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  split at h
  · cases h
  rename_i hchk
  simp only [not_or, Bool.not_eq_false] at hchk
  obtain ⟨r', hev, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  rename_i htw
  split at h
  · cases h
  rename_i hfv
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at htw
  simp only [Bool.not_eq_false, List.all_eq_true, List.contains_iff_mem,
    List.mem_flatMap] at hfv
  exact ⟨rfl, opE, args, fn, ceval, ty, hcall, hce, hchk.2, hev, hty, htw, hfv⟩

/-- An operator annotated consistently with the table (`opConsistent`) is annotated with the
    instance of its function's type at some substitution. -/
private theorem opConsistent_instTy {F : Lambda.Factory CoreLParams} {m : ExpressionMetadata}
    {name : CoreIdent} {ty : Option LMonoTy} {fn : LFunc CoreLParams}
    (hfn : F[name.name]? = some fn) (h : opConsistent F (.op m name ty) = true) :
    ∃ S, ty = some (fn.instTy S) := by
  simp only [opConsistent] at h
  split at h
  · rename_i m' name' ty' heq
    simp only [LExpr.op.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    rw [hfn] at h
    simp only at h
    split at h
    · rename_i S _
      refine ⟨S, ?_⟩
      rw [beq_iff_eq] at h
      rw [h, sigOf, subst_mkArrow']
      rfl
    · cases h
  · cases h

/-- **The evaluator's result denotes the call**, for a closed call typed at `ty` whose operator
    is annotated consistently with the table, when the result is typed at `ty` too and the call
    and the result are `ctorsIn` in the table (`LExpr.CtorsIn`). -/
private theorem denote_eval {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc} (hI : Factory.InterpConsistent tc op F) {e opE r : Expression.Expr}
    {args : List Expression.Expr} {fn : LFunc CoreLParams} {ceval : ConcreteEval CoreLParams}
    {md : ExpressionMetadata} {ty : LMonoTy}
    (hcall : F.callOfLFunc e = some (opE, args, fn)) (hce : fn.concreteEval = some ceval)
    (hoc : opConsistent F opE = true) (hev : ceval md opE.opTy? args = some r)
    (he : LExpr.HasTypeA [] e ty) (hr : LExpr.HasTypeA [] r ty)
    (heG : e.CtorsIn F) (hrG : r.CtorsIn F)
    (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) :
    LExpr.denote tc op fv vt .nil r ty hr = LExpr.denote tc op fv vt .nil e ty he := by
  obtain ⟨argTys, ty_op, m, name, h_args, hty_op, h_callee, h_denote_e⟩ :=
    callOfLFunc_denote tc op fv (vt := vt) hcall he
  obtain ⟨_, _, _, h_callee', h_get⟩ := Factory.callOfLFunc_getElem? hcall
  rw [h_callee] at h_callee'
  cases h_callee'
  obtain ⟨S, hS⟩ := opConsistent_instTy h_get (h_callee ▸ hoc)
  cases hS
  have h_len : argTys.length = ((fn.inputs.map Prod.snd).map (LMonoTy.subst S)).length := by
    simp only [List.length_map]
    exact (h_args.length_eq.symm.trans (Factory.callOfLFunc_arity hcall)).trans
      (List.length_map _).symm
  have ⟨h_τ_eq, h_argTys_eq⟩ := LMonoTy.mkArrow'_injective h_len (hty_op.symm.trans rfl)
  have h_fn_mem : name.name ∈ F := Factory.getElem?_some_implies_mem h_get
  have h_fn_eq : F[name.name] = fn := Factory.getElem?_some_getElem h_get
  have h_ice := h_fn_eq ▸ hI.2 name.name h_fn_mem ceval (h_fn_eq ▸ hce)
  subst h_τ_eq h_argTys_eq
  rw [h_callee] at hev
  have h_ice_inst := h_ice vt fv md S args r hev (heG.callOfLFunc_args hcall) hrG h_args hr
  have h_fn_name : fn.name.name = name.name := Factory.getElem?_name h_get
  rw [h_denote_e, h_ice_inst, h_fn_name]
  congr 1
  grind

public section

/-- **The evaluation rule is sound** in every model consistent with the table's evaluators. -/
theorem evalRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (EvalEnv.Model F) evalRule := by
  intro ev tc op ⟨hF, hI⟩ e r _ h
  obtain ⟨rfl, opE, args, fn, ceval, ty, hcall, hce, hoc, hev, hty, htw, hfv⟩ := evalRule_apply h
  rw [hF] at hcall hoc htw
  simp only [LExpr.typeCheckWith] at htw
  split at htw
  case isFalse => cases htw
  rename_i hops
  have he0 : LExpr.HasTypeA [] e ty := LExpr.typeCheck_to_HasTypeA hty
  have hr0 : LExpr.HasTypeA [] r ty := LExpr.typeCheck_to_HasTypeA htw
  have hlce := HasTypeA_nil_lcAt he0
  have hlcr := HasTypeA_nil_lcAt hr0
  -- At any bound-variable types, the call has the type `ty` and so does the result.
  have htyped : ∀ Δ τ, LExpr.HasTypeA Δ e τ → τ = ty ∧ LExpr.HasTypeA Δ r τ := by
    intro Δ τ he
    have hτ := HasTypeA_unique he (HasTypeA_weaken he0 hlce)
    subst hτ
    exact ⟨rfl, HasTypeA_weaken hr0 hlcr⟩
  refine ⟨fun _ => ⟨opsConsistent_sound hops, by simp⟩, fun p hp => ?_, by simp,
    fun _ Δ τ he => ⟨(htyped Δ τ he).2, by simp⟩, fun hoe Δ τ he hr fv vt bv _ => ?_⟩
  · obtain ⟨a, ha, hpa⟩ := hfv p hp
    exact callOfLFunc_freeVars hcall ha hpa
  · obtain ⟨rfl, -⟩ := htyped Δ τ he
    rw [denote_irrel_of_lcAt tc op fv vt hlcr hr hr0 bv .nil,
      denote_irrel_of_lcAt tc op fv vt hlce he he0 bv .nil]
    exact denote_eval hI hcall hce hoc hev he0 hr0 hoe.ctorsIn
      (opsConsistent_sound hops).ctorsIn fv vt

/-- The evaluation theory's rules are sound in every model consistent with the table's
    evaluators. -/
theorem evaluationRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ evaluationRules, CondRule.Sound F (EvalEnv.Model F) r := by
  intro r hr
  simp only [evaluationRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact evalRule_sound F

/-- **The evaluation theory's model condition holds** for the function table it is built from,
    in every model consistent with the table's evaluators. -/
theorem EvalEnv.ofFactory_model {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc} (hI : Factory.InterpConsistent tc op F) :
    EvalEnv.Model F (EvalEnv.ofFactory F) tc op :=
  ⟨rfl, hI⟩

end -- public section

end Core.ContextualRewrite
