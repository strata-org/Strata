/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.LExprTGroundProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprTGroundProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps

/-! # Resolution keeps the value of an expression

Evaluation annotates every free variable of an expression with the sort of its stored value,
so the annotations an expression gives its free variables do not change its value
(`LExpr.denoteEval_eraseFvarTys`). Resolving an expression whose operators and binders carry
ground annotations changes nothing else (`LExpr.resolve_unresolved_eraseFvarTys`), so it keeps
the value of the expression in every store (`LExpr.denoteEval_resolve`).

Key theorems: `LExpr.denoteEval_eraseFvarTys`, `LExpr.denoteEval_resolve`.
-/

namespace Lambda

public section

variable {T : LExprParams}

namespace LExpr

/-- Annotating the free variables of `e` with annotations defined on each of them gives the same
expression whatever annotations `e` gives them. -/
private theorem annotateFvars_eraseFvarTys {ann : Identifier T.IDMeta → Option LMonoTy}
    (e : LExpr T.mono) (h : ∀ x ∈ LExpr.getVars e, (ann x).isSome) :
    e.eraseFvarTys.annotateFvars ann = e.annotateFvars ann := by
  induction e with
  | fvar m x ty =>
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h x (by simp [LExpr.getVars]))
    simp [eraseFvarTys, annotateFvars, ht]
  | _ => simp_all [eraseFvarTys, annotateFvars, LExpr.getVars]

variable [DecidableEq T.IDMeta]

/-- **The annotations of free variables do not change the value of an expression.** -/
theorem denoteEval_eraseFvarTys (M : ModeledFactory T) (σ : ValStore T) (e : LExpr T.mono) :
    e.eraseFvarTys.denoteEval M σ = e.denoteEval M σ := by
  have hv := getVars_eraseFvarTys e
  refine Option.ext fun v => ?_
  rw [denoteEval_eq_some_iff, denoteEval_eq_some_iff, ValStore.Defines, ValStore.Defines, hv]
  refine and_congr_right fun hd => ?_
  have ha : e.eraseFvarTys.annotateFvars σ.ann = e.annotateFvars σ.ann :=
    annotateFvars_eraseFvarTys e fun x hx => by
      obtain ⟨w, hw, -⟩ := hd x hx
      simp [ValStore.ann, hw]
  have hval : ∀ (a b : LExpr T.mono) (hab : a = b) τ ha hb,
      (letI := M.model.allInhabited
       LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp) M.tyVarVal .nil
         a τ ha) =
      (letI := M.model.allInhabited
       LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp) M.tyVarVal .nil
         b τ hb) := by
    intro a b hab
    subst hab
    intros
    rfl
  constructor
  · rintro ⟨τ, h₁, hg, rfl⟩
    exact ⟨τ, ha ▸ h₁, hg, by
      unfold denoteEvalResult
      congr 1
      exact hval _ _ ha τ _ _⟩
  · rintro ⟨τ, h₂, hg, rfl⟩
    exact ⟨τ, ha.symm ▸ h₂, hg, by
      unfold denoteEvalResult
      congr 1
      exact hval _ _ ha.symm τ _ _⟩

variable [Hashable T.IDMeta] [Std.ToFormat T.IDMeta] [HasGen T.IDMeta]

/-- **Resolution keeps the value of an expression** whose operators and binders are annotated
with types that have no type variable and no alias of the context (`AnnotsGround`): the output
of `LExpr.resolve`, under every substitution that absorbs the resolver's final one, has the
value of the input in every store. -/
theorem denoteEval_resolve {C : LContext T} {Env Env' : TEnv T.IDMeta}
    {e : LExpr T.mono} {et : LExprT T.mono}
    (h : LExpr.resolve C Env e = .ok (et, Env'))
    (h_envwf : TEnvWF Env)
    (h_fwf : FactorySigWF C.functions)
    (hg : e.AnnotsGround Env.context.aliases)
    (S : Subst)
    (hS : Subst.absorbs S Env'.stateSubstInfo.subst)
    (M : ModeledFactory T)
    (σ : ValStore T) :
    (unresolved (applySubstT et S)).denoteEval M σ = e.denoteEval M σ := by
  rw [← denoteEval_eraseFvarTys, resolve_unresolved_eraseFvarTys h h_envwf h_fwf hg S hS,
    denoteEval_eraseFvarTys]

end LExpr

end

end Lambda
