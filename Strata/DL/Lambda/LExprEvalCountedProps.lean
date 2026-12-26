/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprEvalCounted
import all Strata.DL.Lambda.LExprEvalCounted
import all Strata.DL.Lambda.LExprEval

/-! # Properties of the evaluator with a step budget

Key theorems: `LExpr.evalCounted_some`, a run of `LExpr.evalCounted` that finishes within its
budget returns the value and result `LExpr.eval` returns on the same fuel. -/

namespace Lambda

open Strata.DL.Util (FuncAttr)

public section

namespace LExpr

variable {TBase : LExprParams} [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta]
  [Traceable EvalProvenance TBase.Metadata]

mutual
/-- Agreement with `eval`: when the counted evaluator finishes within its budget, the value and
    result it returns are those `eval` returns on the same fuel, factory, environment and
    expression. -/
theorem evalCounted_some {n b : Nat} {F : @Factory TBase} {env : Env TBase}
    {e v : LExprM TBase} {r : EvalResult} {b' : Nat}
    (h : evalCounted n b F env e = some (v, r, b')) : eval n F env e = (v, r) := by
  match b, n, h with
  | 0, _, h => simp [evalCounted] at h
  | _ + 1, 0, h =>
    unfold evalCounted at h
    unfold eval
    split <;> rename_i hv <;> simp only [hv, ↓reduceIte] at h <;> cases h <;> rfl
  | b + 1, n + 1, h =>
  unfold evalCounted at h
  unfold eval
  simp only at h ⊢
  split <;> rename_i hv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
  · cases h; rfl
  split <;> rename_i hc <;> simp only [hc] at h
  · rename_i op args lf
    split <;> rename_i hs <;> simp only [hs] at h
    · exact evalShortCircuitCounted_some h
    rcases ha : evalArgsCounted n b F env args with _ | ⟨ar, b1⟩ <;> simp only [ha] at h
    · cases h
    obtain rfl := evalArgsCounted_some ha
    simp only [Option.get_eq_getD (fallback := op), dite_eq_ite] at h ⊢
    cases h1 : FuncAttr.findInlineIfConstr lf.attr <;>
      cases h2 : FuncAttr.findEvalIfConstr lf.attr <;>
      cases h3 : FuncAttr.findEvalIfValue lf.attr <;> simp only [h1, h2, h3] at h ⊢
    all_goals repeat' (split <;> rename_i hs <;>
      try simp only [hs, Bool.false_eq_true, ↓reduceIte] at h)
    all_goals first
      | (cases h; rfl)
      | (obtain ⟨⟨v1, r1, b2⟩, hx, hq⟩ := Option.map_eq_some_iff.1 h
         rw [evalCounted_some hx]
         cases hq
         rfl)
  · exact evalCoreCounted_some h
termination_by (4 * n + 4, 0)
decreasing_by all_goals (simp_wf; omega)

/-- When `evalArgsCounted` finishes, its results are `eval` applied to each argument. -/
private theorem evalArgsCounted_some {n b : Nat} {F : @Factory TBase} {env : Env TBase}
    {args : List (LExprM TBase)} {vs : List (LExprM TBase × EvalResult)} {b' : Nat}
    (h : evalArgsCounted n b F env args = some (vs, b')) :
    vs = args.map (fun a => eval n F env a) := by
  match args, h with
  | [], h =>
    unfold evalArgsCounted at h
    cases h
    rfl
  | a :: rest, h =>
  unfold evalArgsCounted at h
  obtain ⟨⟨v1, r1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨vs1, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  rw [List.map_cons, evalCounted_some h1, evalArgsCounted_some h2]
termination_by (4 * n + 5, args.length)
decreasing_by all_goals (simp_wf; omega)

/-- When `evalCoreCounted` finishes, its value and result are those of `evalCore`. -/
private theorem evalCoreCounted_some {n b : Nat} {F : @Factory TBase} {env : Env TBase}
    {e v : LExprM TBase} {r : EvalResult} {b' : Nat}
    (h : evalCoreCounted n b F env e = some (v, r, b')) : evalCore n F env e = (v, r) := by
  unfold evalCoreCounted at h
  unfold evalCore
  split at h
  all_goals first
    | (cases h; rfl)
    | exact evalAppCounted_some h
    | exact evalEqCounted_some h
    | exact evalIteCounted_some h
    | (split at h <;> rename_i heq <;> simp only <;> cases h <;> rfl)
    | (simp only [LocEnv.read]
       split at h <;> rename_i heq <;> simp only [heq] <;> cases h <;> rfl)
termination_by (4 * n + 7, 0)
decreasing_by all_goals (simp_wf; omega)

/-- When `evalShortCircuitCounted` finishes, its value and result are those of
    `evalShortCircuit`. -/
private theorem evalShortCircuitCounted_some {n b : Nat} {F : @Factory TBase} {env : Env TBase}
    {e op a : LExprM TBase} {rest : List (LExprM TBase)} {ceval : ConcreteEval TBase}
    {v : LExprM TBase} {r : EvalResult} {b' : Nat}
    (h : evalShortCircuitCounted n b F env e op a rest ceval = some (v, r, b')) :
    evalShortCircuit n F env e op a rest ceval = (v, r) := by
  unfold evalShortCircuitCounted at h
  unfold evalShortCircuit
  obtain ⟨⟨v1, r1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [evalCounted_some h1]
  simp only at h ⊢
  split at h <;> rename_i heq <;> simp only [heq]
  · obtain ⟨⟨v2, r2, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [evalCounted_some h2]
  · obtain ⟨⟨vs, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [evalArgsCounted_some h2, List.map_map]
    rfl
termination_by (4 * n + 6, 0)
decreasing_by all_goals (simp_wf; omega)

/-- When `evalIteCounted` finishes, its value and result are those of `evalIte`. -/
private theorem evalIteCounted_some {n b : Nat} {F : @Factory TBase} {env : Env TBase}
    {m : TBase.Metadata} {c t f v : LExprM TBase} {r : EvalResult} {b' : Nat}
    (h : evalIteCounted n b F env m c t f = some (v, r, b')) :
    evalIte n F env m c t f = (v, r) := by
  unfold evalIteCounted at h
  unfold evalIte
  obtain ⟨⟨c1, r1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [evalCounted_some h1]
  simp only at h ⊢
  split at h
  · obtain ⟨⟨v2, r2, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [evalCounted_some h2]
  · obtain ⟨⟨v2, r2, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [evalCounted_some h2]
  · obtain ⟨⟨v2, r2, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨v3, r3, b3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [evalCounted_some h2, evalCounted_some h3]
    split <;> simp_all
termination_by (4 * n + 6, 0)
decreasing_by all_goals (simp_wf; omega)

/-- When `evalEqCounted` finishes, its value and result are those of `evalEq`. -/
private theorem evalEqCounted_some {n b : Nat} {F : @Factory TBase} {env : Env TBase}
    {m : TBase.Metadata} {e1 e2 v : LExprM TBase} {r : EvalResult} {b' : Nat}
    (h : evalEqCounted n b F env m e1 e2 = some (v, r, b')) :
    evalEq n F env m e1 e2 = (v, r) := by
  unfold evalEqCounted at h
  unfold evalEq
  obtain ⟨⟨v1, r1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨v2, r2, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  rw [evalCounted_some h1, evalCounted_some h2]
  simp only at h ⊢
  split at h <;> rename_i heq <;> rw [heq] <;> cases h <;> rfl
termination_by (4 * n + 6, 0)
decreasing_by all_goals (simp_wf; omega)

/-- When `evalAppCounted` finishes, its value and result are those of `evalApp`. -/
private theorem evalAppCounted_some {n b : Nat} {F : @Factory TBase} {env : Env TBase}
    {e e1 e2 v : LExprM TBase} {r : EvalResult} {b' : Nat}
    (h : evalAppCounted n b F env e e1 e2 = some (v, r, b')) :
    evalApp n F env e e1 e2 = (v, r) := by
  unfold evalAppCounted at h
  unfold evalApp
  obtain ⟨⟨v1, r1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨v2, r2, b2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  rw [evalCounted_some h1, evalCounted_some h2]
  simp only at h ⊢
  split at h
  · split at h <;> rename_i hq <;> simp only [hq, Bool.false_eq_true, ↓reduceIte]
    · cases h; rfl
    · obtain ⟨⟨v3, r3, b3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      rw [evalCounted_some h3]
  · rename_i hna
    split
    · exact (hna _ _ _ _ rfl).elim
    split at h <;> rename_i hq <;> simp only [hq, Bool.false_eq_true, ↓reduceIte]
    · cases h; rfl
    · obtain ⟨⟨v3, r3, b3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      rw [evalCounted_some h3]
termination_by (4 * n + 6, 0)
decreasing_by all_goals (simp_wf; omega)
end

end LExpr

end -- public section

end Lambda
