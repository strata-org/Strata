/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.InterpreterEvalLazy
public import Strata.DL.Lambda.LExprEvalLazyProps
import Strata.Languages.Core.InterpreterDomainProps

/-! # `evalBoundedLazy` against `evalBounded`

`evalBoundedLazy` returns each value `evalBounded` returns (`evalBoundedLazy_of_evalBounded`).
Each value it returns passes `evalBounded`'s domain, operator and type checks, is a value
(`isValue`), and is the term `Lambda.LExpr.eval` returns, as a `.value _`, at the same fuel
(`evalBoundedLazy_sound`). -/

namespace Core

open Imperative Lambda

public section

/-- `evalBoundedLazy` returns `v` exactly when `e` passes `evalTypedDomain`,
    `Lambda.LExpr.evalLazy` reduces `e` at the fuel to the fully-decided value `v`, `v` type
    checks against the factory (`typeCheckWith`), and `e` passes `evalOpsChecked`. -/
theorem evalBoundedLazy_eq_some_iff {n : Nat} {F : Lambda.Factory CoreLParams}
    {σr : RStore Expression} {e v : Expression.Expr} :
    evalBoundedLazy n F σr e = some v ↔
      evalTypedDomain σr e = true ∧ LExpr.evalLazy n F σr e = (v, .value true) ∧
        (v.typeCheckWith F []).isSome = true ∧ evalOpsChecked F σr e = true := by
  unfold evalBoundedLazy
  split
  · split
    · split <;> grind
    · simp_all only [Bool.and_eq_true, imp_false, reduceCtorEq, and_true, false_and, and_false]
  · simp_all only [Bool.and_eq_true, not_and, Bool.not_eq_true, reduceCtorEq, false_iff,
      Bool.false_eq_true, and_false, not_false_eq_true, implies_true]

/-- **Completeness:** `evalBoundedLazy` returns each value `evalBounded` returns. -/
theorem evalBoundedLazy_of_evalBounded {n : Nat} {F : Lambda.Factory CoreLParams}
    {σr : RStore Expression} {e v : Expression.Expr} (h : evalBounded n F σr e = some v) :
    evalBoundedLazy n F σr e = some v := by
  obtain ⟨h1, h2, h3, h4⟩ := evalBounded_eq_some_iff.1 h
  exact evalBoundedLazy_eq_some_iff.2 ⟨h1, LExpr.evalLazy_valueTrue_of_eval h2, h3, h4⟩

/-- **Soundness:** a value `evalBoundedLazy` returns passes `evalBounded`'s domain, operator and
    type checks, is a value (`isValue`), and is the term `Lambda.LExpr.eval` returns at the same
    fuel, as a `.value _`. -/
theorem evalBoundedLazy_sound {n : Nat} {F : Lambda.Factory CoreLParams}
    {σr : RStore Expression} {e v : Expression.Expr} (h : evalBoundedLazy n F σr e = some v) :
    evalTypedDomain σr e = true ∧ evalOpsChecked F σr e = true ∧
      (v.typeCheckWith F []).isSome = true ∧ LExpr.isValue F v = true ∧
      ∃ b, LExpr.eval n F σr e = (v, .value b) := by
  obtain ⟨h1, h2, h3, h4⟩ := evalBoundedLazy_eq_some_iff.1 h
  obtain ⟨hv, b, hb⟩ := evalLazy_value_sound h2
  exact ⟨h1, h4, h3, hv, b, hb⟩

end -- public section

end Core
