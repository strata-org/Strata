/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Runtime

/-! # Properties of the stores of a runtime

Equations between stores built by `RStore.update` and `RStore.project`. As `simp` lemmas they
keep a store in a normal form where its updates are sorted by variable and each variable is
updated once, and where projections are pushed through updates.

Key theorems: `RStore.update_update`, `RStore.update_comm`, `RStore.update_of_eq`,
`RStore.project_self`, `RStore.project_update_comm`, `RStore.update_project`.
-/

namespace Imperative.Monadic

public section

universe u v

variable {P : PureExpr.{u}} {R : Runtime.{u, v} P}

/-- Two updates of one variable are the later update. -/
theorem RStore.update_update {σ : RStore P R} {x : P.Ident} {v w : R.Val} :
    (σ.update x v).update x w = σ.update x w := by
  funext y
  simp only [RStore.update]
  split <;> rfl

/-- Projecting a store through itself is the store. -/
theorem RStore.project_self {σ : RStore P R} : σ.project σ = σ := by
  funext y
  simp only [RStore.project]
  cases h : σ y <;> simp

/-- An update by the value a variable holds is the store. -/
theorem RStore.update_of_eq {σ : RStore P R} {x : P.Ident} {w : R.Val} (h : σ x = some w) :
    σ.update x w = σ := by
  funext y
  simp only [RStore.update]
  split <;> simp_all

/-- Updates of two different variables commute. As a `simp` lemma it is a permutation, which
    `simp` applies only to bring the updates into its order of terms: the updates of a store are
    sorted by variable, so that the updates of one variable meet and `RStore.update_update`
    merges them. -/
theorem RStore.update_comm {σ : RStore P R} {x y : P.Ident} {a b : R.Val} (h : x ≠ y) :
    (σ.update x a).update y b = (σ.update y b).update x a := by
  funext z
  simp only [RStore.update]
  by_cases hx : z = x <;> by_cases hy : z = y <;> simp_all

/-- Projecting through `σ` commutes with an update of a variable `σ` defines. -/
theorem RStore.project_update_comm {σ τ : RStore P R} {x : P.Ident} {w : R.Val}
    (h : (σ x).isSome) : σ.project (τ.update x w) = (σ.project τ).update x w := by
  funext z
  simp only [RStore.project, RStore.update]
  by_cases hz : z = x <;> simp_all

/-- Projecting through an update of a variable the store already defines is projecting through
    the store. -/
theorem RStore.update_project {σ τ : RStore P R} {x : P.Ident} {w : R.Val} (h : (σ x).isSome) :
    (σ.update x w).project τ = σ.project τ := by
  funext z
  simp only [RStore.project, RStore.update]
  by_cases hz : z = x <;> simp_all

end

end Imperative.Monadic
