/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-! # The `collect_exprs` simp set

The simp set `collect_exprs` holds the per-constructor equations of `Statement.collectExprs` and
`Statements.collectExprs`. -/

public section

/-- The per-constructor equations of `Statement.collectExprs` and `Statements.collectExprs`. -/
register_simp_attr collect_exprs

end
