/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.StatementProps
public import Strata.Languages.Core.StatementCollectExprsAttr
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd

/-! # Per-constructor equations of the statement expression collectors

`Statement.collectExprs` lists a statement's user-facing expressions: the expression of an
assertion, check, assumption or cover, the value of an `init` or `set` (none for a nondeterministic
one), a call's input arguments, a block's statements' expressions, a conditional's guard then
its branches', and a loop's guard, measure and invariants then its body's. The equations are in
the simp set `collect_exprs`, together with `Statements.collectExprs_nil`,
`Statements.collectExprs_cons` and the unfolding of `Statements.allExprs`.

Key theorems (in `StatementProps`): `Statement.collectExprs_block`, `Statement.collectExprs_ite`,
`Statement.collectExprs_loop`, `Statements.collectExprs_append`. -/

public section

namespace Core

open Lambda Imperative

attribute [collect_exprs] Statements.allExprs Statements.collectExprs_nil
    Statements.collectExprs_cons
attribute [collect_exprs] Statement.collectExprs_assert Statement.collectExprs_check
  Statement.collectExprs_assume
  Statement.collectExprs_cover Statement.collectExprs_init Statement.collectExprs_set
  Statement.collectExprs_call Statement.collectExprs_block Statement.collectExprs_ite
  Statement.collectExprs_loop Statement.collectExprs_exit

end Core

end
