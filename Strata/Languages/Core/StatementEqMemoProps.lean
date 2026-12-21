/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.StatementEqMemo

/-! # Properties of the memoized equality of Core statements

Key theorems:

* `exprEqM_decide` — the memoized equality decision of two Core expressions, run from any
  cache, decides `a = b` as `decide (a = b)` does;
* `Statements.decide_decEqMemo` — `Statements.decEqMemo` decides `xs = ys` as
  `decide (xs = ys)` does. -/

namespace Core

public section

/-- The memoized equality decision of two Core expressions, run from any cache `c`, decides
    as `decide (a = b)` does. -/
theorem exprEqM_decide (a b : Expression.Expr) (c : Strata.PtrPairCache.PtrPairCache _) :
    @decide (a = b) ((exprEqM a b).run' c) = decide (a = b) :=
  congrArg (@decide _) (Subsingleton.elim _ _)

/-- The memoized structural equality decision of two lists of Core statements decides as
    `decide (xs = ys)` does. -/
theorem Statements.decide_decEqMemo (xs ys : List Statement) :
    @decide (xs = ys) (Statements.decEqMemo xs ys) = decide (xs = ys) :=
  congrArg (@decide _) (Subsingleton.elim _ _)

end -- public section

end Core
