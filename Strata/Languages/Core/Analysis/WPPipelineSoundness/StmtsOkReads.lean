/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Statement

/-! # The expressions `StmtsOk` reads

`StmtsOk` constrains every expression that `stmtsCollect (fun e => [e]) (fun _ => [])` collects
from a body. `readsOf` and `readsOfB` name that collection for a statement and for a list of
statements.

Key definitions: `readsOf`, `readsOfB`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda

/-- The expressions `StmtsOk` reads of a statement: every expression of the statement and of the
    statements nested in it, as `stmtCollect` collects them. -/
abbrev readsOf (s : Statement) : List Expression.Expr :=
  stmtCollect (fun e : Expression.Expr => [e]) (fun _ : LMonoTy => ([] : List Expression.Expr)) s

/-- The expressions `StmtsOk` reads of a list of statements: every expression of its statements
    and of the statements nested in them, as `stmtsCollect` collects them. -/
abbrev readsOfB (ss : Statements) : List Expression.Expr :=
  stmtsCollect (fun e : Expression.Expr => [e]) (fun _ : LMonoTy => ([] : List Expression.Expr)) ss

end Core.Specification.Analysis.WPPipeline

end -- public section
