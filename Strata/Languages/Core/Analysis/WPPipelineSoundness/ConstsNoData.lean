/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
import Strata.Languages.Core.StatementCollectExprs

/-! # Soundness of the `--vcgen wp` pipeline: programs whose constants hold no datatype value

The type checker rejects every constant that holds a datatype value (`LExpr.inferConst`), while
its specification types such a constant from its sort alone. `ProgramConstsNoDataP` records that
no constant of a program's declarations, structured bodies and contracts holds a datatype value,
the fact type checking gives about the constants of its output.

Key definition: `ProgramConstsNoDataP`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda Imperative

public section

/-- **No constant of the program holds a datatype value** (`LConst.hasData`): neither in the
    expressions of a declaration (`Decl.ownExprs`) nor in the structured body, preconditions and
    postconditions of a procedure. -/
@[expose] def ProgramConstsNoDataP (p : Program) : Prop :=
  (∀ d ∈ p.decls, ∀ e ∈ d.ownExprs, ∀ c ∈ Lambda.LExpr.getConsts e, c.hasData = Bool.false) ∧
  ∀ q md ss opq, Decl.proc q md ∈ p.decls → q.body = .structured ss opq →
    ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
      q.spec.postconditions.values.map (·.expr),
      ∀ c ∈ Lambda.LExpr.getConsts e, c.hasData = Bool.false

end -- public section

end Core.Specification.Analysis.WPPipeline
