/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Languages.Core.Statement

/-! # The expressions of a statement list

The expressions `Statements.allExprs` collects from a statement list are those
`Statements.collectExprs` lists, in order (`blockExprs_eq_allExprs`). It is kept with the
soundness proofs rather than in `StatementProps.lean` because those proofs are its only users:
they state facts over `Statements.allExprs` and rewrite with it to use the `collectExprs`
equations.

Key theorems: `blockExprs_eq_allExprs`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core

/-- **The expressions `Statements.collectExprs` lists are those `Statements.allExprs`
    collects.** -/
theorem blockExprs_eq_allExprs (ss : Statements) :
    Statements.collectExprs ss = Statements.allExprs ss := (rfl)

end Core.Specification.Analysis.WPPipeline

end -- public section
