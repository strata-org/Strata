/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

import all Strata.DL.Imperative.Cmd
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Transform.WP.WPOutOps
public import Strata.Transform.Passive.CoreTyped
public import Strata.Transform.Passive.WellTyped
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LTy

/-! # Declared types of a concatenation

`Statements.AllDeclTys` of a concatenation holds exactly when it holds of both parts
(`Statements.allDeclTys_append`).

Key theorem: `Statements.allDeclTys_append`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Imperative.WP Lambda

public section

/-- Every type a concatenation declares satisfies `P` (`Statements.AllDeclTys`) exactly when
    every type each part declares does. -/
theorem Statements.allDeclTys_append {P : LTy → Prop} :
    ∀ a b : List Statement,
      Statements.AllDeclTys P (a ++ b) ↔ Statements.AllDeclTys P a ∧ Statements.AllDeclTys P b
  | [], _ => by simp [Statements.AllDeclTys]
  | s :: a, b => by simp [Statements.AllDeclTys, Statements.allDeclTys_append a b, and_assoc]

end -- public section

end Core.Specification.Analysis.WPPipeline
