/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InternalNamesSubset
import Strata.Languages.Core.ExpressionsProps
import all Strata.Languages.Core.NameSets
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Identifiers
import all Strata.Languages.Core.Procedure
import all Strata.Util.Name

/-! # `old` names are not internal

The name `CoreIdent.mkOld n` of the pre-state copy of a variable does not start with the
internal-name marker (`Strata.Name.internalMarker`). -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Program.InternalNames

variable {N : Expression.Ident → Bool}

/-- An `old` name is not internal. -/
private theorem mkOld_not_internal (n : String) :
    Strata.Name.isInternal (CoreIdent.mkOld n).name = Bool.false := by
  rw [show Strata.Name.isInternal (CoreIdent.mkOld n).name =
      decide (Strata.Name.internalMarker.toList <+: (CoreIdent.mkOld n).name.toList) from
    Bool.eq_iff_iff.2 (by simp [Strata.Name.isInternal, String.startsWith_string_iff]),
    decide_eq_false_iff_not]
  simp [CoreIdent.mkOld, CoreIdent.oldStr, Strata.Name.internalMarker, List.cons_prefix_cons]

end Core.Specification.Analysis.WPPipeline

end -- public section
