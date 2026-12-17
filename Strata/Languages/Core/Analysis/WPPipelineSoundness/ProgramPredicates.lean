/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Program

/-! # The function names declarations add to a runtime factory

`declsFuncNames ds` lists the names of the functions the declarations `ds` add to a runtime
factory; it is `Program.funcNames` of a program with those declarations
(`declsFuncNames_eq_funcNames`).

Key definition: `declsFuncNames`.
Key theorem: `declsFuncNames_eq_funcNames`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda

public section

/-- The names of the functions the declarations `ds` add to a runtime factory: the functions
    they declare and those generated for the datatypes they declare (`Decl.funcNames`). -/
@[expose] def declsFuncNames (ds : List Decl) : List String :=
  (ds.flatMap Decl.funcNames).map (·.name)

/-- `declsFuncNames ds` is `Program.funcNames` of a program with the declarations `ds`. -/
theorem declsFuncNames_eq_funcNames (p : Program) (ds : List Decl) :
    ({ p with decls := ds } : Program).funcNames = declsFuncNames ds := by
  simp [Program.funcNames, declsFuncNames, List.map_flatMap]

end

end Core.Specification.Analysis.WPPipeline
