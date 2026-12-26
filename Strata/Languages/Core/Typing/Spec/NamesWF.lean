/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Statement
public import Strata.Languages.Core.Procedure
public import Strata.Languages.Core.Function

/-! ## Name conditions on programs

The conditions on the names a program uses that the typing relation
(`ProgramWellTyped`) does not state: program-wide distinctness, and freshness against the
identifiers of the context. `ProgramNamesWF` collects them for a program.

A variable may have the name of a function or constant: the expressions tell the two apart (a
function is an operator, a variable a free variable), so the variable shadows the function in
its scope. The back end, which puts both in one namespace, renames such variables apart first
(`Core.separateVarNamesPipelinePhase`). -/

open Lambda

public section

namespace Core

namespace TypeSpec

open Lambda Imperative

/-- The names in program `P` are valid in a context `C`: all declared names are distinct and
    none is an identifier of `C`. -/
def ProgramNamesWF (C : LContext CoreLParams) (P : Program) : Prop :=
  P.getNames.Nodup ∧ (∀ n ∈ P.getNames, n.name ∉ C.idents)

end TypeSpec
end Core

end -- public section
