/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.ProgramType
meta import Strata.Transform.Simplify
meta import StrataTest.Languages.Core.Tests.TestUtil

/-! # A datatype declared after a procedure

The contextual-rewrite phase works over the program's table (`Simplify.programFactory`), which
registers the constructors of every datatype of the program. The entry of a procedure sees only
the table of the declarations before it (`Program.factoryBeforeProcedure`). Here the datatype `D`
is declared after the procedure `P`, and the program type-checks. The value `C()` of `D` names a
constructor of the program's table (`LConst.ctorsIn`) but not of `P`'s entry table, so the gate
`ExtrasModeled` of the phase's entry theorems (`contextualRewritePhase_assertValid_fromEntry`)
asks for consistency with the evaluators at the program's table itself (`ExtrasModeled.evals`),
not through the entry's table. -/

meta section

open Strata
open Core.TestUtil (translateWithMetaData)

namespace ContextualRewriteLateDatatype

private def pgm : StrataDDM.Program :=
#strata
program Core;
procedure P(x : int, out y : int) { y := x; };
datatype D { C() };
#end

private def prog : Core.Program := translateWithMetaData pgm

-- The program type-checks.
#guard match Core.typeCheck .quiet prog with
  | .ok _ => true
  | .error _ => false

/-- The value `C()` of the datatype `D`. -/
private def cval : Lambda.LConst := .dataConst "C" [] (.tcons "D" []) #[]

/-- The phase's table, from the verifier's initial table. -/
private def programTable? : Option (Lambda.Factory Core.CoreLParams) :=
  let s := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ((Core.Simplify.programFactory prog).run).run s with
  | (.ok F, _) => some F
  | (.error _, _) => none

-- `C()` names a constructor of the program's table, but not of `P`'s entry table.
#guard (programTable?.map cval.ctorsIn) == some true
#guard cval.ctorsIn (prog.factoryBeforeProcedure "P") == false

end ContextualRewriteLateDatatype

end
