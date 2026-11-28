/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # A counterexample the fact recheck confirms, through a front end's external-call marker

`y_nonneg` fails at `y = -1`, and a quantified axiom the model satisfies keeps the
reconstruction gate from confirming it, so under `--cel-mode gating` the fact recheck
(`VCResult.factRecheck`) confirms it (z3, precise pruning). When the path goes through an
external-call marker (`Core.externalAssumePrefix`), the recheck's confirmation goes through the
same external phases as the rest of gating (`externalCallsAbstractedPhase`), so `y_nonneg` is
`❓ unknown` with SARIF status `unknown`; without the marker it is `❌ fail`, `genuine`. -/

namespace Strata.FactRecheckMarkerTest

/-- `ext` has no postcondition, so its contract allows every `int`; the label `extm` is replaced
    by an external-call marker label (`mark`), which the concrete syntax cannot write. -/
def pgm :=
#strata
program Core;
function f(x : int) : int;
axiom [fbit]: forall x : int :: f(x) == 0 || f(x) == 1;
procedure ext(x : int, out r : int);
procedure caller(x : int, out y : int)
{
  call ext(x, out y);
  assume [extm]: true;
  assert [y_nonneg]: int.ge(y, 0);
};
#end

/-- `p` with the assumption `extm` labelled as the external-call marker `$__externalAssume_0`. -/
def mark (p : Core.Program) : Core.Program :=
  let relabel : Core.Statement → Core.Statement
    | .cmd (.cmd (.assume "extm" e md)) =>
      .cmd (.cmd (.assume s!"{Core.externalAssumePrefix}0" e md))
    | s => s
  { p with decls := p.decls.map fun
    | .proc q md => .proc { q with body := match q.body with
        | .structured ss o => .structured (ss.map relabel) o
        | b => b } md
    | d => d }

/-- Under `--cel-mode gating`, z3 and precise pruning, each vcgen: the verdict of `y_nonneg`
    and its SARIF counterexample status, with the program marked (`mark`) when `marked`. -/
def printVerdicts (marked : Bool) : IO Unit := do
  let program ← IO.ofExcept (strataProgramToCore pgm.program)
  let program := if marked then mark program else program
  for vcgen in [Core.VCGenMode.symbolic, .wp] do
    let opts : Core.VerifyOptions := { Core.VerifyOptions.quiet with
      vcgen, solver := "z3", celMode := some .gating, removeIrrelevantAxioms := .Precise }
    let verdict ← (Core.verifyProgram program opts).toIO IO.userError
    let sarif ← (Core.verifyProgram program { opts with outputSarif := true }).toIO IO.userError
    let pick (rs : Core.VCResults) := rs.toList.filter (·.obligation.label == "y_nonneg")
    let status := (pick sarif).map fun r => (r.sourceCounterexampleProperties.map (·.1)).getD "-"
    IO.println s!"{repr vcgen}: {(pick verdict).map fun r => r.formatOutcome} {status}"

/--
info: Core.VCGenMode.symbolic: [❓ unknown (counterexample not confirmed)] [unknown]
Core.VCGenMode.wp: [❓ unknown (counterexample not confirmed)] [unknown]
-/
#guard_msgs in
#eval printVerdicts true

/--
info: Core.VCGenMode.symbolic: [❌ fail] [genuine]
Core.VCGenMode.wp: [❌ fail] [genuine]
-/
#guard_msgs in
#eval printVerdicts false

end Strata.FactRecheckMarkerTest
