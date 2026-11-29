/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # Counterexample lifting through a front end's external-call marker

A front end that models code Strata does not see places the marker `assume true` labelled with
`Core.externalAssumePrefix` right after a call to the procedure that models it. The lift maps a
counterexample back through every pipeline phase and through no such model, so a counterexample
on a path through the marker is `unknown` in every CEL mode, `gating` included, and its SARIF
`counterexampleStatus` is `unknown`. Without the marker the same counterexample fails, and its
status is `genuine`. -/

namespace Strata.ExternalCallMarkerCELTest

/-- `ext` has no postcondition, so its contract allows every `int`; the label `extm` is replaced
    by an external-call marker label (`mark`), which the concrete syntax cannot write. -/
def pgm :=
#strata
program Core;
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

/-- For each CEL mode and each of `--vcgen symbolic` and `wp`, the verdict of `y_nonneg` in
    deductive verification, with the program marked (`mark`) when `marked`, and the SARIF
    counterexample status of the run with SARIF output (`-` when it reports none). -/
def printVerdicts (marked : Bool) : IO Unit := do
  let program ← IO.ofExcept (strataProgramToCore pgm.program)
  let program := if marked then mark program else program
  for cel in [Core.CELMode.off, .advisory, .gating] do
    for vcgen in [Core.VCGenMode.symbolic, .wp] do
      let opts : Core.VerifyOptions := { Core.VerifyOptions.quiet with vcgen, celMode := some cel }
      let verdict ← (Core.verifyProgram program opts).toIO IO.userError
      let sarif ← (Core.verifyProgram program { opts with outputSarif := true }).toIO IO.userError
      let status := sarif.toList.map fun r =>
        (r.sourceCounterexampleProperties.map (·.1)).getD "-"
      IO.println s!"{repr cel} {repr vcgen}: \
        {verdict.toList.map fun r => r.formatOutcome} {status}"

/--
info: Core.CELMode.off Core.VCGenMode.symbolic: [❓ unknown] [-]
Core.CELMode.off Core.VCGenMode.wp: [❓ unknown] [-]
Core.CELMode.advisory Core.VCGenMode.symbolic: [❓ unknown] [unknown]
Core.CELMode.advisory Core.VCGenMode.wp: [❓ unknown] [unknown]
Core.CELMode.gating Core.VCGenMode.symbolic: [❓ unknown (counterexample not confirmed)] [unknown]
Core.CELMode.gating Core.VCGenMode.wp: [❓ unknown (counterexample not confirmed)] [unknown]
-/
#guard_msgs in
#eval printVerdicts true

/--
info: Core.CELMode.off Core.VCGenMode.symbolic: [❌ fail] [-]
Core.CELMode.off Core.VCGenMode.wp: [❌ fail] [-]
Core.CELMode.advisory Core.VCGenMode.symbolic: [❌ fail] [genuine]
Core.CELMode.advisory Core.VCGenMode.wp: [❌ fail] [genuine]
Core.CELMode.gating Core.VCGenMode.symbolic: [❌ fail] [genuine]
Core.CELMode.gating Core.VCGenMode.wp: [❌ fail] [genuine]
-/
#guard_msgs in
#eval printVerdicts false

/-! ## A counterexample that does not take the call

Under `--vcgen wp` the marker of a call on one branch stays in the obligation under that branch's
reach condition (`markerGuards`). A counterexample of `x_pos` takes the branch without the call
(`b` false), so the external-call check does not demote it: under `gating` it fails, and its SARIF
`counterexampleStatus` is `genuine`. -/

/-- The external-call marker on the branch of `b`, written with its reserved label. -/
def branchPgm :=
#strata
program Core;
procedure ext (out r : int);
procedure p (b : bool, out y : int, out x : int) {
  if (b) { call ext(out y); assume [$__externalAssume_0]: true; x := 1; } else { x := 0; }
  assert [x_pos]: int.gt(x, 0);
};
#end

/-- The verdict of `x_pos` and its SARIF counterexample status under `--vcgen wp --cel-mode
    gating`, from the run with SARIF output. -/
def printBranch : IO Unit := do
  let program ← IO.ofExcept (strataProgramToCore branchPgm.program)
  let opts : Core.VerifyOptions :=
    { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating, outputSarif := true }
  for r in ← (Core.verifyProgram program opts).toIO IO.userError do
    IO.println s!"{r.obligation.label}: {r.formatOutcome} \
      {(r.sourceCounterexampleProperties.map (·.1)).getD "-"}"

/-- info: x_pos: ❌ fail genuine -/
#guard_msgs in
#eval printBranch

end Strata.ExternalCallMarkerCELTest
