/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # The obligation program's contracts

The soundness of a lifted counterexample (`verify_counterexample_sound`) assumes that the
obligation program has no procedure contract (`Program.ContractFree`). Obligation extraction
refuses a program with a procedure contract (`ObligationExtraction.procedureStatements`,
`extractLinkedObligations_contractFree`), so no counterexample of such a program reaches the
lift: `addContract` runs after the default order,
gives `Q` a free postcondition while claiming to preserve every fact, and the run is refused
under `--vcgen wp`; under `--vcgen symbolic`, whose output has no `Q`, `bad` fails as without
the phase. -/

namespace Strata.CounterexampleContractFreeTest

private def pgm :=
#strata
program Core;
procedure P(x : int) {
  assert [bad]: int.gt(x, 0);
};
procedure Q(x : int) {
  var y : int := x;
};
#end

/-- A phase that gives every procedure the free postcondition `true`, claiming to preserve every
    fact. -/
private def addContract : Core.PipelinePhase :=
  Core.unchangedLabelCexLink <| Core.modelPreservingPipelinePhase "addContract"
    (preserves := Core.ProgramFactSet.ofList Core.ProgramFact.all) fun p =>
      let post : Imperative.Check Core.Expression := { expr := Imperative.HasBool.tt, attr := .Free }
      let add (q : Core.Procedure) : Core.Procedure :=
        let spec := { q.spec with postconditions := q.spec.postconditions.insert "post" post }
        { q with spec }
      pure (true, { p with decls := p.decls.map fun
        | .proc q md => .proc (if q.header.name.1 == "Q" then add q else q) md
        | d => d })

/-- The verdict of `bad` under `--cel-mode gating`, with and without `addContract` at the end of
    the default order, each VC generator; the reason a refused run is refused. -/
private def report : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let o := { Core.VerifyOptions.quiet with vcgen := v, celMode := some .gating }
    for extra in [false, true] do
      let phases := Core.corePipelinePhases o ++ (if extra then [addContract] else [])
      try
        let rs ← Core.verify pgm (options := o)
          (pipeline := (Core.ValidatedPipeline.ofList phases).toOption)
        for r in rs do
          IO.println s!"{repr v} {extra}: {r.formatOutcome}"
      catch e =>
        let why := if (toString e).contains "'Q' still carries a requires or ensures clause"
          then "Q's contract" else toString e
        IO.println s!"{repr v} {extra}: refused ({why})"

/--
info: Core.VCGenMode.symbolic false: ❌ fail
Core.VCGenMode.symbolic true: ❌ fail
Core.VCGenMode.wp false: ❌ fail
Core.VCGenMode.wp true: refused (Q's contract)
-/
#guard_msgs in
#eval report

end Strata.CounterexampleContractFreeTest
