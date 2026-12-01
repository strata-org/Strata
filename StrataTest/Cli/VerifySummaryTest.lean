/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.CoreCommands
meta import Strata.Languages.Core.Analysis.DeductiveVerification
import StrataDDM.Integration.Lean.HashCommands

/-! # The summary and exit code of `verify`

`verifySummary` gives the last line `verify` prints and the code it exits with. A satisfied
cover passes like a proven assertion, and a cover that is not satisfied fails like an
assertion that can be false. In deductive mode a cover gets only the satisfiability check,
so a satisfied cover never has a proven validity: these tests pin that it still passes
(`Core.VCResult.passes`), while the deductive-verification verdicts, which read
`Core.VCResult.isSuccess`, still do not count it. -/

meta section

namespace Strata.VerifySummaryTest

open Strata.Cli

/-- The summary and exit code of verifying `pgm` in the default (deductive) mode. -/
private def summaryOf (pgm : StrataDDM.Program) : IO (String × Option UInt8) := do
  return verifySummary (← Core.verify pgm (options := .quiet)) (checkOnly := false)

/-- A satisfied cover next to a proven assertion. -/
private def satisfiedCover :=
#strata
program Core;
procedure Test()
{
  var x : int;
  assume (int.ge(x, 0));
  cover [satisfied]: int.gt(x, 0);
  assert [proven]: int.ge(x, 0);
};
#end

/-- info: ("All 2 goals passed.", none) -/
#guard_msgs in
#eval summaryOf satisfiedCover

/-- A satisfied cover before two proven assertions. -/
private def coverThenAsserts :=
#strata
program Core;
procedure Test()
{
  var x : int;
  cover [k]: x == 5;
  assume (int.gt(x, 0));
  assert [b]: int.gt(x, 0);
  assert [c]: int.ge(x, 0);
};
#end

/-- info: ("All 3 goals passed.", none) -/
#guard_msgs in
#eval summaryOf coverThenAsserts

/-- A cover that no state satisfies, next to a proven assertion. -/
private def unsatisfiedCover :=
#strata
program Core;
procedure Test()
{
  var x : int;
  assume (int.ge(x, 0));
  cover [unsatisfied]: int.lt(x, 0);
  assert [proven]: int.ge(x, 0);
};
#end

/-- info: ("Finished with 1 goals passed, 1 failed.", some 2) -/
#guard_msgs in
#eval summaryOf unsatisfiedCover

/-- A satisfied cover next to an assertion that can be false: only the assertion fails. -/
private def satisfiedCoverFailingAssert :=
#strata
program Core;
procedure Test()
{
  var x : int;
  cover [satisfied]: int.gt(x, 0);
  assert [refutable]: int.gt(x, 0);
};
#end

/-- info: ("Finished with 1 goals passed, 1 failed.", some 2) -/
#guard_msgs in
#eval summaryOf satisfiedCoverFailingAssert

/-- A cover no path reaches, checked with both checks: its validity holds vacuously, but it is
    not satisfied, and it fails. -/
private def unreachableCover :=
#strata
program Core;
procedure Test()
{
  var x : int;
  assume (int.lt(x, 0));
  if (int.ge(x, 0)) {
    @[reachCheck] cover [unreached]: true;
  }
};
#end

/-- info: ("Finished with 0 goals passed, 1 failed.", some 2) -/
#guard_msgs in
#eval summaryOf unreachableCover

-- A check-only run that solved nothing.
/-- info: ("Skipping verification.", none) -/
#guard_msgs in
#eval verifySummary #[] (checkOnly := true)

/-! ## The summary, the diagnostic and the SARIF level agree on a cover

A cover result in each of four outcomes: satisfied (`sat`, validity not asked), true wherever
it is reached without a path shown to reach it (satisfiability `unknown`, validity `unsat`),
true wherever it is reached while the satisfiability check returned an error (`err`, validity
`unsat`), and not satisfied (`unsat`, validity not asked). The first three pass, in the summary,
in the diagnostics (`toMessage` gives none) and in SARIF (level `none`); the last fails in all
three. -/

/-- A deductive-mode cover result labeled `label` with the outcome `o`. -/
private def coverResult (label : String) (o : Core.VCOutcome) : Core.VCResult :=
  { obligation := { label, property := .cover, assumptions := [],
                    obligation := .boolConst Core.valueLoc true, metadata := {} },
    outcome := .ok o }

private def satisfiedResult : Core.VCResult :=
  coverResult "satisfied" { satisfiabilityProperty := .sat [], validityProperty := .unknown }

private def coverOutcomes : Array Core.VCResult := #[
  satisfiedResult,
  coverResult "trueIfReached" { satisfiabilityProperty := .unknown, validityProperty := .unsat },
  coverResult "solverErrorTrueIfReached"
    { satisfiabilityProperty := .err "e", validityProperty := .unsat },
  coverResult "unsatisfied" { satisfiabilityProperty := .unsat, validityProperty := .unknown }]

/-- Each result's verdict, diagnostic and SARIF level. -/
private def agreement (r : Core.VCResult) : String :=
  let level := match r.outcome with
    | .ok o => match Core.Sarif.outcomeToLevel .deductive r.obligation.property o with
      | .none => "none" | .note => "note" | .warning => "warning" | .error => "error"
    | .error _ => "-"
  let diag := ((Strata.toMessage r).map (·.message)).getD "no diagnostic"
  s!"{r.obligation.label}: {if r.passes then "pass" else "not passed"}, {diag}, SARIF {level}"

/--
info: satisfied: pass, no diagnostic, SARIF none
trueIfReached: pass, no diagnostic, SARIF none
solverErrorTrueIfReached: pass, no diagnostic, SARIF none
unsatisfied: not passed, cover property is not satisfiable, SARIF error
-/
#guard_msgs in
#eval coverOutcomes.forM (IO.println <| agreement ·)

-- The unsatisfied cover fails the run, and the satisfiability check that returned an error,
-- though its cover passes, makes the code `internalError` (3).
/-- info: ("Finished with 3 goals passed, 1 failed.", some 3) -/
#guard_msgs in
#eval verifySummary coverOutcomes (checkOnly := false)

-- A check whose solver returned an error makes the run exit with `internalError` (3), even
-- beside a cover that is not satisfied.
/-- info: ("Finished with 3 goals passed, 2 failed.", some 3) -/
#guard_msgs in
#eval verifySummary (coverOutcomes.push (coverResult "solverError"
  { satisfiabilityProperty := .err "boom", validityProperty := .unknown })) (checkOnly := false)

-- A satisfied cover next to an assertion whose check timed out: the timeout is inconclusive and
-- sets no exit code, so the run exits 0 with the assertion unproved.
/-- info: ("Finished with 1 goals passed, 1 failed.", none) -/
#guard_msgs in
#eval verifySummary #[satisfiedResult,
  { satisfiedResult with obligation := { satisfiedResult.obligation with
      label := "timedOut", property := .assert }, outcome := .error (.solverTimeout "t") }]
  (checkOnly := false)

/-! ## `passes` and `isSuccess`

A satisfied cover passes in the report but is not a success (`isSuccess`), which the
deductive-verification verdicts read: a satisfied cover proves no property. A cover true
wherever it is reached passes and is a success, whatever its satisfiability check answered; an
unsatisfied cover neither passes nor succeeds. -/

#guard coverOutcomes.map (fun r => (r.passes, r.isSuccess)) ==
  #[(true, false), (true, true), (true, true), (false, false)]

-- The verdict `vcResultsVerdict` gives the assertion `proven` of `satisfiedCover`: `unknown`,
-- since the satisfied cover beside it is not a success.
/-- info: unknown -/
#guard_msgs in
#eval do
  let results ← Core.verify satisfiedCover (options := .quiet)
  IO.println <| match Core.Specification.Analysis.vcResultsVerdict (Entry := Unit) results
      ⟨"proven", {}⟩ with
    | .valid => "valid"
    | .unknown _ => "unknown"
    | _ => "other"

end Strata.VerifySummaryTest

end -- meta section
