/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init
import StrataDDM.Integration.Lean.HashCommands

/-! # External model validation under `--cel-mode gating`

Under `gating`, a front end's external phases validate the model of the check the
reconstruction gate decides only when the gate left it `sat`
(`VCResult.applyGatingPhases`): a phase that accepts every model keeps a confirmed failure
`❌ fail` and does not promote a result the replay does not confirm, which stays `❓ unknown`;
a phase that rejects every model demotes a confirmed failure to `❓ unknown`. The SARIF
counterexample status follows the verdict (`VCResult.liftConfirmed`): `genuine` only for the
confirmed failure the accepting phase keeps, `unknown` for `F` under the rejecting phase and for
`L` under either.

`F` fails for every `x ≤ 0`, which the replay confirms. `L` holds on every run: the loop ends
with `i = n` when `n ≥ 0`, but its invariant `0 ≤ i` lets the solver pick `i ≠ n`, a model the
replay does not confirm. -/

meta section

namespace GatingExternalValidationTest

open Core Strata

/-- The Core program of the dialect program `p`. -/
private def parse (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

/-- A confirmed failure `F`, and `L`, which holds but has a model the replay does not
    confirm. -/
private def pgm :=
#strata
program Core;
procedure P(x : int)
{
  assert [F]: int.gt(x, 0);
};
procedure Q(n : int)
{
  var i : int := 0;
  while (int.lt(i, n))
    invariant int.le(0, i)
  {
    i := int.add(i, 1);
  }
  if (int.ge(n, 0)) {
    assert [L]: i == n;
  }
};
#end

/-- A phase that accepts every model. -/
private def accepting : AbstractedPhase :=
  { name := "accepting", getValidation := fun _ => .modelToValidate (fun _ m => some m) }

/-- A phase that rejects every model. -/
private def rejecting : AbstractedPhase :=
  { name := "rejecting", getValidation := fun _ => .modelToValidate (fun _ _ => none) }

/-- Each result's label, verdict and SARIF counterexample status under `--cel-mode gating` with
    the external phase `phase`. -/
private def run (phase : AbstractedPhase) : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let options := { VerifyOptions.quiet with celMode := .gating }
    match ← (Core.verify (parse pgm) dir options (externalPhases := [phase])).toBaseIO with
    | .ok rs =>
      for r in rs do
        IO.println s!"{r.obligation.label}: {r.formatOutcome}, SARIF \
          {(r.sourceCounterexampleProperties.map Prod.fst).getD "none"}"
    | .error e => IO.println s!"error: {e.message}"

/--
info: F: ❌ fail, SARIF genuine
insertLoopInvAssert_invariant_loop_0_0: ✅ pass, SARIF none
L: ❓ unknown (counterexample not confirmed), SARIF unknown
-/
#guard_msgs in
#eval run accepting

/--
info: F: ❓ unknown (counterexample not confirmed), SARIF unknown
insertLoopInvAssert_invariant_loop_0_0: ✅ pass, SARIF none
L: ❓ unknown (counterexample not confirmed), SARIF unknown
-/
#guard_msgs in
#eval run rejecting

/-- `F`'s verdict and SARIF counterexample status under the rejecting phase, each mode (`advisory`
    with SARIF output, which lifts). The status follows the reported verdict: none under `off`,
    which does not lift, and `unknown` under `advisory` and `gating`. -/
private def rejectingF : IO Unit := do
  for (m, sarif) in [(CELMode.off, false), (.advisory, true), (.gating, false)] do
    IO.FS.withTempDir fun dir => do
      let options := { VerifyOptions.quiet with celMode := m, outputSarif := sarif }
      match ← (Core.verify (parse pgm) dir options (externalPhases := [rejecting])).toBaseIO with
      | .ok rs =>
        for r in rs do
          if r.obligation.label == "F" then
            IO.println s!"{repr m}: {r.formatOutcome}, SARIF \
              {(r.sourceCounterexampleProperties.map Prod.fst).getD "none"}"
      | .error e => IO.println s!"error: {e.message}"

/--
info: Core.CELMode.off: ❓ unknown, SARIF none
Core.CELMode.advisory: ❓ unknown, SARIF unknown
Core.CELMode.gating: ❓ unknown (counterexample not confirmed), SARIF unknown
-/
#guard_msgs in
#eval rejectingF

/-- `F`'s SARIF counterexample properties (status and quality) under `--cel-mode gating` with the
    rejecting phase, with and without SARIF output. A model the external phases reject is still
    lifted, so its result reports the quality of the lifted counterexample, though its status is
    `unknown`: the rejecting phase demotes the failure the replay confirms. -/
private def rejectingFQuality : IO Unit := do
  for sarif in [false, true] do
    IO.FS.withTempDir fun dir => do
      let options := { VerifyOptions.quiet with celMode := .gating, outputSarif := sarif }
      match ← (Core.verify (parse pgm) dir options (externalPhases := [rejecting])).toBaseIO with
      | .ok rs =>
        for r in rs do
          if r.obligation.label == "F" then
            IO.println s!"SARIF {sarif}: {repr r.sourceCounterexampleProperties}"
      | .error e => IO.println s!"error: {e.message}"

/--
info: SARIF false: some ("unknown", some "whole-verification-unit")
SARIF true: some ("unknown", some "whole-verification-unit")
-/
#guard_msgs in
#eval rejectingFQuality

/-- A failure only on a path through a front end's model of unseen code
    (`externalAssumePrefix`), beside an axiom that directed pruning drops. -/
private def prunedExternal :=
#strata
program Core;
function c () : int { 5 }
axiom [ax]: int.gt(c(), 0);
procedure ext(x : int, out r : int);
procedure caller(x : int, out y : int)
{ call ext(x, out y); assume [$__externalAssume_0]: true; assert [y_nonneg]: int.ge(y, 0); };
#end

/-- The verdict and SARIF counterexample status of `y_nonneg` under `--cel-mode advisory` with
    SARIF output, each axiom pruning mode. Directed pruning reports the solver's `sat` as
    `unknown` with its model (`VCOutcome.withAxiomsDropped`); the external-call check rejects
    that model as it rejects the `sat` (`VCResult.externallyRejected`), so the status is
    `unknown` in each mode. -/
private def prunedExternalStatus : IO Unit := do
  for mode in [IrrelevantAxiomsMode.Off, .Directed] do
    IO.FS.withTempDir fun dir => do
      let options := { VerifyOptions.quiet with
        celMode := .advisory, outputSarif := true, removeIrrelevantAxioms := mode }
      match ← (Core.verify (parse prunedExternal) dir options).toBaseIO with
      | .ok rs =>
        for r in rs do
          IO.println s!"{repr mode}: {r.formatOutcome}, SARIF \
            {(r.sourceCounterexampleProperties.map Prod.fst).getD "none"}"
      | .error e => IO.println s!"error: {e.message}"

/--
info: Core.IrrelevantAxiomsMode.Off: ❓ unknown, SARIF unknown
Core.IrrelevantAxiomsMode.Directed: ❓ unknown, SARIF unknown
-/
#guard_msgs in
#eval prunedExternalStatus

end GatingExternalValidationTest

end
