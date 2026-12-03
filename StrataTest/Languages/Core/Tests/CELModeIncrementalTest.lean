/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

/-!
# CEL verdict mode under the incremental back end

Under `--incremental` the obligations are discharged by the obligation-tree walk
(`IncrementalSolve.coreSMTSolver`), a back end passed to `verifyPipeline`. A goal the walk sends
alone gets the reconstruction inputs the per-obligation back end selects for it; for a goal it
checks in a shared session, `verifyPipeline` selects them when its result carries a model
(`VCResult.withReconstructionInputs`). So under `gating` a failing assertion,
a reachable cover and a failing callee precondition reconstruct and report as they do on the
per-obligation back end, and are not demoted to `unknown`.

Most programs have goals the walk shares a solver for, and so are not sent alone; one has a
goal the walk sends alone, with an axiom its query leaves out. The two back ends also report
the same counterexample variables, for a goal over a declared variable too.
-/

namespace Strata.CELModeIncrementalTest
open _root_.Core (CELMode VerifyOptions)

/-- A failing assertion `pos` after a passing one. -/
def failPgm : Program :=
#strata
program Core;
procedure P(x : int)
{
  assert [ok]: int.ge(int.add(x, 1), x);
  assert [pos]: int.gt(x, 0);
};
#end

/-- A reachable cover `cv` after a passing assertion. -/
def coverPgm : Program :=
#strata
program Core;
procedure P(x : int)
{
  assert [ok]: int.ge(int.add(x, 1), x);
  cover [cv]: int.gt(x, 5);
};
#end

/-- A call whose callee precondition fails at the call site. -/
def callPgm : Program :=
#strata
program Core;
procedure Q(y : int)
spec {
  requires [pre]: int.gt(y, 0);
}
{
};
procedure P(x : int)
{
  assert [ok]: int.ge(int.add(x, 1), x);
  call Q(x);
};
#end

/-- Each obligation's label and verdict on the given back end and mode. -/
def verdicts (p : Program) (incremental : Bool) (mode : CELMode) : IO (List String) := do
  let results ← Core.verify p (options := { VerifyOptions.quiet with celMode := mode, incremental })
  pure <| results.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}"

/-- The verdicts of every mode on both back ends, which must agree. -/
def agree (p : Program) : IO (List String) := do
  let ref ← verdicts p false .gating
  for inc in [false, true] do
    for mode in [CELMode.off, .advisory, .gating] do
      let v ← verdicts p inc mode
      -- `off` and `advisory` report the solver's verdict, which the reconstruction confirms
      -- here, so every mode agrees with `gating` on the per-obligation back end.
      unless v == ref do
        throw (IO.userError s!"incremental := {inc}, {repr mode}: {v} differs from {ref}")
  return ref

/-- info: ["ok: ✅ pass", "pos: ❌ fail"] -/
#guard_msgs in
#eval agree failPgm

/-- info: ["ok: ✅ pass", "cv: ✅ pass"] -/
#guard_msgs in
#eval agree coverPgm

/-- info: ["ok: ✅ pass", "$__callElimAssert_pre_1: ❌ fail"] -/
#guard_msgs in
#eval agree callPgm

/-- A failing assertion `pos` alone in its procedure, after an axiom it does not read. -/
def prunedAxiomPgm : Program :=
#strata
program Core;
function f(x : int) : int;
axiom [fId]: forall x : int :: f(x) == x;
procedure P(x : int)
{
  assert [pos]: int.gt(x, 0);
};
#end

/-- The verdict of `pos` under `gating` with irrelevant-axiom removal, on each back end. The
    walk sends a goal alone in its session on its own, as the per-obligation back end sends it,
    and the result is that of the obligation discharged, without the axiom `fId`: the result
    carries the reconstruction inputs of the extracted obligation, with `fId`, as on the
    per-obligation back end, so both agree. Pruning dropped `fId`, and the bounded check of the
    extracted obligation cannot decide the quantified axiom, so the replay does not confirm the
    model (`liftConfirmsOf`). Nor does the fact recheck (`VCResult.factRecheck`): cvc5
    answers no `sat` on `fId`, so the failure is `❓ unknown` on both. -/
def prunedVerdicts (p : Program) : IO (List (List String)) :=
  [false, true].mapM fun incremental => do
    let results ← Core.verify p (options := { VerifyOptions.quiet with
      celMode := CELMode.gating, incremental, removeIrrelevantAxioms := .Precise })
    pure <| results.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}"

/-- info: [["pos: ❓ unknown (counterexample not confirmed)"], ["pos: ❓ unknown (counterexample not confirmed)"]] -/
#guard_msgs in
#eval prunedVerdicts prunedAxiomPgm

/-- A failing assertion over a declared variable `y` (`var y : int;`, with no initial value)
    and a variable `z` defined from the parameter `x`. -/
def declPgm : Program :=
#strata
program Core;
procedure P(x : int)
{
  var y : int;
  var z : int := int.add(x, 1);
  assert [pos]: int.gt(int.add(y, z), 0);
};
#end

/-- The names of the variables of each result's counterexample, on the given back end. -/
def modelVars (p : Program) (incremental : Bool) : IO (List (List String)) := do
  let results ← Core.verify p (options := { VerifyOptions.quiet with incremental })
  pure <| results.toList.map fun r => r.lexprModel.map (·.1.name)

/-- The counterexample variables of `p`, which both back ends must report alike. -/
def sameModelVars (p : Program) : IO (List (List String)) := do
  let perObligation ← modelVars p false
  let incremental ← modelVars p true
  unless perObligation == incremental do
    throw (IO.userError s!"incremental: {incremental} differs from {perObligation}")
  return perObligation

/-- info: [["y@1", "x@0"]] -/
#guard_msgs in
#eval sameModelVars declPgm

-- `declPgm` is sent alone too, and `gating` confirms its failure on both back ends.
/-- info: ["pos: ❌ fail"] -/
#guard_msgs in
#eval agree declPgm

end Strata.CELModeIncrementalTest

end
