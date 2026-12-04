/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.IncrementalSolve
meta import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# Each result a back end returns carries its obligation's id

The back ends attribute each result to the obligation it was dispatched for
(`VCResult.withObligation`): a parallel run's jobs and the incremental walk's goals report under their
obligation's label and metadata, as the sequential run does. These tests run each back end on a
straight-line program, one that passes, one that fails and a cover, and pin that the results' ids are the obligations'.
-/

namespace Strata.BackEndIdsTests

private def translate (t : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

private def text :=
#strata
program Core;
lemma [l1]: true;
procedure P(x : int) {
  assume [h]: int.lt(0, x);
  assert [a1]: int.lt(0, x);
  assert [a2]: int.le(x, 0);
  cover [c1]: int.lt(x, 0);
};
#end

private def program : IO Core.Program :=
  match Core.typeCheck .quiet (translate text) with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"{e.format none}")

/-- The ids of the obligations of `p`, in order. -/
private def obligationIds (p : Core.Program) : IO (List (Imperative.AssertId Core.Expression)) :=
  match Core.obligationsOf p with
  | .ok obs => pure (obs.toList.map fun o => ⟨o.label, o.metadata⟩)
  | .error e => throw (IO.userError s!"{e.format none}")

private def ids (rs : Core.VCResults) : List (Imperative.AssertId Core.Expression) :=
  rs.toList.map (·.assertId)

/-- The per-obligation back end's results on `p`, with `workers` parallel workers. -/
private def perObligation (workers : Nat) (p : Core.Program) : IO Core.VCResults := do
  let options := { Core.VerifyOptions.quiet with parallelWorkers := workers }
  let counter ← IO.mkRef 0
  let pctx ← (Strata.Pipeline.PipelineContext.create (outputMode := .quiet) : BaseIO _)
  IO.FS.withTempDir fun dir => do
    let solver : Core.CoreSMTSolver := Core.mkDefaultCoreSMTSolver options counter dir (pctx := pctx)
    match ← (solver Core.Factory p).toBaseIO with
    | .ok (rs, _) => pure rs
    | .error e => throw (IO.userError s!"{e.format none}")

/-- The incremental back end's results on `p`, with two sessions. -/
private def incremental (p : Core.Program) : IO Core.VCResults := do
  let options := { Core.VerifyOptions.quiet with incremental := true }
  let solver : Core.CoreSMTSolver := Core.IncrementalSolve.coreSMTSolver 2 options
  match ← (solver Core.Factory p).toBaseIO with
  | .ok (rs, _) => pure rs
  | .error e => throw (IO.userError s!"{e.format none}")

/-- info: (["l1", "a1", "a2", "c1"], [true, true, true]) -/
#guard_msgs in
#eval show IO (List String × List Bool) from do
  let p ← program
  let obs ← obligationIds p
  let seq ← perObligation 1 p
  let par ← perObligation 2 p
  let inc ← incremental p
  let sort (l : List (Imperative.AssertId Core.Expression)) := (l.map fun a => s!"{a.label}@{repr a.md}").mergeSort
  pure (obs.map (·.label), [ids seq == obs, ids par == obs, sort (ids inc) == sort obs])

end Strata.BackEndIdsTests

end -- meta section
