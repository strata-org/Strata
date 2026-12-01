/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.EntryPoint
import StrataDDM.Integration.Lean.HashCommands

/-! # The entry-point inline phase lifts counterexamples

The inline phase that `Core.chooseEntryProceduresAndBuildInlinePhases` builds carries a
counterexample back-link, so a pipeline containing it reports the same verdict under
`CELMode.gating` as under `CELMode.off` for an obligation the phase leaves in place.

`__main__` calls `callee` and asserts `[direct]: 0 < y` on its own unconstrained
parameter, so `direct` fails and the phase did not rewrite it. A phase with no back-link
makes the whole run's lift unavailable, which demotes every `sat` of the run — `direct`
included — to `❓ unknown`.
-/

meta section

namespace Strata.EntryPointInlineCexLinkTest

open _root_.Core

private def callerAndCallee :=
#strata
program Core;
procedure callee(x : int)
{
  assert [inner]: int.lt(0, x);
};
procedure __main__(y : int)
{
  call callee(y);
  assert [direct]: int.lt(0, y);
};
#end

/-- The default order with the inline phase of `EntryPoint.main` inserted directly after
    `assertNoCFGBodies`, the earliest position whose preceding phases deliver what
    `inlineProcedures` requires. This is the pipeline these runs verify with. -/
private def withEntryInline (p : Program) :
    Except String (ValidatedPipeline ProgramFactSet.empty) :=
  let (_, inlinePhase) :=
    chooseEntryProceduresAndBuildInlinePhases p ["callee", "__main__"] .main
  let core := corePipelinePhases VerifyOptions.quiet
  let (before, after) :=
    core.span fun (q : PipelinePhase) => q.phase.name != "assertNoCFGBodies"
  ValidatedPipeline.ofList (before ++ after.take 1 ++ [inlinePhase] ++ after.drop 1)

/-- Each obligation's label and verdict under `mode`. -/
private def verdicts (pgm : StrataDDM.Program) (mode : CELMode) : IO Unit := do
  let p ← IO.ofExcept (strataProgramToCore pgm)
  let pipeline ← IO.ofExcept (withEntryInline p)
  let opts := { VerifyOptions.quiet with celMode := mode }
  let rs ← EIO.toIO (fun e => IO.userError e)
    (Strata.Core.verifyProgram p opts (pipeline := some pipeline))
  for r in rs do
    let verdict :=
      if r.isFailure then "fail"
      else if r.isUnknown then "unknown"
      else if r.isSuccess then "pass" else "other"
    let sites := if r.callSites.isEmpty then "" else s!" ({r.callSites.length} call site)"
    IO.println s!"{r.obligation.label}: {verdict}{sites}"

/-! `inner` is reported on one line for `callee`'s own assertion: its check in `callee` itself
and the inlined copy at the call in `__main__`, whose call site the line lists, which is how
these runs show that the phase ran. -/

/--
info: inner: fail (1 call site)
direct: fail
-/
#guard_msgs in
#eval verdicts callerAndCallee .off

/-! Under `gating` the never-inlined `direct` lifts and keeps its failing verdict. The
inlined copy's own counterexample is not reproduced by the direct link at the inlined
body, so that copy reads unknown; `inner`'s line still fails, from its check in `callee`. -/

/--
info: inner: fail (1 call site)
direct: fail
-/
#guard_msgs in
#eval verdicts callerAndCallee .gating

/-! A callee with a precondition. Inlining drops the callee's contract, so the inlined program's
model may break `pre`; the source call assumes `pre` after checking it, so a run with `pre`
false stops at the call. `direct` fails only when `pre` is false (`y ≤ 0`): no run of the source
program reaches that failure, and under `gating` it is not confirmed. -/

private def callerAndCalleeReq :=
#strata
program Core;
procedure callee(x : int)
spec { requires [pre]: int.lt(0, x); }
{
};
procedure __main__(y : int)
{
  call callee(y);
  assert [direct]: int.lt(0, y);
};
#end

/--
info: direct: fail
-/
#guard_msgs in
#eval verdicts callerAndCalleeReq .off

/--
info: direct: unknown
-/
#guard_msgs in
#eval verdicts callerAndCalleeReq .gating

end Strata.EntryPointInlineCexLinkTest

end
