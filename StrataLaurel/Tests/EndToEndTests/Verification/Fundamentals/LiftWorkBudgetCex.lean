/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-!
## The lift's work budget on a Laurel heap

The lift of a failing check is run only if a counted run of the replay fits in the work budget
(`VCResult.liftWorkFits`). The counted run starts, as the replay does, from the default of each
input the counterexample leaves out, here the heap, and stops where the replay stops. The
assertion below reads a field of a new object, and its lift fits in the budget under both VC
generators: no result records the budget as its reason (`VCResult.liftDemotion`).
-/

private def newInner :=
#strata
program Laurel;
composite Inner {
  var count: int
}

procedure test()
  opaque
{
  var i: Inner := new Inner;
  assert i#count == 7
};
#end

/-- For each VC generator under `--cel-mode gating`, the results that are not `pass`, each with
    its outcome and the reason its lift records. The heap the counterexample leaves out gets its
    type's default (`datatypeDefault`, constant maps), which gives the new object's `count` a
    value, so the replay reads that field, fails `i#count == 7` and confirms the failure. -/
private def liftReasons (p : StrataDDM.Program) : IO Unit := do
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProgram p) with
  | .error e => IO.println s!"translation error: {e}"
  | .ok program =>
    for v in [Core.VCGenMode.symbolic, .wp] do
      let options := { defaultLaurelTestOptions with
        verifyOptions := { defaultLaurelTestOptions.verifyOptions with
          vcgen := v, celMode := .gating } }
      let (results, _) ← Laurel.verifyToVcResults program options
      for r in results.getD #[] do
        if !(r.formatOutcome.startsWith "✅") then
          IO.println s!"{repr v}: {r.obligation.label} {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symbolic: assert(815) ❌ fail none
Core.VCGenMode.wp: assert(815) ❌ fail none
-/
#guard_msgs in
#eval liftReasons newInner
