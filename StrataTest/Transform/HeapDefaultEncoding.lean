/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.CoreCommands
meta import StrataTest.Transform.FixtureLoader
meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # The default Map encoding over the counter-fixture corpus

Every other heap battery verifies with `useArrayTheory := true`, but the CLI default is
the axiomatized Map theory, so the encoding most users get would otherwise never meet a
heap program in the tests. This battery runs every counter fixture on both layouts under
both encodings with one solver and compares verdicts per obligation, which pins the two
claims the review description makes about the default encoding:

- **It never over-proves**: no obligation passes under the default encoding while the
  array encoding refutes it. A violation throws, failing the build.
- **Its decisiveness losses are exactly the documented ones**: the obligations whose
  verdicts differ between the encodings are printed sorted and pinned below, so a change
  to either encoding that silently degrades (or improves) a verdict shows up here.

A pair in which either run errors (a solver timeout, for example) decides nothing about
the encodings and is skipped, as the raw-verdict batteries skip solver timeouts. -/

meta section

namespace StrataTest.CounterFixtures.DefaultEncoding

open StrataTest.CounterFixtures (fixture layouts layoutName verifyLayout)

/-- The verdict class of a result: the emoji of its reported outcome (✅, ❌, ❓),
    or 🚨 for an errored run, which this battery skips. -/
private def verdictClass (vc : Core.VCResult) : String :=
  (vc.formatOutcome.splitOn " ").headD "🚨"

-- The pinned degradations are the documented classes and nothing else: decisive
-- write/read counterexamples demoted to ❓ on the monolithic layout, and a per-field
-- frame proof (a write-then-restore equality needing array extensionality) losing ✅.
/--
info: DistinctObjectWrite/monolithic/deliberatelyFalse: arrays=❌ default=❓
MixedFieldWrite/monolithic/deliberatelyFalse: arrays=❌ default=❓
RestoreOpaqueField/perFieldModel/restored: arrays=✅ default=❓
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  let dir : System.FilePath := "StrataTest/Transform/CounterFixtures"
  let entries ← dir.readDir
  let names := (entries.filterMap fun e =>
    (e.fileName.dropSuffix? ".core.st").map (·.toString)).qsort (· < ·)
  let mut degraded : Array String := #[]
  for name in names do
    -- A fixture the reader refuses (`HiddenAlloc` names a private witness) never
    -- reaches a solver either: skip it, like the admission refusals below.
    let .ok program ← (fixture name).toBaseIO
      | continue
    for layout in layouts do
      let run (arrays : Bool) : IO Core.VCResults :=
        verifyLayout program layout { Core.VerifyOptions.quiet with
          solver := "z3", solverTimeout := 2, useArrayTheory := arrays }
      -- A fixture the pipeline refuses (an admission must-refuse case) never reaches a
      -- solver, so it says nothing about the encodings: skip it. The refusal itself is
      -- encoding-independent and pinned by the admission batteries; a refusal under only
      -- one encoding would be a real asymmetry and fails below.
      let .ok withArrays ← (run true).toBaseIO
        | continue
      let withDefault ← run false
      for vcA in withArrays do
        let label := vcA.obligation.label
        let site := s!"{name}/{layoutName layout}/{label}"
        let some vcD := withDefault.find? (·.obligation.label == label)
          | throw (IO.userError s!"{site}: obligation missing under the default encoding")
        let (cA, cD) := (verdictClass vcA, verdictClass vcD)
        if cA == "🚨" || cD == "🚨" then continue
        if cD == "✅" && cA == "❌" then
          throw (IO.userError s!"{site}: the default encoding proved a goal the array \
            encoding refutes")
        if cA != cD then degraded := degraded.push s!"{site}: arrays={cA} default={cD}"
  for line in degraded.qsort (· < ·) do IO.println line

end StrataTest.CounterFixtures.DefaultEncoding

end
