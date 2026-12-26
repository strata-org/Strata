/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.SarifOutput
meta import Strata.Languages.Core.Monadic.LeanVCGen.Driver

meta section

/-! # SARIF output of the Lean verification modes

The Lean modes report one `VCResult` per assertion through `vcResultOf`: a certified assertion
has the outcome "always true if reached" (validity `unsat`, satisfiability `unknown`), every
other one "unknown". SARIF is written from these results by the same `vcResultsToSarif` as for
the other modes, so a certified assertion is a result of level `none` (pass) and an uncertified
one a result of level `error`, each at the source location of its metadata.
-/

namespace Core.Sarif.LeanVCGenTests

open Imperative
open Strata.Sarif (Level)

/-- Metadata with a provenance at byte `start` of the file `/test/lean.core.st`. -/
def mdAt (start : Nat) : MetaData Expression :=
  Imperative.MetaData.ofProvenance (Strata.Provenance.ofSourceRange
    (Strata.Uri.file "/test/lean.core.st") { start := ⟨start⟩, stop := ⟨start + 5⟩ })

/-- The file map of `/test/lean.core.st`. -/
def files : Map Strata.Uri Lean.FileMap :=
  Map.empty.insert (Strata.Uri.file "/test/lean.core.st")
    (Lean.FileMap.ofString "assert [a]: true;\nassert [b]: false;\n")

/-- A certified assertion `a` on line 1 and an uncertified assertion `b` on line 2. -/
def results : VCResults :=
  #[Core.Monadic.LeanVCGen.vcResultOf "a" (mdAt 0) (Lambda.LExpr.boolConst default true) true,
    Core.Monadic.LeanVCGen.vcResultOf "b" (mdAt 18) (Lambda.LExpr.boolConst default false) false]

/-- The SARIF results of `results`. -/
def sarifResults : Array Strata.Sarif.Result :=
  ((vcResultsToSarif .deductive files results).runs[0]?.map (·.results)).getD #[]

#guard results.map (·.isSuccess) == #[true, false]
#guard sarifResults.map (·.ruleId) == #["a", "b"]
#guard sarifResults.map (·.level) == #[Level.none, Level.error]
#guard sarifResults.map (·.message.text) ==
  #["Always true if reached, reachability unknown", "Unknown (solver timeout or incomplete)"]
#guard sarifResults.map (fun r => r.locations.map (·.physicalLocation.region.startLine)) ==
  #[#[1], #[2]]

end Core.Sarif.LeanVCGenTests

end
