/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

open Imperative.StmtLift hiding CexValidity

meta section

open StrataDDM (Program)
open Imperative

namespace Strata.CounterexampleEndToEnd

/-- A procedure that havocs `x` and asserts `x == 42`, which fails for any other value. -/
def failingProgram : Program :=
#strata
program Core;
procedure P() {
  var x : int;
  havoc x;
  assert [must_be_42]: (x == 42);
};
#end

/-- The outcome's shape: a lone claim (`Fail`), unconfirmed slices followed by a
    claim, unconfirmed slices alone, or the empty outcome. -/
private def verdictName : BackLinkOutcome Core.Expression Core.Command → String
  | ⟨[], .confirmed _ _⟩ => "genuine"
  | ⟨_ :: _, .confirmed _ _⟩ => "slicesWithClaim"
  | ⟨_ :: _, .unconfirmed _⟩ => "slicesOnly"
  | ⟨[], .unconfirmed _⟩ => "empty"

#eval do
  let availability ← IO.Process.output {
    cmd := "/bin/bash", args := #["-c", "command -v cvc5 >/dev/null 2>&1"] }
  if availability.exitCode != 0 then
    IO.println "SKIP CounterexampleEndToEnd: cvc5 is unavailable"
    return
  -- `outputSarif` makes `advisory` lift, so that the reconstruction is recorded.
  let options := { Core.VerifyOptions.default with
    verbose := .quiet, vcgen := .symbolic, outputSarif := true, celMode := .advisory }
  let results ← Core.verify failingProgram (options := options)
  let some result := results.find?
      (fun (result : Core.VCResult) => result.obligation.label == "must_be_42")
    | throw (IO.userError "missing failing assertion result")
  -- `verify` runs the full (c) → (b) → (a) chain, including composition through the
  -- built-in `(a) → (a)` phases. Symbolic evaluation keeps the obligation's id, so the
  -- direct link replays the source body against the source `assert`; the source `havoc x` takes the
  -- loop-free program's oracle value, the assertion fails, and the outcome is a lone
  -- top-level claim — `Fail` at the user level.
  let extraction := match result.reconstruction with
    | .reconstructed outcome => outcome
    | .reconstructedCFG _ | .pending _ => .empty
  unless verdictName extraction == "genuine" do
    throw (IO.userError s!"unexpected reconstruction: {verdictName extraction}")

end Strata.CounterexampleEndToEnd

end -- meta section
