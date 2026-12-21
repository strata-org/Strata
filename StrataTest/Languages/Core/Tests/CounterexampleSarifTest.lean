/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.SarifOutput
meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexample properties in SARIF output

The counterexample properties `vcResultToSarifResult` writes for a verification result
whose counterexample was reconstructed: the status and quality of the
source counterexample, and the serialized chain of slices. The last tests run whole programs:
a failure whose lift gives the empty outcome, and a failure the recursive-definition rule
(`VCResults.demoteUnprovedTermination`) does not confirm, are `unknown` under `advisory` as under
`gating`, whether or not the failure's query includes the unproved definition. -/

meta section

namespace Core.CounterexampleSarifTest

open Imperative Lambda

/-- A counterexample at the statement `assert [source]: false` in the empty store. -/
private def sourceCex : CexA Expression Command := {
  cfg := .stmt (.cmd (.cmd (.assert "source" Core.false #[]))) {
    store := .ofStore fun _ => none
    factory := Core.Factory }
  oracle := [] }

/-- A counterexample at the unit `assert [source]: false` with one oracle choice. -/
private def topCex : CexA Expression Command := {
  cfg := .stmts [.cmd (.cmd (.assert "source" Core.false #[]))] {
    store := .ofStore fun _ => none
    factory := Core.Factory }
  oracle := [Core.false] }

/-- The assertion obligation `source` whose goal is `false`. -/
private def obligation : ProofObligation Expression := {
  label := "source"
  property := .assert
  assumptions := []
  obligation := Core.false
  metadata := #[] }

-- A lone claim at fuel 1 that the lift confirms: `genuine`, and the chain is the one claimed
-- slice.
#guard
  let vcr : VCResult := {
    obligation
    outcome := .ok {
      satisfiabilityProperty := .unsat
      validityProperty := .sat [] }
    reconstruction := .reconstructed ⟨[], .confirmed sourceCex 1⟩
    liftConfirms := true }
  let result := Core.Sarif.vcResultToSarifResult .deductive {} vcr
  result.properties.counterexampleStatus == some "genuine" &&
  result.properties.counterexampleQuality == some "direct-source-statement" &&
  result.properties.counterexampleChain ==
    some #[{ quality := "direct-source-statement", oracle := #[], claimFuel := some 1 }]

-- The same claim unconfirmed (`VCResult.liftConfirms`, false unless a lift sets it): `unknown`.
#guard
  let vcr : VCResult := {
    obligation
    outcome := .ok { satisfiabilityProperty := .unsat, validityProperty := .sat [] }
    reconstruction := .reconstructed ⟨[], .confirmed sourceCex 1⟩ }
  (Core.Sarif.vcResultToSarifResult .deductive {} vcr).properties.counterexampleStatus ==
    some "unknown"

-- The empty outcome of a failure, with no recorded reason (`VCResult.liftDemotion`): an empty
-- chain, status `unknown` and no quality. Built directly, this pins the arm independently of
-- what any lift can confirm.
#guard
  let vcr : VCResult := {
    obligation
    outcome := .ok { satisfiabilityProperty := .unsat, validityProperty := .sat [] }
    reconstruction := .reconstructed .empty
    liftDemotion := none }
  let result := Core.Sarif.vcResultToSarifResult .deductive {} vcr
  result.properties.counterexampleChain == some #[] &&
  result.properties.counterexampleStatus == some "unknown" &&
  result.properties.counterexampleQuality == none

-- The empty outcome of a passing result, with no recorded reason: an empty chain, and no
-- status or quality, since the arm gives a status only to a failure.
#guard
  let vcr : VCResult := {
    obligation
    outcome := .ok { satisfiabilityProperty := .sat [], validityProperty := .unsat }
    reconstruction := .reconstructed .empty
    liftDemotion := none }
  let result := Core.Sarif.vcResultToSarifResult .deductive {} vcr
  result.properties.counterexampleChain == some #[] &&
  result.properties.counterexampleStatus == none &&
  result.properties.counterexampleQuality == none

-- An unconfirmed top-level slice followed by a claim: `unknown`, both slices are
-- serialized in order, the oracle is rendered, and only the claim carries a fuel.
#guard
  let vcr : VCResult := {
    obligation
    outcome := .ok { satisfiabilityProperty := .unsat, validityProperty := .sat [] }
    reconstruction := .reconstructed ⟨[topCex], .confirmed sourceCex 7⟩ }
  let result := Core.Sarif.vcResultToSarifResult .deductive {} vcr
  result.properties.counterexampleStatus == some "unknown" &&
  result.properties.counterexampleQuality == some "direct-source-statement" &&
  result.properties.counterexampleChain == some #[
    { quality := "whole-verification-unit", oracle := #["false"], claimFuel := none },
    { quality := "direct-source-statement", oracle := #[], claimFuel := some 7 }]

/-- For `--cel-mode advisory` and `gating` and each VC generator, with z3 and SARIF output, each
    result's label and SARIF `counterexampleStatus` (`-` when it reports none). -/
private def statuses (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  let p := (Strata.strataProgramToCore pgm).toOption.getD default
  for cel in [CELMode.advisory, .gating] do
    for vcgen in [VCGenMode.symbolic, .wp] do
      let opts : VerifyOptions := { VerifyOptions.quiet with
        vcgen, celMode := cel, solver := "z3", outputSarif := true }
      match ← (Strata.Core.verifyProgram p opts).toBaseIO with
      | .ok rs =>
        IO.println s!"{repr cel} {repr vcgen}: {rs.toList.map fun (r : VCResult) =>
          s!"{r.obligation.label} {((Core.Sarif.vcResultToSarifResult .deductive {} r).properties
            |>.counterexampleStatus).getD "-"}"}"
      | .error e => IO.println s!"{repr cel} {repr vcgen}: error: {e}"

/-- A failure after a read of a map input, confirmed: the map input reads back as a map literal or,
    when the counterexample leaves it unbound, gets a constant map as its default, so the replay
    reads it and fails the assertion. -/
private def mapInput :=
#strata
program Core;
type MapII := Map int int;
procedure P(inout a : MapII) spec { requires a[0] == 0; } { assert [m]: a[0] == 1; };
#end

/--
info: Core.CELMode.advisory Core.VCGenMode.symbolic: [m genuine]
Core.CELMode.advisory Core.VCGenMode.wp: [m genuine]
Core.CELMode.gating Core.VCGenMode.symbolic: [m genuine]
Core.CELMode.gating Core.VCGenMode.wp: [m genuine]
-/
#guard_msgs in
#eval statuses mapInput

/-- An inconsistent recursive definition (`f(x) = f(x) + 1`), whose termination checks fail,
    declared before an unrelated failing check `t`, whose solver query does not include `f`: `t`
    is `unknown`. -/
private def inconsistentRec :=
#strata
program Core;
rec function f (x : int) : int
decreases x
{ int.add(f(x), 1) };
procedure P(y : int) { assert [t]: int.gt(y, 0); };
#end

/--
info: Core.CELMode.advisory Core.VCGenMode.symbolic: [f_terminates_0 genuine, f_terminates_1 genuine, t unknown]
Core.CELMode.advisory Core.VCGenMode.wp: [f_terminates_0 genuine, f_terminates_1 genuine, t unknown]
Core.CELMode.gating Core.VCGenMode.symbolic: [f_terminates_0 genuine, f_terminates_1 genuine, t unknown]
Core.CELMode.gating Core.VCGenMode.wp: [f_terminates_0 genuine, f_terminates_1 genuine, t unknown]
-/
#guard_msgs in
#eval statuses inconsistentRec

/-- A recursive function whose termination check fails (`f(x)` calls itself at `x`), applied by
    the failing check `t`: the query of `t` includes `f`, so the recursive-definition rule makes
    `t` `unknown` under `advisory` too (`VCResults.flagUnprovedTermination`). -/
private def usedRec :=
#strata
program Core;
rec function f (x : int) : int
decreases x
{ if int.le(x, 0) then 0 else f(x) };
procedure P(y : int) { assert [t]: int.gt(f(y), 0); };
#end

/--
info: Core.CELMode.advisory Core.VCGenMode.symbolic: [f_terminates_0 -, f_terminates_1 genuine, t unknown]
Core.CELMode.advisory Core.VCGenMode.wp: [f_terminates_0 -, f_terminates_1 genuine, t unknown]
Core.CELMode.gating Core.VCGenMode.symbolic: [f_terminates_0 -, f_terminates_1 genuine, t unknown]
Core.CELMode.gating Core.VCGenMode.wp: [f_terminates_0 -, f_terminates_1 genuine, t unknown]
-/
#guard_msgs in
#eval statuses usedRec

end Core.CounterexampleSarifTest

end -- meta section
