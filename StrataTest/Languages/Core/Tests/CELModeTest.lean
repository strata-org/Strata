/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.SarifOutput
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

/-!
# CEL verdict mode (`VerifyOptions.celMode`)

The three counterexample-lifting modes on one obligation whose solver
counterexample the VC check cannot validate (the goal is quantified, so the
`LExpr` evaluator leaves it symbolic and the verdict is can't-validate):

* `off` and `advisory` report the solver's verdict (`❌ fail`);
* `gating` demotes the unvalidated `sat` to `❓ unknown`.

`advisory` records the reconstruction on the result only when SARIF output is requested
(`outputSarif`), which reports it; otherwise it defers it to the result's first consumer
(`VCResult.deferredLift`), and the SARIF document built from the results is the same.
`off` never runs it.
-/

namespace Strata.CELModeTest
open _root_.Core (CELMode VerifyOptions)

#guard CELMode.ofString? "off" == some .off
#guard CELMode.ofString? "advisory" == some .advisory
#guard CELMode.ofString? "gating" == some .gating
#guard CELMode.ofString? "Gating" == none
#guard VerifyOptions.default.effectiveCELMode == .advisory
-- A library run that writes SARIF and names no mode lifts nothing (`CELMode.sarifDefault`).
#guard { VerifyOptions.default with outputSarif := true }.effectiveCELMode == .off
#guard { VerifyOptions.default with
    outputSarif := true, celMode := some .advisory }.effectiveCELMode == .advisory

/-- A procedure whose postcondition `bad` quantifies over `q`. -/
def quantPgm : Program :=
#strata
program Core;
procedure P(x : int)
spec {
  ensures [bad]: (forall q : int :: int.lt(q, x));
}
{
};
#end

/--
info:
Obligation: bad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify quantPgm (options := { VerifyOptions.quiet with celMode := some .off })

/--
info:
Obligation: bad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify quantPgm (options := { VerifyOptions.quiet with celMode := some .advisory })

/--
info:
Obligation: bad
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify quantPgm (options := { VerifyOptions.quiet with celMode := some .gating })

/-- The reconstruction state each mode leaves on the result. -/
def reconstructionState (mode : CELMode) (sarif : Bool := false) : IO (List String) := do
  let results ← Core.verify quantPgm
    (options := { VerifyOptions.quiet with celMode := mode, outputSarif := sarif })
  pure <| results.toList.map fun r =>
    match r.reconstruction with
    | .pending _ => "pending"
    | .reconstructed _ => "reconstructed"

/-- info: (["pending"], ["pending"], ["reconstructed"], ["pending"], ["reconstructed"]) -/
#guard_msgs in
#eval do
  return (← reconstructionState .off, ← reconstructionState .advisory,
    ← reconstructionState .advisory (sarif := true), ← reconstructionState .off (sarif := true),
    ← reconstructionState .gating)

/-- The SARIF `counterexample*` properties of each result under `advisory`. -/
def sarifCexProperties (sarif : Bool) (incremental : Bool := false) : IO (List String) := do
  let results ← Core.verify quantPgm (options := { VerifyOptions.quiet with
    celMode := some .advisory, outputSarif := sarif, incremental })
  pure <| (Core.Sarif.vcResultsToSarif .deductive Map.empty results).runs.toList.flatMap
    fun run => run.results.toList.map fun r =>
      let p := r.properties
      s!"{p.counterexampleStatus} {p.counterexampleQuality} \
        {p.counterexampleChain.map (·.size)}"

/--
info: (["(some unknown) (some whole-verification-unit) (some 1)"],
  true, true, true)
-/
#guard_msgs (whitespace := lax) in
#eval do
  let withSarif ← sarifCexProperties true
  return (withSarif, withSarif == (← sarifCexProperties false),
    withSarif == (← sarifCexProperties true (incremental := true)),
    withSarif == (← sarifCexProperties false (incremental := true)))

/-- A procedure with a passing and a failing assertion, the latter after a `havoc`. -/
def mixedPgm : Program :=
#strata
program Core;
procedure M(out x : int)
{
  x := 0;
  assert [ok]: x == 0;
  havoc x;
  assert [hv]: x != 7;
};
#end

/-- The SARIF document of `mixedPgm` under `advisory`, and the SARIF status each result's
    `sourceCounterexampleProperties` gives read directly. -/
def mixedSarif (sarif : Bool) (vcgen : Core.VCGenMode := .symbolic) :
    IO (String × List String) := do
  let results ← Core.verify mixedPgm (options := { VerifyOptions.quiet with
    celMode := some .advisory, outputSarif := sarif, vcgen })
  pure (Strata.Sarif.toPrettyJsonString (Core.Sarif.vcResultsToSarif .deductive Map.empty results),
    results.toList.map fun r =>
      s!"{r.obligation.label} {r.sourceCounterexampleProperties.map (·.1)}")

-- The deferred and eager paths give the same SARIF document, passing result included, and
-- the same properties read directly; the failure after the `havoc` is confirmed.
/-- info: (["ok none", "hv (some genuine)"], true, true) -/
#guard_msgs in
#eval do
  let (doc, direct) ← mixedSarif true
  let (doc', direct') ← mixedSarif false
  let (docWP, _) ← mixedSarif true (vcgen := .wp)
  let (docWP', _) ← mixedSarif false (vcgen := .wp)
  return (direct, doc == doc' && direct == direct', docWP == docWP')

-- Under `--vcgen symbolic` and `gating` the failure after the `havoc` is confirmed: the
-- replay reads the value the model gives the `havoc`'s name.
/--
info:
Obligation: ok
Property: assert
Result: ✅ pass

Obligation: hv
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify mixedPgm
  (options := { VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/-! ## The check the reconstruction gate does not decide

Under `gating` the gate decides an assertion's validity check only; its satisfiability check
keeps the Core phases' model validation, as under `off` and `advisory`. The loop never exits,
so the code after it is unreachable, and a satisfiability model the loop abstraction admits
is not a run that reaches it. -/

/-- A loop that never exits, then an assertion. -/
private def noExitPgm :=
#strata
program Core;
procedure L()
{
  var i : int := 0;
  while (int.lt(i, 10))
    invariant int.le(0, i)
  {
    i := i;
  }
  assert [holds]: int.ge(i, 10);
};
#end

-- In bug-finding mode `gating` reports `holds` as `off` does, not as satisfiable.
/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ❓ satisfiable

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ❓ unknown

Obligation: holds
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify noExitPgm
  (options := { VerifyOptions.quiet with checkMode := .bugFinding, celMode := some .gating })

-- Control: `off`.
/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ❓ satisfiable

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ❓ unknown

Obligation: holds
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify noExitPgm
  (options := { VerifyOptions.quiet with checkMode := .bugFinding, celMode := some .off })

/-! The VC check runs on the check the gate decides only. The satisfiability check of `holds`
below is not VC-checked under `gating`: its model reads the uninterpreted `f`, which the check
cannot evaluate, and it keeps the reachability `off` reports at `--check-level full`. With an
inconsistent axiom pruned away (`--remove-irrelevant-axioms precise`), no VC check promotes that
satisfiability check either: `holds` is reported as under `off`. -/

/-- An assertion that holds, after an assumption over an uninterpreted function. -/
private def uninterpPgm :=
#strata
program Core;
function f(x : int) : int;
procedure P(x : int) { assume int.gt(f(x), 0); assert [holds]: int.ge(f(x), 0); };
#end

/-- An assertion that holds, in a program whose axiom is inconsistent. -/
private def badAxiomPgm :=
#strata
program Core;
function g(x : int) : int;
axiom [gbad]: forall x : int :: int.gt(g(x), 0) && int.lt(g(x), 0);
procedure P(x : int)
{
  var s : Sequence int := Sequence.build(Sequence.empty<int>(), x);
  assume int.gt(x, 0);
  assert [holds]: int.gt(Sequence.length(s), 0);
};
#end

/-- Each result of `pgm` under `--check-level full`, `options` and each mode, in the default
    order without contextual rewriting (`pipelineWithoutContextualRewrite`), so that `holds`
    reaches the solver: contextual rewriting proves it from the sequence's length. -/
private def fullLevel (pgm : StrataDDM.SourcedProgram) (options : VerifyOptions) : IO Unit := do
  for m in [CELMode.off, .gating] do
    let o := { options with checkLevel := .full, celMode := some m }
    let rs ← Core.verify pgm (options := o)
      (pipeline := some (← IO.ofExcept (Core.pipelineWithoutContextualRewrite o)))
    IO.println s!"{repr m}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.CELMode.off: [holds ✅ always true and is reachable from declaration entry]
Core.CELMode.gating: [holds ✅ always true and is reachable from declaration entry]
-/
#guard_msgs in
#eval fullLevel uninterpPgm VerifyOptions.quiet

/--
info: Core.CELMode.off: [holds ✔️ always true if reached]
Core.CELMode.gating: [holds ✔️ always true if reached]
-/
#guard_msgs in
#eval fullLevel badAxiomPgm { VerifyOptions.quiet with removeIrrelevantAxioms := .Precise }

/-! A run that lifts counterexamples asks the model for the variables a definition on the path
reads, here `x` of `y := x + 1`: the VC check needs it to evaluate `y`, so `t`, which fails only
at `x == 5`, is confirmed on both back ends. -/

/-- An assertion that fails at one value of an input, read through a definition. -/
private def defReadPgm :=
#strata
program Core;
procedure P(x : int) { var y : int := int.add(x, 1); assert [t]: y != 6; };
#end

/--
info: per-obligation: [t ❌ fail]
incremental: [t ❌ fail]
-/
#guard_msgs in
#eval do
  for incremental in [false, true] do
    let rs ← Core.verify defReadPgm
      (options := { VerifyOptions.quiet with celMode := some .gating, incremental })
    IO.println s!"{if incremental then "incremental" else "per-obligation"}: \
      {rs.toList.map fun (r : Core.VCResult) => s!"{r.obligation.label} {r.formatOutcome}"}"

end Strata.CELModeTest

end
