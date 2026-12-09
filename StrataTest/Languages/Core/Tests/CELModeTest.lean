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
(`outputSarif`), which reports it; otherwise it does not run it, as `off` never does.
-/

namespace Strata.CELModeTest
open _root_.Core (CELMode VerifyOptions)

#guard CELMode.ofString? "off" == some .off
#guard CELMode.ofString? "advisory" == some .advisory
#guard CELMode.ofString? "gating" == some .gating
#guard CELMode.ofString? "Gating" == none
#guard VerifyOptions.default.celMode == .off
#guard !{ VerifyOptions.default with outputSarif := true }.liftsCounterexamples
#guard !{ VerifyOptions.default with celMode := .advisory }.liftsCounterexamples
#guard { VerifyOptions.default with outputSarif := true, celMode := .advisory }.liftsCounterexamples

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
#eval Core.verify quantPgm (options := { VerifyOptions.quiet with celMode := .off })

/--
info:
Obligation: bad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify quantPgm (options := { VerifyOptions.quiet with celMode := .advisory })

/--
info:
Obligation: bad
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify quantPgm (options := { VerifyOptions.quiet with celMode := .gating })

/-- The reconstruction state each mode leaves on the result. -/
def reconstructionState (mode : CELMode) (sarif : Bool := false) : IO (List String) := do
  let results ← Core.verify quantPgm
    (options := { VerifyOptions.quiet with celMode := mode, outputSarif := sarif })
  pure <| results.toList.map fun r =>
    match r.reconstruction with
    | .pending _ => "pending"
    | .reconstructed _ => "reconstructed"
    | .reconstructedCFG _ => "reconstructed at a CFG"

/-- info: (["pending"], ["pending"], ["reconstructed"], ["pending"], ["reconstructed"]) -/
#guard_msgs in
#eval do
  return (← reconstructionState .off, ← reconstructionState .advisory,
    ← reconstructionState .advisory (sarif := true), ← reconstructionState .off (sarif := true),
    ← reconstructionState .gating)

/-- The SARIF `counterexample*` properties of each result under `advisory`. -/
def sarifCexProperties (sarif : Bool) (incremental : Bool := false) : IO (List String) := do
  let results ← Core.verify quantPgm (options := { VerifyOptions.quiet with
    celMode := .advisory, outputSarif := sarif, incremental })
  pure <| (Core.Sarif.vcResultsToSarif .deductive Map.empty results).runs.toList.flatMap
    fun run => run.results.toList.map fun r =>
      let p := r.properties
      s!"{p.counterexampleStatus} {p.counterexampleQuality} \
        {p.counterexampleChain.map (·.size)}"

-- Without `outputSarif` the run does not lift, so a SARIF document built from its results
-- reports no counterexample.
/--
info: (["(some unknown) (some whole-verification-unit) (some 1)"],
  ["none none none"], true, true)
-/
#guard_msgs (whitespace := lax) in
#eval do
  let withSarif ← sarifCexProperties true
  let without ← sarifCexProperties false
  return (withSarif, without,
    withSarif == (← sarifCexProperties true (incremental := true)),
    without == (← sarifCexProperties false (incremental := true)))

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
    celMode := .advisory, outputSarif := sarif, vcgen })
  pure (Strata.Sarif.toPrettyJsonString (Core.Sarif.vcResultsToSarif .deductive Map.empty results),
    results.toList.map fun r =>
      s!"{r.obligation.label} {r.sourceCounterexampleProperties.map (·.1)}")

-- With SARIF output the failure after the `havoc` is confirmed under both VC generators;
-- without it the run does not lift, so no result carries a counterexample status.
/--
info: (["ok none", "hv (some genuine)"], ["ok none", "hv (some genuine)"],
  ["ok none", "hv none"])
-/
#guard_msgs (whitespace := lax) in
#eval do
  return ((← mixedSarif true).2, (← mixedSarif true (vcgen := .wp)).2, (← mixedSarif false).2)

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
  (options := { VerifyOptions.quiet with vcgen := .symbolic, celMode := .gating })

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
Obligation: insertLoopInvAssert_invariant_loop_0_0
Property: assert
Result: ❓ unknown: entry, maintenance

Obligation: holds
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify noExitPgm
  (options := { VerifyOptions.quiet with checkMode := .bugFinding, celMode := .gating })

-- Control: `off`.
/--
info:
Obligation: insertLoopInvAssert_invariant_loop_0_0
Property: assert
Result: ❓ unknown: entry, maintenance

Obligation: holds
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify noExitPgm
  (options := { VerifyOptions.quiet with checkMode := .bugFinding, celMode := .off })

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
    let o := { options with checkLevel := .full, celMode := m }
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

/-! The model gives the variables a definition on the path reads, here `x` of `y := x + 1`,
which the VC check needs to evaluate `y`, so `t`, which fails only at `x == 5`, is confirmed on
both back ends. -/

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
      (options := { VerifyOptions.quiet with celMode := .gating, incremental })
    IO.println s!"{if incremental then "incremental" else "per-obligation"}: \
      {rs.toList.map fun (r : Core.VCResult) => s!"{r.obligation.label} {r.formatOutcome}"}"

/-- No call, no loop: `bad` fails for `x = 4`. -/
def plain : Program :=
#strata
program Core;
procedure p(x : int)
spec { requires [pos]: int.le(0, x); }
{
  var y : int;
  y := int.add(x, 1);
  assert [bad]: y != 5;
};
#end

/-- The verdict of `bad` in `plain` under `--cel-mode gating`, with each VC generator. -/
def plainGating : IO Unit := do
  for vcgen in [Core.VCGenMode.symbolic, .wp] do
    let options := { VerifyOptions.quiet with vcgen, solver := "z3", celMode := .gating }
    for r in ← Core.verify plain (options := options) do
      if r.obligation.label == "bad" then
        IO.println s!"{repr vcgen}: {r.formatOutcome}"

/-- info: Core.VCGenMode.symbolic: ❌ fail
Core.VCGenMode.wp: ❌ fail
-/
#guard_msgs in
#eval plainGating

end Strata.CELModeTest

end
