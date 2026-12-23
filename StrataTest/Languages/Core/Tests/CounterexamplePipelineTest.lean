/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.RuntimeCompositionProof
meta import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

/-! # Runtime composition of counterexample back-links

Tests of the counterexample back-links the verification pipeline records per phase
(`RuntimeBackLink`) and of their composition (`composeRuntimeBackLinks`):

* composition order, the empty outcome an unavailable phase produces, and agreement with
  the proved composition `composeTargeted`;
* the direct-assertion link (`directAssertionBackLink`) on a unit that fails the target,
  on a unit that does not, and on an empty unit;
* the links the built-in phases and two caller phases build, and the order in which
  `runTransformsWithBackLinks` records them;
* the reconstruction inputs `selectReconstructionInputs` returns with and without an
  extraction link, and the reuse of a VC check's verdict by `SMT.Result.toValuation`;
* the phase names of the default pipeline;
* the default pipeline end to end: composing its links for a target the destination
  statement does not fail gives the empty outcome, and for a target the downstream program
  fails gives a genuine counterexample of the source program. -/

meta section

namespace CounterexamplePipelineTest

local instance : Core.LiftWorkBudget := Core.testLiftWorkBudget

open Core Lambda Imperative

/-- The environment with the empty store and the Core factory. -/
private def env : IEnv Expression := {
  store := .ofStore fun _ => none
  factory := Core.Factory }
/-- A terminated counterexample with no oracle choices. -/
private def baseCex : CexA Expression Command := {
  cfg := .terminal env
  oracle := [] }
/-- The outcome claiming `baseCex` at fuel 0, with no unconfirmed slices. -/
private def baseOutcome : BackLinkOutcome Expression Command := ⟨[], .confirmed baseCex 0⟩

/-- A placeholder assertion target labelled `t`, passed to the back-link builders. -/
private def tgt : Imperative.AssertId Expression := { label := "t", md := .empty }
/-- The procedure environment with no procedures. -/
private def piEnv : String → Option Procedure := fun _ => none

/-- Append `marker` to the oracle of the chain head, preserving the outcome shape. -/
private def markTop (marker : Expression.Expr) :
    BackLinkOutcome Expression Command → BackLinkOutcome Expression Command
  | ⟨t :: ts, c⟩ => ⟨{ t with oracle := t.oracle ++ [marker] } :: ts, c⟩
  | ⟨[], .confirmed t f⟩ => ⟨[], .confirmed { t with oracle := t.oracle ++ [marker] } f⟩
  | ⟨[], .unconfirmed _⟩ => .empty

/-- A linked back-link named `name` that appends `marker` to the head's oracle. -/
private def link (name : String) (marker : Expression.Expr)
    : RuntimeBackLink :=
  .linked (fun _tgt _n _pi => { name, lift := fun _st => markTop marker })

/-- The oracle of the first slice of an outcome's chain. -/
private def oracle? : BackLinkOutcome Expression Command → Option (List Expression.Expr)
  | o => o.chain.head?.map (·.oracle)

/-- The outcome's chain is empty. -/
private def isAbsent (o : BackLinkOutcome Expression Command) : Bool := o.chain.isEmpty

-- Links are stored in forward order and applied in reverse order.
#guard oracle? (composeRuntimeBackLinks (.assert tgt) piEnv
  [link "outer" Core.true, link "inner" Core.false] baseOutcome) ==
  some [Core.false, Core.true]

-- An unavailable phase (no back-link) makes the outcome empty; a linked phase named
-- `experimental` composes like any other.
#guard isAbsent
  (composeRuntimeBackLinks (.assert tgt) piEnv [.unavailable "prefixes"] baseOutcome)
#guard oracle? (composeRuntimeBackLinks (.assert tgt) piEnv
  [link "experimental" Core.true] baseOutcome) == some [Core.true]

/-- The runtime composition of `links` and `composeTargeted` over the links' targeted
    readings and the units the runtime fold threads give the same head oracle. -/
private def runtimeVsProved (links : List RuntimeBackLink) : Bool :=
  oracle? (composeRuntimeBackLinks (.assert tgt) piEnv links baseOutcome) ==
    oracle? (composeTargeted (runtimeTargeted piEnv (.assert tgt) none links)
      (runtimeUnits (.assert tgt) none links) (.assert tgt) baseOutcome)
#guard runtimeVsProved [link "a" Core.true, link "b" Core.false, link "c" Core.true]
#guard runtimeVsProved [link "a" Core.true, .unavailable "u", link "c" Core.false]
#guard oracle? (composeTargeted
  (runtimeTargeted piEnv (.assert tgt) none [link "a" Core.true, link "b" Core.false])
    (runtimeUnits (.assert tgt) none [link "a" Core.true, link "b" Core.false])
  (.assert tgt) baseOutcome) == some [Core.false, Core.true]

/-- The unit `assert [t]: false`. -/
private def assertUnit : List Statement := [.cmd (.cmd (.check "t" Core.false .empty))]
/-- The counterexample at the start of `assertUnit` in the empty store. -/
private def startCex : CexA Expression Command := {
  cfg := .stmts assertUnit env
  oracle := [] }
/-- The outcome is a lone claim with no unconfirmed slices. -/
private def isProvedTop (o : BackLinkOutcome Expression Command) : Bool := o.isFail
-- `directAssertionBackLink` replays the unit it is given: on `assertUnit` the target
-- `t` fails, so the outcome is a lone claim.
#guard isProvedTop ((directAssertionBackLink piEnv tgt "direct").lift assertUnit
  ⟨[startCex], .unconfirmed .notGenuine⟩)
/-- The outcome has no claim and exactly one unconfirmed slice. -/
private def isSlicesOnly (o : BackLinkOutcome Expression Command) : Bool :=
  o.claim.isNone && o.slices.length == 1
-- A target the unit does not fail: no claim, and the rebuilt top-level slice is kept
-- unconfirmed.
#guard isSlicesOnly
  ((directAssertionBackLink piEnv { tgt with label := "missing" } "direct").lift
    assertUnit ⟨[startCex], .unconfirmed .notGenuine⟩)
-- An empty unit (a procedure the phase synthesized) gives the empty outcome.
#guard isAbsent ((directAssertionBackLink piEnv tgt "direct").lift [] ⟨[startCex],
    .unconfirmed .notGenuine⟩)

/-- The program with no declarations. -/
private def emptyProgram : Program := { decls := [] }
-- An assertion phase builds a link that passes the outcome through unchanged.
#guard match (ProgramFact.assertPhase .noCFGBodies).buildBackLink emptyProgram emptyProgram with
  | .linked build _ _ =>
      oracle? ((build (.assert tgt) none piEnv).lift [] baseOutcome) == some []
  | .linkedRenaming .. | .unavailable _ => false

/-- The phase names of `corePipelinePhases` under `options`, in execution order. -/
private def phaseNames (options : VerifyOptions := .default) : List String :=
  (corePipelinePhases options).map (·.phase.name)

/-- An assertion obligation labelled `t` whose goal is `false`. -/
private def testObligation : ProofObligation Expression :=
  { label := "t", property := .assert, assumptions := [], obligation := Core.false,
    metadata := #[] }
/-- An extraction link with no entry statements and no events, targeting `t`. -/
private def testLink : ObligationExtraction.ExtractBackLink :=
  { procName := "", entryStatements := [], targetLabel := "t", events := [] }
-- An obligation with no extraction link has no reconstruction inputs; with a link, a
-- cover and an assert both have inputs (here a can't-validate verdict, as the solver
-- returned no model).
#guard (selectReconstructionInputs .cover (.unknown none) (.unknown none) ∅ Core.Factory
    testObligation none).isNone
#guard (selectReconstructionInputs .assert (.unknown none) (.unknown none) ∅ Core.Factory
    testObligation none).isNone
#guard ((selectReconstructionInputs .cover (.unknown none) (.unknown none) ∅ Core.Factory
    testObligation (some (testObligation, testLink))).map fun (_, verdict, link, lob) =>
      (verdict, link.targetLabel, lob.label))
  == some (.cantValidate "no model", "t", "t")
#guard ((selectReconstructionInputs .assert (.unknown none) (.unknown none) ∅ Core.Factory
    testObligation (some (testObligation, testLink))).map fun (_, verdict, link, lob) =>
      (verdict, link.targetLabel, lob.label))
  == some (.cantValidate "no model", "t", "t")
-- The level-`(b)` verdict is the verdict of a VC check already run on the same model (here
-- a stand-in `spurious`), and is evaluated afresh when that check read another model (the
-- goal `false` makes the empty model a genuine counterexample).
#guard (Core.SMT.Result.toValuation (.unknown none) ∅ Core.Factory vcCheckDefaultFuel testObligation
    (lifted := some []) (checked? := some ([], .spurious))).2 == .spurious
#guard (Core.SMT.Result.toValuation (.unknown none) ∅ Core.Factory vcCheckDefaultFuel testObligation
    (lifted := some []) (checked? := some ([(⟨"x", ()⟩, Core.true, true)], .spurious))).2
  == .genuine

/-- The phase names of the default pipeline. -/
private def defaultNames := phaseNames

-- The default execution order of the built-in phases.
#guard defaultNames == ["typeCheck", "desugarAsserts", "eraseAscriptions", "assertNoCFGBodies",
  "callElim", "termCheck", "precondElim", "seqTotalize", "insertLoopInvariantAsserts", "loopElim",
  "genOpaqueTypeParams", "monomorphizeFunctions", "simplify",
  "nondetElim",
  "declObligations", "wp", "ssa", "wpLoop", "betaReduce", "contextualRewrite", "lambdaLift",
  "separateVarNames", "stringsToSmt"]

-- Targeted verification contributes both procedure-filter executions.
#guard (phaseNames { VerifyOptions.default with proceduresToVerify := some ["p"] }).count
  "filterProcedures" == 2

/-- A caller phase built with `modelPreservingPipelinePhase`, which records no back-link. -/
private def prefixesPhase : PipelinePhase :=
  modelPreservingPipelinePhase "unlinkedPrefix" (fun program => pure (false, program))

/-- A caller phase with an explicit back-link that passes the outcome through unchanged. -/
private def explicitLinkedPrefixPhase : PipelinePhase where
  transform := fun program => pure (false, program)
  phase.name := "explicitLinkedPrefix"
  buildBackLink := fun _ _ => .linked (fun _tgt _n _pi => {
    name := "explicitLinkedPrefix"
    lift := fun _st outcome => outcome })

#guard match explicitLinkedPrefixPhase.buildBackLink emptyProgram emptyProgram with
  | .linked build _ _ => oracle? ((build (.assert tgt) none piEnv).lift [] baseOutcome) == some []
  | .linkedRenaming .. | .unavailable _ => false
#guard match prefixesPhase.buildBackLink emptyProgram emptyProgram with
  | .unavailable "unlinkedPrefix" => true
  | _ => false

/-- The name of a link built for `tgt`, or `unavailable` for a phase with no back-link. -/
private def linkName : RuntimeBackLink → String
  | .linked build _ _ | .linkedRenaming build _ _ _ => (build (.assert tgt) none piEnv).name
  | .unavailable _ => "unavailable"

-- `runTransformsWithBackLinks` records one link per successful phase, in execution order.
/-- info: ["assertNoCFGBodies", "explicitLinkedPrefix"] -/
#guard_msgs in
#eval do
  let (_, _, links) ← EIO.toIO (fun _ => IO.Error.userError "transform failed")
    (runTransformsWithBackLinks emptyProgram
      [ProgramFact.assertPhase .noCFGBodies, explicitLinkedPrefixPhase])
  return (links inferInstance).map linkName

-- Every built-in phase builds a link named after the phase.
#guard (corePipelinePhases).all fun phase =>
  linkName (phase.buildBackLink emptyProgram emptyProgram) == phase.phase.name

/-- The procedure `P` whose body is `assert [end-to-end]: false`. -/
private def endToEndProgram : Program := { decls := [.proc {
  header := { name := ⟨"P", ()⟩, typeArgs := [], inputs := [], outputs := [] }
  spec := { preconditions := [], postconditions := [] }
  body := .structured [.cmd (.cmd (.check "end-to-end" Core.false #[]))] false } #[]] }

/-- Run the default pipeline on `endToEndProgram`: the output program, the final factory,
    and the recorded links. -/
private def runEndToEnd : IO (Program × @Lambda.Factory CoreLParams × List RuntimeBackLink) := do
  let options := { VerifyOptions.default with verbose := .quiet }
  let pipeline ← match coreValidatedPipeline (options := options) with
    | .ok pipeline => pure pipeline.phases
    | .error error => throw (IO.userError error)
  let (output, state, links) ← EIO.toIO (fun _ => IO.Error.userError "transform failed")
    (runTransformsWithBackLinks endToEndProgram pipeline
      (initState := { Transform.CoreTransformState.emp with factory := Core.Factory }))
  return (output, state.factory, links inferInstance)

/-- The counterexample at the statement `assert [end-to-end]: false` in the empty store with
    factory `F`. -/
private def endToEndCex (F : @Lambda.Factory CoreLParams) : CexA Expression Command := {
  cfg := .stmt (.cmd (.cmd (.check "end-to-end" Core.false #[]))) {
    store := .ofStore fun _ => none, factory := F }
  oracle := [] }

-- Running the default pipeline on `endToEndProgram` records a link for each of the 22
-- phases; composing them for the target `t`, which the destination statement does not
-- fail, gives the empty outcome.
/-- info: (23, true) -/
#guard_msgs in
#eval do
  let (_, F, links) ← runEndToEnd
  let composed := composeRuntimeBackLinks (.assert tgt) piEnv links
      ⟨[], .confirmed (endToEndCex F) 1⟩
  return (links.length, isAbsent composed && composed.claim.isNone)

/-- The target `assert [end-to-end]: false` of `endToEndProgram`. -/
private def endToEndTarget : Imperative.AssertId Expression :=
  { label := "end-to-end", md := #[] }

/-- The procedure environment of a program. -/
private def piOf (p : Program) : String → Option Procedure :=
  fun n => Program.Procedure.find? p ⟨n, ()⟩

/-- The enforcing strict replay of `cex` at fuel `f` under `π` (`genuineEnforced`, equivalent
    to `genuineFeasible`) reaches a failing occurrence of `endToEndTarget`. -/
private def failsEndToEnd (π : String → Option Procedure) (cex : CexA Expression Command)
    (f : Nat) : Bool :=
  (runReplay (runCoreInterp (m := ReplayM Expression) π f cex.cfg)
    { oracleConfig := .strict, interruptOn := enforceInterrupt endToEndTarget f }
    (assertFailureHalt endToEndTarget f) cex.oracle).1 == .genuine

-- The downstream program fails `endToEndTarget` at the destination statement; composing the
-- 20 links for that target from procedure `P` gives a lone claim, with no oracle choices, at
-- the top of a one-statement source unit, whose replay at the claimed fuel on the source
-- program fails the target: a genuine counterexample of the source.
/-- info: (true, 0, 10000, 0, 1, true) -/
#guard_msgs in
#eval do
  let (output, F, links) ← runEndToEnd
  let composed := composeRuntimeBackLinks (.assert endToEndTarget) (piOf endToEndProgram) links
    ⟨[], .confirmed (endToEndCex F) 1⟩ (some "P")
  let (cex, f) ← match composed.claim.get? with
    | some claim => pure claim
    | none => throw (IO.userError "no claim")
  let unitLength := match cex.cfg with
    | .stmts ss _ => ss.length
    | _ => 0
  return (failsEndToEnd (piOf output) (endToEndCex F) 1, composed.slices.length, f,
    cex.oracle.length, unitLength, failsEndToEnd (piOf endToEndProgram) cex f)

end CounterexamplePipelineTest

end -- meta section
