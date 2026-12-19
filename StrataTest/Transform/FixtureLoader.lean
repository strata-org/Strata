/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.Cli.CoreCommands
public meta import Strata.Languages.Core
public meta import StrataDDM.Elab.LoadedDialects
import StrataDDM.Integration.Lean.HashCommands

/-! # Loading the counter fixtures

The reader for the test programs in `StrataTest/Transform/CounterFixtures/`:
parse and translate a fixture at build time. The lib builds from the package
root, where the fixture paths resolve. (`HeapLayoutFacts` reads `HiddenAlloc`
by its raw path: that test wants the untranslated bytes.) -/

public meta section

namespace StrataTest.CounterFixtures

/-- Parse a heap client. The Core grammar supplies the heap vocabulary natively;
    `Heap.Concrete.elaborate` later installs the concrete definitions. -/
def textClient (name client : String) : IO Core.Program := do
  let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
  let text := "program Core;\n" ++ client
  let .program parsed ← StrataDDM.readStrataText fm name text.toUTF8
    | throw (IO.userError s!"{name}: expected a Core program")
  IO.ofExcept (Strata.strataProgramToCore parsed)

/-- Read the client's bytes using the ordinary opt-in CLI path. -/
def parsedFixture (name : String) : IO (StrataDDM.Program × Lean.Parser.InputContext) := do
  let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
  Strata.Cli.readStrataProgram fm s!"StrataTest/Transform/CounterFixtures/{name}.core.st"

/-- Source datatype and definitions received by the verifier from an opted-in file. -/
def concreteFixture (name : String) : IO Core.Program := do
  let (parsed, ctx) ← parsedFixture name
  IO.ofExcept (Strata.strataProgramToCore parsed ctx (heapApi := true))

/-- The reader's output before elaboration: the bare client, with its expressions
    retaining their source locations. -/
def fixture (name : String) : IO Core.Program := do
  let (parsed, ctx) ← parsedFixture name
  IO.ofExcept (Strata.strataProgramToCore parsed ctx)

/-- The two concrete layouts: the default monolithic model (no extra phase, `none`)
    and the optional per-field representation split. -/
def layouts : List (Option Core.PipelinePhase) := [none, some Strata.Core.passPerFieldModel]

def layoutName : Option Core.PipelinePhase → String
  | none => "monolithic"
  | some ph => ph.phase.name

/-- Run the concrete source directly, or enable the optional representation split. -/
def verifyLayout (program : Core.Program) (layout : Option Core.PipelinePhase)
    (options : Core.VerifyOptions) : IO Core.VCResults := do
  let options := { options with heapApi := true }
  let phases := Strata.Core.corePipelinePhases options
  let phases := match layout with
    | none => phases
    | some ph => ph :: phases
  let pipeline ← IO.ofExcept (Strata.Core.validatePipeline phases)
  (Strata.Core.verifyProgram program options (pipeline := pipeline)).toIO IO.userError

/-- The result for `label` in `results`, which the solver checked without an error, so that
    a check that it is not certified cannot pass vacuously; a failure names `site`. -/
def checkedLabel (results : Core.VCResults) (site label : String) : IO Core.VCResult := do
  let some r := results.find? (·.obligation.label == label)
    | throw (IO.userError s!"{site}: missing {label}")
  if r.notChecked.isSome || r.hasSMTError then
    throw (IO.userError s!"{site}/{label}: not checked: {r.formatOutcome}")
  if let .error e := r.outcome then throw (IO.userError s!"{site}/{label}: {e}")
  return r

/-- On both layouts under `options`, every label in `valid` passes and every label in
    `invalid` is checked and does not pass; a failure names `site`, the layout and the
    label. -/
def checkLabels (site : String) (program : Core.Program) (valid invalid : List String)
    (options : Core.VerifyOptions) : IO Unit := do
  for layout in layouts do
    let site := s!"{site}/{layoutName layout}"
    let results ← verifyLayout program layout options
    for (labels, pass) in [(valid, true), (invalid, false)] do
      for label in labels do
        let r ← checkedLabel results site label
        unless r.isSuccess == pass do
          throw (IO.userError s!"{site}/{label}: {r.formatOutcome}")

/-- Admit the client text `client` under `Heap.Concrete.elaborate`, then `checkLabels`. -/
def textVerdicts (name client : String) (valid invalid : List String)
    (options : Core.VerifyOptions) : IO Unit := do
  let p ← textClient name client
  if let .error msg := Core.Heap.Concrete.elaborate p then
    throw (IO.userError s!"{name}: refused: {msg.message}")
  checkLabels name p valid invalid options

/-- Read the raw validity verdict before any source-model validation. -/
def rawValidity (results : Core.VCResults) (label site : String) :
    IO (Core.VCResult × Core.SolverPhaseLog) := do
  let some vc := results.find? (·.obligation.label == label)
    | throw (IO.userError s!"{site}: missing assertion")
  let .ok outcome := vc.outcome | throw (IO.userError s!"{site}: {vc.formatOutcome}")
  let #[answer] := outcome.solverLog.flatten.filter (·.phase == "solver.val")
    | throw (IO.userError s!"{site}: expected one raw validity result")
  return (vc, answer)

/-- A known reachable source failure must remain possible in both layouts' VCs.
    `unknown` is acceptable here: a solver may miss the failure, but must never
    prove its absence. Deliberately, no configuration is required to be decisive:
    these failures sit on paths through `Heap.new`, where the verdict demotion
    reports unknown by design, so a decisiveness pin would encode solver luck. -/
def checkSourceCounterexample (name label : String) : IO Unit := do
  let program ← fixture name
  for layout in layouts do
    let mut answered := 0
    for solver in ["cvc5", "z3"] do
      let options := { Core.VerifyOptions.quiet with solver, solverTimeout := 10 }
      let results ← verifyLayout program layout options
      let site := s!"{name}/{layoutName layout}/{solver}/{label}"
      -- A solver hitting its own time budget decides nothing either way: skip,
      -- as `HeapSolverPortfolio.checkRawVerdicts` does.
      if (results.find? (·.obligation.label == label)).any
          (·.outcome matches .error (.solverTimeout _)) then continue
      let (vc, answer) ← rawValidity results label site
      if vc.notChecked.isSome || vc.hasSMTError then throw (IO.userError s!"{site}: {vc.formatOutcome}")
      match answer.result with
      | .unsat => throw (IO.userError s!"{site}: lowering ruled out the known source failure")
      | .err msg => throw (IO.userError s!"{site}: {msg}")
      | .sat _ | .unknown _ => pure ()
      if vc.isSuccess then throw (IO.userError s!"{site}: certified a source-invalid assertion")
      answered := answered + 1
    -- The claim is per layout — each lowering must keep the failure possible — so a
    -- layout whose every solver timed out leaves that half of the check vacuous.
    if answered == 0 then
      throw (IO.userError s!"{name}/{layoutName layout}/{label}: every solver timed out")

end StrataTest.CounterFixtures

end
