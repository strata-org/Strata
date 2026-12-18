/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core
public import Strata.Transform.StringsToSmt

/-! # Helpers shared by the `stringsToSmt` tests

Parsing a test program, running a list of phases on it, the program after the phases of an
order with `stringsToSmt`, and verification. Every default order runs the phase last; these run
the default order with it (`Strata.Core.withStringsToSmt`, which leaves it last) unless given
another. -/

public section

namespace Strata.Test.StringsToSmtUtil

open Strata

/-- `p` as a Core program. -/
def parse (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

/-- `runPhases`, with the transform state the last phase leaves (its factory, for one). -/
def runPhasesState (phases : List Core.PipelinePhase) (p : Core.Program)
    (st : Core.Transform.CoreTransformState := .emp) :
    Except String (Core.Program × Core.Transform.CoreTransformState) :=
  let step (q : Core.Program) (ph : Core.PipelinePhase) :
      Core.Transform.CoreTransformM Core.Program := do
    let (_, out) ← ph.transform q
    return out
  match (phases.foldlM step p).run st with
  | (.ok out, st') => .ok (out, st')
  | (.error e, _) => .error (toString e.message)

/-- Run `phases` on `p`, from the state `st`. -/
def runPhases (phases : List Core.PipelinePhase) (p : Core.Program)
    (st : Core.Transform.CoreTransformState := .emp) : Except String Core.Program :=
  (runPhasesState phases p st).map (·.1)

/-- `phases` up to the one named `last`, included, run on `p` from Core's factory, with the
    transform state they leave. -/
def runUpToState (phases : List Core.PipelinePhase) (last : String) (p : Core.Program) :
    Except String (Core.Program × Core.Transform.CoreTransformState) :=
  runPhasesState (phases.take ((phases.findIdx (Core.phaseName · == last)) + 1)) p
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }

/-- `phases` up to the one named `last`, included, run on `p` from Core's factory. -/
def runUpTo (phases : List Core.PipelinePhase) (last : String) (p : Core.Program) :
    Except String Core.Program :=
  (runUpToState phases last p).map (·.1)

/-- The default order with `stringsToSmt` (`Strata.Core.withStringsToSmt`), at `options`. -/
def withPhase (options : Core.VerifyOptions := .quiet) : List Core.PipelinePhase :=
  match Strata.Core.withStringsToSmt (Core.corePipelinePhases options) with
  | .ok ps => ps
  | .error e => panic! e

/-- `p` after the phases of `withPhase` up to `stringsToSmt`, included. -/
def translated (p : StrataDDM.Program) : Except String Core.Program :=
  runPhases withPhase (parse p)
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }

/-- Print the declarations of `p` that `keep` selects, after the phases of the default pipeline
    up to `stringsToSmt`, or the error that stopped them. -/
def showTranslatedDecls (p : StrataDDM.Program) (keep : Core.Decl → Bool) : IO Unit :=
  match translated p with
  | .ok out => IO.println (Core.formatProgram { decls := out.decls.filter keep }).pretty
  | .error e => IO.println s!"error: {e}"

/-- `showTranslatedDecls` of the procedure `name` and the membership predicates it may read. -/
def showTranslatedProc (p : StrataDDM.Program) (name : String) : IO Unit :=
  showTranslatedDecls p fun
    | .proc q _ => q.header.name.name == name
    | .func f _ => (f.name.name.splitOn ".In.").length > 1
    | _ => false

/-- `showTranslatedDecls` of the declarations that declare a name in `names`. -/
def showTranslatedNamed (p : StrataDDM.Program) (names : List String) : IO Unit :=
  showTranslatedDecls p fun d => d.names.any (names.contains ·.name)

/-- The label and verdict of each obligation of `p`, verified with `options` and the pipeline
    `phases` (refused when they do not compose), `withPhase options` when none is given. With
    `exact`, the order is validated as given, without the repairs of
    `validatePipelineFromRepairing` (moving `stringsToSmt` last), for a test that runs a phase
    after it on purpose. -/
def verdictLines (p : Core.Program) (options : Core.VerifyOptions := .quiet)
    (phases : Option (List Core.PipelinePhase) := none) (exact : Bool := false) :
    IO (List String) := do
  let ps := phases.getD (withPhase options)
  let v := if exact then Strata.Core.validatePipelineFromExact Core.ProgramFactSet.empty ps
    else Strata.Core.validatePipeline ps
  let pipeline ← match v with
    | .error e => return [s!"refused: {e}"]
    | .ok vp => pure vp
  match ← (Strata.Core.verifyProgram p options (pipeline := some pipeline)).toBaseIO with
  | .ok results => return results.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}"
  | .error e => return [s!"error: {e}"]

/-- Print `verdictLines`. -/
def printVerdicts (p : Core.Program) (options : Core.VerifyOptions := .quiet)
    (phases : Option (List Core.PipelinePhase) := none) (exact : Bool := false) : IO Unit := do
  (← verdictLines p options phases exact).forM IO.println

/-- Verify `p` with `withPhase` and print each obligation's label and verdict. -/
def run (p : StrataDDM.Program) : IO Unit :=
  printVerdicts (parse p)

/-- Whether `stringsToSmt` keeps `p` as it is (`kept`) or translates it (`translated`), or the
    error it stops with. -/
def keptOrTranslated (p : Core.Program) : String :=
  match Core.StringsToSmt.stringsToSmtProgram p with
  | .ok (_, out) =>
    if (Core.formatProgram out).pretty == (Core.formatProgram p).pretty then "kept" else "translated"
  | .error e => e

end Strata.Test.StringsToSmtUtil

end
