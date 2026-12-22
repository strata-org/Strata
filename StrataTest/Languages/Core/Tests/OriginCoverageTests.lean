/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Transform.CallElimPhase
meta import Strata.Transform.CFGLoopElim
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Cli.CoreCommands
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# Every check has a result, and every result is accounted for

`verifyPipeline` fails closed unless each check of the input
program (lemma, assertion, cover, non-free postcondition: `reportedCheckIds`) has a result
traced back to it, and every result traces back to a check of the input or to one a phase
generated (`VCResults.coversOrigins`). These tests mutate the results of a small program and
pin that each mutation fails the check, pin that a run through the default pipeline passes it,
and pin that it is skipped when the pipeline filters procedures.
-/

namespace Strata.OriginCoverageTests

private def translate (t : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

private def checksText :=
#strata
program Core;
lemma [l1]: true;
procedure P() {
  check [a1]: true;
  cover [c1]: true;
};
#end

private def checks : Core.Program := translate checksText

private def ids : List (Imperative.AssertId Core.Expression) := Core.reportedCheckIds checks

/-- A passing result for an obligation with the label and metadata of `a`. -/
private def pass (a : Imperative.AssertId Core.Expression) : Core.VCResult :=
  { obligation := { label := a.label, property := .assert, assumptions := [],
                    obligation := .boolConst Core.valueLoc true, metadata := a.md },
    outcome := .ok { satisfiabilityProperty := .unknown, validityProperty := .unsat } }

private def allPass : Core.VCResults := ids.toArray.map pass

/-- The `i`-th check. -/
private def idAt (i : Nat) : Imperative.AssertId Core.Expression := ids.getD i ⟨"", {}⟩

-- The checks are the lemma, the assertion and the cover, in program order.
#guard ids.map (·.label) == ["l1", "a1", "c1"]

-- One result per check passes.
#guard Core.VCResults.coversOrigins [] ids allPass

-- Several results for one check (as symbolic evaluation gives per path) pass too.
#guard Core.VCResults.coversOrigins [] ids (allPass.push (pass (idAt 1)))

-- A check with no result fails it, and the failure names it.
#guard !Core.VCResults.coversOrigins [] ids (allPass.filter (·.obligation.label != "c1"))
#guard Core.VCResults.originGaps [] ids (allPass.filter (·.obligation.label != "c1")) ==
  ["no result for c1"]

-- A result no check accounts for fails it.
#guard !Core.VCResults.coversOrigins [] ids (allPass.push (pass ⟨"stray", {}⟩))
#guard Core.VCResults.originGaps [] ids (allPass.push (pass ⟨"stray", {}⟩)) ==
  ["unattributed result stray"]

-- Two checks with the same label and metadata cannot be told apart, so the check is skipped for
-- that id: its results are accounted for, and the other ids are still checked.
#guard Core.VCResults.coversOrigins [] (ids ++ [idAt 1]) allPass
#guard Core.VCResults.coversOrigins [] (ids ++ [idAt 1]) (allPass.push (pass (idAt 1)))
#guard !Core.VCResults.coversOrigins [] (ids ++ [idAt 1]) (allPass.filter (·.obligation.label != (idAt 0).label))

-- A result a phase generated (`AssertOrigin.generated`) is accounted for.
private def generating : Core.AbstractedPhase :=
  { name := "gen", origin := some fun a =>
      if a.label == "gen1" then .generated a else .same }

#guard Core.VCResults.coversOrigins [generating] ids (allPass.push (pass ⟨"gen1", {}⟩))
#guard !Core.VCResults.coversOrigins [] ids (allPass.push (pass ⟨"gen1", {}⟩))

/-! ### A user assertion whose label looks generated

A phase marks the checks it adds with a metadata value no program text writes
(`MetaData.markGenerated`), and its origin map reads that mark (`generatedByMark`), not the label.
A user's assertion labeled like a generated check stays the user's, so the coverage check asks it
for a result: a pipeline that dropped it does not pass. -/

private def lookalikeText :=
#strata
program Core;
procedure P() {
  check [r_calls_f_0]: true;
};
#end

private def lookalikeIds : List (Imperative.AssertId Core.Expression) :=
  Core.reportedCheckIds (translate lookalikeText)

private def markPhase : Core.AbstractedPhase :=
  { name := "precondElim", origin := some (Core.generatedByMark "precondElim") }

-- The map does not call it generated: it carries no mark.
#guard match Core.generatedByMark "precondElim" (lookalikeIds.getD 0 ⟨"", {}⟩) with
  | .same => true
  | _ => false
#guard Core.VCResults.coversOrigins [markPhase] lookalikeIds (lookalikeIds.toArray.map pass)
-- Dropping its result fails the check.
#guard !Core.VCResults.coversOrigins [markPhase] lookalikeIds #[]
#guard Core.VCResults.originGaps [markPhase] lookalikeIds #[] == ["no result for r_calls_f_0"]

-- A check carrying the phase's mark is generated, and accounted for.
private def markedCheck : Imperative.AssertId Core.Expression :=
  ⟨"w_calls_g_0", Imperative.MetaData.markGenerated {} "precondElim"⟩

#guard Core.VCResults.coversOrigins [markPhase] lookalikeIds
  ((lookalikeIds.toArray.map pass).push (pass markedCheck))

/-! ### End to end -/

/-- The default pipeline for `options`. -/
private def corePipeline (options : Core.VerifyOptions) :
    Option (Core.ValidatedPipeline Core.ProgramFactSet.empty) :=
  (Core.ValidatedPipeline.ofList (Core.corePipelinePhases options)).toOption

/-- Run `verifyPipeline` on `p` and print its results with `fmt`, or its error. -/
private def runShow (p : Core.Program) (options : Core.VerifyOptions)
    (fmt : Core.VCResults → String)
    (pipeline : Option (Core.ValidatedPipeline Core.ProgramFactSet.empty) := none)
    (solver : Option Core.CoreSMTSolver := none)
    (externalPhases : List Core.AbstractedPhase := []) : IO Unit := do
  match ← (Core.verifyPipeline p "/tmp" options (pipeline := pipeline)
      (solver := solver) (externalPhases := externalPhases)).toBaseIO with
  | .ok rs => IO.println (fmt rs)
  | .error e => IO.println s!"error: {e.message}"

private def runWith (p : Core.Program) (options : Core.VerifyOptions) : IO Unit :=
  runShow p options fun rs => s!"results: {rs.toList.map (·.obligation.label)}"

private def twoProcsText :=
#strata
program Core;
procedure P() {
  check [a1]: true;
};
procedure Q() {
  check [b1]: true;
};
#end

private def twoProcs : Core.Program := translate twoProcsText

-- Through the default pipeline, every check gets its result.
/-- info: results: [a1, b1] -/
#guard_msgs in
#eval runWith twoProcs Core.VerifyOptions.quiet

/-- A back end that reports `a1` passing and gives `b1` no result. -/
private def onlyA1 : Core.CoreSMTSolver := fun _ _ =>
  pure (#[pass ((Core.reportedCheckIds twoProcs).getD 0 ⟨"", {}⟩)], {})

/-- Each reported line as `label: outcome`. -/
private def lines (rs : Core.VCResults) : String :=
  ", ".intercalate (rs.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}")

private def withOnlyA1 (pipeline : Option (Core.ValidatedPipeline Core.ProgramFactSet.empty)) :
    IO Unit :=
  runShow twoProcs { Core.VerifyOptions.quiet with proceduresToVerify := some ["P"] } lines
    (pipeline := pipeline) (solver := some onlyA1)

-- `proceduresToVerify` set and a given pipeline with no `filterProcedures` phase: `b1` got no
-- result, so it is reported not checked, and `a1`'s result stands.
/-- info: a1: ✅ pass, b1: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval withOnlyA1 (corePipeline .quiet)

-- `Core.verify`'s own pipeline, which filters to `P`: only `P`'s checks are expected.
/-- info: a1: ✅ pass -/
#guard_msgs in
#eval withOnlyA1 none

/-- `twoProcs` through the default pipeline, verifying both procedures, under `options`, with a
    back end that gives `b1` no result. -/
private def bothWithOnlyA1 (options : Core.VerifyOptions) : IO Unit :=
  runShow twoProcs options lines (pipeline := corePipeline options) (solver := some onlyA1)

-- Every vcgen mode reports a check with no result as not checked.
/-- info: a1: ✅ pass, b1: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval bothWithOnlyA1 { Core.VerifyOptions.quiet with vcgen := .symbolic }
/-- info: a1: ✅ pass, b1: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval bothWithOnlyA1 { Core.VerifyOptions.quiet with vcgen := .symexec default }
/-- info: a1: ✅ pass, b1: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval bothWithOnlyA1 { Core.VerifyOptions.quiet with vcgen := .wp }

private def afterExitText :=
#strata
program Core;
procedure E() {
  L: {
    exit L;
    check [dead]: false;
  }
  check [live]: true;
};
#end

private def afterExit : Core.Program := translate afterExitText

/-- A back end that gives no result at all. -/
private def noResults : Core.CoreSMTSolver := fun _ _ => pure (#[], {})

private def afterExitWith (options : Core.VerifyOptions) : IO Unit :=
  runShow afterExit options (fun rs => lines (rs.filter (·.obligation.label ∈ ["dead", "live"])))
    (pipeline := corePipeline options) (solver := some noResults)

-- An assertion after an `exit` in the same list is reached by no execution: with no result from
-- the back end, it is reported as symbolic evaluation reports a dead branch, passing, and
-- unreachable when the run also checks satisfiability (`checkLevel := .full`); any other check
-- with no result is reported as not checked.
/-- info: dead: ✅ pass, live: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval afterExitWith { Core.VerifyOptions.quiet with vcgen := .wp }
/-- info: dead: ✅ pass (❗unreachable in this context), live: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval afterExitWith { Core.VerifyOptions.quiet with vcgen := .wp, checkLevel := .full }

private def dupLabelText :=
#strata
program Core;
procedure G() {
  L: {
    exit L;
    check [dup]: false;
  }
  check [dup]: false;
};
#end

-- Two assertions share a label, one after an `exit` and one reachable, and the back end gives
-- neither a result. Only the copy after the exit is reached by no execution, so only it passes;
-- the reachable copy reads not checked, never a pass.
/-- info: dup: ✅ pass, dup: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval runShow (translate dupLabelText) { Core.VerifyOptions.quiet with vcgen := .wp }
  (fun rs => lines (rs.filter (·.obligation.label == "dup")))
  (pipeline := corePipeline { Core.VerifyOptions.quiet with vcgen := .wp })
  (solver := some noResults)

-- In bug-finding mode an assertion after an `exit` gets no line, under `--vcgen wp` and
-- symbolic evaluation alike, as no run reaches it; deductive mode reports it passing.
private def deadLines (options : Core.VerifyOptions) : IO Unit :=
  runShow afterExit options (fun rs => s!"[{lines (rs.filter (·.obligation.label == "dead"))}]")

/-- info: [] -/
#guard_msgs in
#eval deadLines { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding }
/-- info: [] -/
#guard_msgs in
#eval deadLines { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding }
/-- info: [dead: ✅ pass] -/
#guard_msgs in
#eval deadLines { Core.VerifyOptions.quiet with vcgen := .wp }
/-- info: [dead: ✅ pass] -/
#guard_msgs in
#eval deadLines { Core.VerifyOptions.quiet with vcgen := .symbolic }

/-- `p` with an entry naming a variable's model key added to the metadata of each check of its
    structured procedure bodies, inside top-level blocks too. Programs built through the API can
    write such an entry; parsed programs do not. -/
private def withVarAt (p : Core.Program) : Core.Program :=
  let varAt (md : Imperative.MetaData Core.Expression) :=
    md.pushElem (.label s!"{Imperative.PassiveVCGen.varAtPrefix}x") (.msg "x@1")
  let onCheck (s : Core.Statement) : Core.Statement := match s with
    | .cmd (.cmd (.event k l e md)) => .cmd (.cmd (.event k l e (varAt md)))
    | s => s
  let onStmt (s : Core.Statement) : Core.Statement := match s with
    | .block l ss md => .block l (ss.map onCheck) md
    | s => onCheck s
  let onBody (b : Core.Procedure.Body) : Core.Procedure.Body := match b with
    | .structured ss opq => .structured (ss.map onStmt) opq
    | b => b
  { p with decls := p.decls.map fun d => match d with
    | .proc q pmd => .proc { q with body := onBody q.body } pmd
    | d => d }

/-- The line of `dead` in bug-finding mode under `vcgen`, for `afterExit` with a model-key entry
    on each assertion, through the default pipeline. -/
private def varAtDeadLine (vcgen : Core.VCGenMode) : IO Unit :=
  let o := { Core.VerifyOptions.quiet with vcgen, checkMode := .bugFinding }
  runShow (withVarAt afterExit) o
    (fun rs => s!"[{lines (rs.filter (·.obligation.label == "dead"))}]")
    (pipeline := corePipeline o)

-- A check no execution reaches gets no line in bug-finding mode also when its metadata names a
-- model key: it is found dead by the key its results are traced with (`symExecCheckKey`).
/-- info: [] -/
#guard_msgs in
#eval varAtDeadLine .wp
/-- info: [] -/
#guard_msgs in
#eval varAtDeadLine .symbolic
/-- info: [] -/
#guard_msgs in
#eval varAtDeadLine (.symexec default)
/-- info: [] -/
#guard_msgs in
#eval varAtDeadLine .uwp
/-- info: [] -/
#guard_msgs in
#eval varAtDeadLine .usp

/-! ### A check written twice exactly, one copy reached

A program built through the API can write a check twice with the same label and metadata. Such
an id gets one line. When no result covers it, it reads not checked, and is a gap under
`strictCoverage`, unless every copy of it is after an `exit`: a copy that some execution reaches
keeps it a check the back end gave no result. -/

private def reachedTwiceText :=
#strata
program Core;
procedure P() {
  b: {
    assert [live]: true;
    assert [dead]: true;
    exit b;
  }
};
#end

/-- `p` with each `exit` of a top-level block followed by `extra` applied to the block's last
    check before it. -/
private def afterExitCopies (extra : Core.Statement → List Core.Statement) (p : Core.Program) :
    Core.Program :=
  let onBlock (ss : List Core.Statement) : List Core.Statement :=
    let last := ss.foldl (init := none) fun c s => match s with
      | .cmd (.cmd (.event ..)) => some s
      | _ => c
    ss.flatMap fun s => match s, last with
      | .exit .., some c => s :: extra c
      | s, _ => [s]
  let onStmt (s : Core.Statement) : Core.Statement := match s with
    | .block l ss md => .block l (onBlock ss) md
    | s => s
  let onBody (b : Core.Procedure.Body) : Core.Procedure.Body := match b with
    | .structured ss opq => .structured (ss.map onStmt) opq
    | b => b
  { p with decls := p.decls.map fun d => match d with
    | .proc q pmd => .proc { q with body := onBody q.body } pmd
    | d => d }

/-- `reachedTwiceText` with an exact copy of `dead` after the `exit`. -/
private def reachedTwice : Core.Program :=
  afterExitCopies (fun c => [c]) (translate reachedTwiceText)

/-- `reachedTwice` with also a copy of `dead` after the `exit` whose metadata names a model key. -/
private def reachedTwiceWithTwin : Core.Program :=
  afterExitCopies (fun c => match c with
      | .cmd (.cmd (.event k l e md)) =>
        [c, .cmd (.cmd (.event k l e
          (md.pushElem (.label s!"{Imperative.PassiveVCGen.varAtPrefix}x") (.msg "x@1"))))]
      | c => [c])
    (translate reachedTwiceText)

/-- `reachedTwiceText` with only a copy of `dead` after the `exit` whose metadata names a model
    key: the two copies differ only in that entry. -/
private def reachedWithTwin : Core.Program :=
  afterExitCopies (fun c => match c with
      | .cmd (.cmd (.event k l e md)) =>
        [.cmd (.cmd (.event k l e
          (md.pushElem (.label s!"{Imperative.PassiveVCGen.varAtPrefix}x") (.msg "x@1"))))]
      | c => [c])
    (translate reachedTwiceText)

/-- A back end that passes every assertion it is given except `dead` and its copies. -/
private def allButDead : Core.CoreSMTSolver := fun _ q =>
  pure (((Core.reportedCheckIds q).filter (·.label != "dead")).toArray.map pass, {})

private def withoutDead (p : Core.Program) (strict : Bool) : IO Unit :=
  let o := { Core.VerifyOptions.quiet with strictCoverage := strict }
  runShow p o lines (pipeline := corePipeline o) (solver := some allButDead)

/-- info: live: ✅ pass, dead: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval withoutDead reachedTwice false
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for dead -/
#guard_msgs in
#eval withoutDead reachedTwice true
-- The same with a copy after the `exit` whose metadata names a model key: its result's id leaves
-- that entry out, so it is reported on the line of the reached copy, which reads not checked.
/-- info: live: ✅ pass, dead: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval withoutDead reachedTwiceWithTwin false
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for dead -/
#guard_msgs in
#eval withoutDead reachedTwiceWithTwin true

-- A line that merges a passing result with one for a check the back end gave no result reads
-- not checked, in either order: no pass stands for the check that has no result.
private def noResultFor (a : Imperative.AssertId Core.Expression) : Core.VCResult :=
  Core.VCResult.ofNoResult a .assert .quiet none
#guard ((pass ⟨"dead", {}⟩).merge (noResultFor ⟨"dead", {}⟩)).formatOutcome ==
  "❓ not checked: the verification back end returned no result"
#guard ((noResultFor ⟨"dead", {}⟩).merge (pass ⟨"dead", {}⟩)).formatOutcome ==
  "❓ not checked: the verification back end returned no result"

-- Two copies that differ only in an entry naming a model key are one check by the key results are
-- matched by, so the copy after the `exit` does not make it unreachable: the reached copy, with no
-- result, reads not checked.
/-- info: live: ✅ pass, dead: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval withoutDead reachedWithTwin false
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for dead -/
#guard_msgs in
#eval withoutDead reachedWithTwin true

/-! A front end's copy of a check (an inlined call's assertion) is reported on the line of the
check it comes from. A copy some execution reaches and the back end gave no result makes that line
read not checked, also when another copy of the same check has a result. -/

private def copiesText :=
#strata
program Core;
procedure P() {
  assert [live]: true;
  assert [d1]: true;
  assert [d2]: true;
};
#end

/-- A front end's phase that calls the checks labeled in `copies` copies of `live`. -/
private def copying (p : Core.Program) (copies : List String) : Core.AbstractedPhase :=
  let liveId := (Core.reportedCheckIds p).find? (·.label == "live") |>.getD ⟨"live", {}⟩
  { name := "copying", origin := some fun b =>
      if copies.contains b.label then .of liveId else .same }

/-- A back end that passes every assertion it is given except those labeled in `skip`. -/
private def allBut (skip : List String) : Core.CoreSMTSolver := fun _ q =>
  pure (((Core.reportedCheckIds q).filter (!skip.contains ·.label)).toArray.map pass, {})

private def copiesRun (copies skip : List String) (strict : Bool)
    (vcgen : Core.VCGenMode := .wp) : IO Unit :=
  let p := translate copiesText
  let o := { Core.VerifyOptions.quiet with strictCoverage := strict, vcgen }
  runShow p o lines (pipeline := corePipeline o) (solver := some (allBut skip))
    (externalPhases := [copying p copies])

-- `d1` is a copy of `live` with no result: `live`'s line reads not checked.
/-- info: live: ❓ not checked: the verification back end returned no result, d2: ✅ pass -/
#guard_msgs in
#eval copiesRun ["d1"] ["d1"] false
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for d1 (a copy of live) -/
#guard_msgs in
#eval copiesRun ["d1"] ["d1"] true
-- Two copies of `live`, one with a result and one without: the line still reads not checked.
/-- info: live: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval copiesRun ["d1", "d2"] ["d2"] false
-- The checked copies answered, but `live`'s own obligation has none: the line reads not checked.
/-- info: live: ❓ not checked: the verification back end returned no result, d2: ✅ pass -/
#guard_msgs in
#eval copiesRun ["d1"] ["live"] false
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for live -/
#guard_msgs in
#eval copiesRun ["d1"] ["live"] true
-- Every copy with a result: the line passes.
/-- info: live: ✅ pass -/
#guard_msgs in
#eval copiesRun ["d1", "d2"] [] false

-- Every copy answered, under symbolic execution too, whose results carry a message-only mark the
-- written copies do not (`MetaData.onlyCheck`): the line passes.
/-- info: live: ✅ pass -/
#guard_msgs in
#eval copiesRun ["d1", "d2"] [] false (.symexec default)

-- With the real back end, a reached check whose copy after the `exit` names a model key keeps its
-- pass: the unreachable copy's result joins the reached one's line.
/-- info: live: ✅ pass, dead: ✅ pass -/
#guard_msgs in
#eval runShow reachedWithTwin .quiet lines (pipeline := corePipeline .quiet)
/-- info: live: ✅ pass, dead: ✅ pass -/
#guard_msgs in
#eval runShow reachedTwiceWithTwin .quiet lines (pipeline := corePipeline .quiet)

/-! In deductive mode a check no execution reaches reads as passing. A check written more than
once, every copy after an `exit`, keeps that line too. -/

private def deadTwiceText :=
#strata
program Core;
procedure P() {
  b: {
    assert [live]: true;
    exit b;
    assert [dead]: true;
  }
};
#end

/-- `p` with each check labeled `dead` inside a top-level block followed by the copies `extra`
    makes of it. -/
private def deadCopies (extra : Imperative.MetaData Core.Expression →
    List (Imperative.MetaData Core.Expression)) (p : Core.Program) : Core.Program :=
  let onCheck (s : Core.Statement) : List Core.Statement := match s with
    | .cmd (.cmd (.event k l e md)) =>
      if l == "dead" then s :: (extra md).map fun m => .cmd (.cmd (.event k l e m)) else [s]
    | s => [s]
  let onStmt (s : Core.Statement) : Core.Statement := match s with
    | .block l ss md => .block l (ss.flatMap onCheck) md
    | s => s
  let onBody (b : Core.Procedure.Body) : Core.Procedure.Body := match b with
    | .structured ss opq => .structured (ss.map onStmt) opq
    | b => b
  { p with decls := p.decls.map fun d => match d with
    | .proc q pmd => .proc { q with body := onBody q.body } pmd
    | d => d }

private def withKey (md : Imperative.MetaData Core.Expression) :=
  md.pushElem (.label s!"{Imperative.PassiveVCGen.varAtPrefix}x") (.msg "x@1")

/-- info: live: ✅ pass, dead: ✅ pass -/
#guard_msgs in
#eval runShow (translate deadTwiceText) .quiet lines (pipeline := corePipeline .quiet)
/-- info: live: ✅ pass, dead: ✅ pass -/
#guard_msgs in
#eval runShow (deadCopies (fun md => [md]) (translate deadTwiceText)) .quiet lines
  (pipeline := corePipeline .quiet)
/-- info: live: ✅ pass, dead: ✅ pass -/
#guard_msgs in
#eval runShow (deadCopies (fun md => [md, withKey md]) (translate deadTwiceText)) .quiet lines
  (pipeline := corePipeline .quiet)
/-- info: live: ✅ pass, dead: ✅ pass -/
#guard_msgs in
#eval runShow (deadCopies (fun md => [md]) (translate deadTwiceText))
  { Core.VerifyOptions.quiet with strictCoverage := true } lines
  (pipeline := corePipeline { Core.VerifyOptions.quiet with strictCoverage := true })

-- With a result, the id written twice gets one line, which passes.
/-- info: live: ✅ pass, dead: ✅ pass -/
#guard_msgs in
#eval runShow reachedTwice .quiet lines (pipeline := corePipeline .quiet)

/-! ### Bug-finding mode drops no reachable check

Programs built through the API can write two checks that differ only by a message-only field
(`MetaData.onlyCheck`), and any program can write an assumption labeled like the marker of a path
after an `exit` (`Statement.deadAfterExitLabel`). Neither hides a reachable failure: the marker is
recognized by its mark (`Statement.deadAfterExitMark`), which no program text writes. -/

/-- A procedure `P` with body `ss`. -/
private def procOf (ss : List Core.Statement) : Core.Program :=
  { decls := [.proc {
      header := { name := ⟨"P", ()⟩, typeArgs := [], inputs := [], outputs := [] },
      spec := { preconditions := [], postconditions := [] },
      body := .structured ss false } .empty] }

private def assertFalse (label : String) (md : Imperative.MetaData Core.Expression) :
    Core.Statement :=
  .cmd (.cmd (.check label (.boolConst Core.valueLoc false) md))

/-- `twin` after an `exit`, and a reachable failing `twin` that differs from it only by
    `MetaData.onlyCheck`. -/
private def twinProgram : Core.Program :=
  let md : Imperative.MetaData Core.Expression := #[]
  procOf [.block "L" [.exit "L" md,
      assertFalse "twin" (md.pushElem Imperative.MetaData.onlyCheck (.switch true))] md,
    assertFalse "twin" md]

/-- Two copies of `d` after an `exit`, differing only by `MetaData.onlyCheck`, and a reachable
    failing `live`. -/
private def deadTwinsProgram : Core.Program :=
  let md : Imperative.MetaData Core.Expression := #[]
  procOf [.block "L" [.exit "L" md, assertFalse "d" md] md,
    .block "M" [.exit "M" md,
      assertFalse "d" (md.pushElem Imperative.MetaData.onlyCheck (.switch true))] md,
    assertFalse "live" md]

-- Every copy of `d` is reached by no execution, so neither gets a line, in every VC generator;
-- `live` fails.
/-- info: live: ❌ fail -/
#guard_msgs in
#eval runShow deadTwinsProgram
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding } lines
/-- info: live: ❌ fail -/
#guard_msgs in
#eval runShow deadTwinsProgram
  { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding } lines
/-- info: live: ❌ fail -/
#guard_msgs in
#eval runShow deadTwinsProgram
  { Core.VerifyOptions.quiet with vcgen := .symexec .never, checkMode := .bugFinding } lines

/-- `d` after an `exit`, and a copy of `d` with the same id after an `assume false` the program
    writes. -/
private def assumeFalseTwinProgram : Core.Program :=
  let md : Imperative.MetaData Core.Expression := #[]
  procOf [.block "L" [.exit "L" md, assertFalse "d" md] md,
    .cmd (.cmd (.assume "a" (.boolConst Core.valueLoc false) md)), assertFalse "d" md]

-- The copy after the written `assume false` gets the line it gets without the dead copy, in every
-- VC generator: only the assumption symbolic execution marks as unreached drops a result.
/-- info: d: ❌ fail -/
#guard_msgs in
#eval runShow assumeFalseTwinProgram
  { Core.VerifyOptions.quiet with vcgen := .symexec .never, checkMode := .bugFinding } lines
/-- info: d: ❌ fail -/
#guard_msgs in
#eval runShow assumeFalseTwinProgram
  { Core.VerifyOptions.quiet with vcgen := .symexec .always, checkMode := .bugFinding } lines
/-- info: d: ❌ fail -/
#guard_msgs in
#eval runShow assumeFalseTwinProgram
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding } lines
/-- info: d: ❌ fail -/
#guard_msgs in
#eval runShow assumeFalseTwinProgram
  { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding } lines
/-- info: d: ❌ fail -/
#guard_msgs in
#eval runShow (procOf [.cmd (.cmd (.assume "a" (.boolConst Core.valueLoc false) #[])),
    assertFalse "d" #[]])
  { Core.VerifyOptions.quiet with vcgen := .symexec .never, checkMode := .bugFinding } lines

-- Under `--vcgen symexec` the reachable `twin` fails too.
/-- info: twin: ❌ fail -/
#guard_msgs in
#eval runShow twinProgram
  { Core.VerifyOptions.quiet with vcgen := .symexec .never, checkMode := .bugFinding } lines

-- The same with an entry naming a model key on every check. A result's id leaves that entry out,
-- so the dead `twin` is found dead by its id as a result's id has it (`idWithoutVarsAt`), and its
-- result gets no line under `--vcgen symexec` either: only the reachable `twin` fails.
private def failLines (rs : Core.VCResults) : String :=
  lines (rs.filter fun r => r.formatOutcome.startsWith "❌")

/-- info: twin: ❌ fail -/
#guard_msgs in
#eval runShow (withVarAt twinProgram)
  { Core.VerifyOptions.quiet with vcgen := .symexec .never, checkMode := .bugFinding } failLines
/-- info: twin: ❌ fail -/
#guard_msgs in
#eval runShow (withVarAt twinProgram)
  { Core.VerifyOptions.quiet with vcgen := .symexec .always, checkMode := .bugFinding } failLines
/-- info: twin: ❌ fail -/
#guard_msgs in
#eval runShow (withVarAt twinProgram)
  { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding } failLines

/-- `d` after an `exit` with no model-key entry, and a copy of `d` with one after an
    `assume false` the program writes. -/
private def assumeFalseMarkedTwin : Core.Program :=
  let md : Imperative.MetaData Core.Expression := #[]
  let marked := md.pushElem (.label s!"{Imperative.PassiveVCGen.varAtPrefix}x") (.msg "x@1")
  procOf [.block "L" [.exit "L" md, assertFalse "d" md] md,
    .cmd (.cmd (.assume "a" (.boolConst Core.valueLoc false) md)), assertFalse "d" marked]

-- The copy after the written `assume false` keeps its failure.
/-- info: d: ❌ fail -/
#guard_msgs in
#eval runShow assumeFalseMarkedTwin
  { Core.VerifyOptions.quiet with vcgen := .symexec .never, checkMode := .bugFinding } lines

/-- An assumption labeled like the dead-after-exit marker, on a variable, before a failing
    assertion that every execution reaches. -/
private def markerLabelProgram : Core.Program :=
  let md : Imperative.MetaData Core.Expression := #[]
  let b : Core.CoreIdent := ⟨"b", ()⟩
  procOf [.cmd (.cmd (.init b (.forAll [] .bool) .nondet md)),
    .cmd (.cmd (.assume Core.Statement.deadAfterExitLabel (.read Core.valueLoc b (some .bool)) md)),
    assertFalse "a" md]

-- The reachable `twin` fails, in either VC generator; its twin after the `exit` gets no line.
/-- info: twin: ❌ fail -/
#guard_msgs in
#eval runShow twinProgram
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding } lines
/-- info: twin: ❌ fail -/
#guard_msgs in
#eval runShow twinProgram
  { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding } lines

-- An assumption without the marker's mark is not the marker, whatever its label: `a` fails.
/-- info: a: ❌ fail -/
#guard_msgs in
#eval runShow markerLabelProgram
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding } lines
/-- info: a: ❌ fail -/
#guard_msgs in
#eval runShow markerLabelProgram
  { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding } lines

/-- Program text can write the marker's label too, as an escaped identifier. -/
private def markerLabelText :=
#strata
program Core;
procedure P(b : bool) {
  assume [«<dead_after_exit>»]: b;
  check [a]: false;
};
#end

/-- info: a: ❌ fail -/
#guard_msgs in
#eval runShow (translate markerLabelText)
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding } lines

/-- The marker's label on an assumption of `false`, written in program text. -/
private def markerFalseText :=
#strata
program Core;
procedure P() {
  assume [«<dead_after_exit>»]: false;
  check [a]: false;
};
#end

/-- The same procedure with an unlabeled `assume false`. -/
private def plainFalseText :=
#strata
program Core;
procedure P() {
  assume false;
  check [a]: false;
};
#end

-- It is an ordinary `assume false`: `a` gets the line it gets after an unlabeled one, and is not
-- dropped as a check after an `exit`.
/-- info: a: ❌ fail -/
#guard_msgs in
#eval runShow (translate markerFalseText)
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding } lines
/-- info: a: ❌ fail -/
#guard_msgs in
#eval runShow (translate plainFalseText)
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding } lines

-- The assumption symbolic evaluation adds after an `exit` carries the mark: its checks are
-- dropped in bug-finding mode (`deadLines`, above).
#guard Core.Statement.isDeadAfterExitAssumption
  (.assumption Core.Statement.deadAfterExitLabel (.boolConst Core.valueLoc false)
    Core.Statement.deadAfterExitMark)
#guard !Core.Statement.isDeadAfterExitAssumption
  (.assumption Core.Statement.deadAfterExitLabel (.boolConst Core.valueLoc false) #[])
-- The assumption symbolic execution states an unreached check under is recognized by its own mark
-- only.
#guard Core.SymExec.isUnreachedAssumption
  (.assumption "<unreachable_check: a>" (.boolConst Core.valueLoc false) Core.SymExec.unreachedMark)
#guard !Core.SymExec.isUnreachedAssumption
  (.assumption "<unreachable_check: a>" (.boolConst Core.valueLoc false) #[])
#guard !Core.SymExec.isUnreachedAssumption
  (.assumption "a" (.boolConst Core.valueLoc false) Core.Statement.deadAfterExitMark)

/-- A loop whose body always exits: its invariant's maintenance check and its measure's
    decrease check, at the end of the body, are reached by no execution, nor is `dead2`. -/
private def loopDeadText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      decreases int.sub(n, i)
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      if (int.gt(i, 5)) { exit l; } else { exit l; }
      check [dead2]: false;
    }
  }
};
#end

/-- A `while (true)` loop that always exits: `afterLoop` follows a statement that never ends
    normally. -/
private def loopAlwaysExitsText :=
#strata
program Core;
procedure P(x : int) {
  l: {
    while (true) { exit l; }
    check [afterLoop]: false;
  }
  check [live2]: int.gt(x, 0);
};
#end

private def allLines (p : Core.Program) (options : Core.VerifyOptions) : IO Unit :=
  runShow p options lines

-- In bug-finding mode no line is printed for a check no execution reaches, generated loop checks
-- included, in either VC generator.
/-- info: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound -/
#guard_msgs in
#eval allLines (translate loopDeadText)
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding }
-- Symbolic execution, merging paths or not, reports no line for the unreached maintenance and
-- decrease checks either.
/-- info: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound -/
#guard_msgs in
#eval allLines (translate loopDeadText)
  { Core.VerifyOptions.quiet with vcgen := .symexec .always, checkMode := .bugFinding }
/-- info: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound -/
#guard_msgs in
#eval allLines (translate loopDeadText)
  { Core.VerifyOptions.quiet with vcgen := .symexec .never, checkMode := .bugFinding }
/-- info: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound -/
#guard_msgs in
#eval allLines (translate loopDeadText)
  { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding }
/-- info: live2: ❓ unknown -/
#guard_msgs in
#eval allLines (translate loopAlwaysExitsText)
  { Core.VerifyOptions.quiet with vcgen := .symbolic, checkMode := .bugFinding }
/-- info: live2: ❓ unknown -/
#guard_msgs in
#eval allLines (translate loopAlwaysExitsText)
  { Core.VerifyOptions.quiet with vcgen := .wp, checkMode := .bugFinding }
#guard (Core.afterExitCheckIds (translate loopAlwaysExitsText)).map (·.1.label) == ["afterLoop"]

/-- `p`'s lines in bug-finding mode under each VC generator, with `strictCoverage` when
    `strict`. -/
private def bugFindingLines (p : Core.Program) (strict : Bool := false) : IO Unit := do
  for (name, vcgen) in [("symbolic", Core.VCGenMode.symbolic), ("wp", .wp),
      ("symexec", .symexec .always), ("symexec:per-path", .symexec .never), ("uwp", .uwp),
      ("usp", .usp)] do
    runShow p { Core.VerifyOptions.quiet with
        vcgen, checkMode := .bugFinding, strictCoverage := strict } fun rs =>
      s!"{name}: {if rs.isEmpty then "no lines" else lines rs}"

/-- `t` false after an `exit`, and a reachable `t` true whose metadata names a model key: the two
    differ only by that entry, which a result's id leaves out. -/
private def deadPlainLiveKeyed : Core.Program :=
  let md : Imperative.MetaData Core.Expression := #[]
  let marked := md.pushElem (.label s!"{Imperative.PassiveVCGen.varAtPrefix}x") (.msg "x@1")
  procOf [.block "L" [.exit "L" md, assertFalse "t" md] md,
    .cmd (.cmd (.assert "t" (.boolConst Core.valueLoc true) marked))]

-- The dead `t`'s failure is not reported on the reachable `t`'s line, in any VC generator. The
-- unknown path is the reachable `t`'s own result, which the written-check matching does not tie to
-- it while its written id keeps the model-key entry.
/--
info: symbolic: t: ❓ satisfiable (satisfiable on 1 path, unknown on 1 path)
wp: t: ❓ satisfiable (satisfiable on 1 path, unknown on 1 path)
symexec: t: ❓ satisfiable (satisfiable on 1 path, unknown on 1 path)
symexec:per-path: t: ❓ satisfiable (satisfiable on 1 path, unknown on 1 path)
uwp: t: ❓ satisfiable (satisfiable on 1 path, unknown on 1 path)
usp: t: ❓ satisfiable (satisfiable on 1 path, unknown on 1 path)
-/
#guard_msgs in
#eval bugFindingLines deadPlainLiveKeyed

/-- A loop that exits early only on some iterations: its maintenance check is reached, and can
    fail (`i` grows past 3). -/
private def loopSometimesExitsText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      decreases int.sub(n, i)
      invariant int.le(i, 3)
    {
      i := int.add(i, 1);
      if (int.gt(i, 5)) { exit l; }
    }
  }
};
#end

-- A generated check some execution reaches keeps its line in every VC generator.
/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound, decreases
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound, decreases
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound, decreases
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound, decreases
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound, decreases
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance, insertLoopInvAssert_measure_loop_0: ❓ unknown: lower bound, decreases
-/
#guard_msgs in
#eval bugFindingLines (translate loopSometimesExitsText)

/-- A loop body whose only exit is under the literal guard `false`: its maintenance check is
    reached, so every VC generator keeps its line. -/
private def loopFalseGuardExitText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      if (false) { exit l; }
    }
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
-/
#guard_msgs in
#eval bugFindingLines (translate loopFalseGuardExitText)

/-- A loop body whose only exit is in the else branch of an `if (true)`: its maintenance check is
    reached. -/
private def loopElseExitText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      if (true) { } else { exit l; }
    }
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
-/
#guard_msgs in
#eval bugFindingLines (translate loopElseExitText)

/-- A loop body whose only exit is under `2 < 1`, which `simplify` folds to `false`: its
    maintenance check is reached. -/
private def loopFalseFoldedExitText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      if (int.lt(2, 1)) { exit l; }
    }
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ unknown: entry, maintenance
-/
#guard_msgs in
#eval bugFindingLines (translate loopFalseFoldedExitText)

/-- Two procedures with the same loop, one whose body always exits and one whose body does not:
    only the first loop's maintenance check is dead code. -/
private def twoLoopsText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      exit l;
    }
  }
};
procedure Q(n : int, out i : int) {
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, 3)
  {
    i := int.add(i, 1);
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_invariant_loop_1_0: ❓ unknown: entry, maintenance
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_invariant_loop_1_0: ❓ unknown: entry, maintenance
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_invariant_loop_1_0: ❓ unknown: entry, maintenance
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_invariant_loop_1_0: ❓ unknown: entry, maintenance
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_invariant_loop_1_0: ❓ unknown: entry, maintenance
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, insertLoopInvAssert_invariant_loop_1_0: ❓ unknown: entry, maintenance
-/
#guard_msgs in
#eval bugFindingLines (translate twoLoopsText)

-- Under `stopOnFirstError`, the run stops at the first result that does not pass, in the order
-- the back end asks them, before bug-finding mode drops the results of checks no execution
-- reaches. Here that is the loop's reachable entry check, so `bad` is not checked; a dead check
-- asked first would stop the run in the same way, and its result is then dropped.
/--
info: wp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, bad: ❓ not checked: the run stopped after insertLoopInvAssert_entry_invariant_loop_0_0
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry, bad: ❓ not checked: the run stopped after insertLoopInvAssert_entry_invariant_loop_0_0
-/
#guard_msgs in
#eval show IO Unit from do
  let p := translate (#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      if (int.gt(i, 5)) { exit l; } else { exit l; }
    }
  }
  check [bad]: int.lt(i, 0);
};
#end)
  for (name, vcgen) in [("wp", Core.VCGenMode.wp), ("symexec", .symexec .always)] do
    IO.print s!"{name}: "
    runShow p { Core.VerifyOptions.quiet with
      vcgen, checkMode := .bugFinding, stopOnFirstError := true } lines

/-- A whole loop after an `exit`: none of its generated checks is reached. -/
private def loopAfterExitText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    exit l;
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
    }
  }
};
#end

/--
info: symbolic: no lines
wp: no lines
symexec: no lines
symexec:per-path: no lines
uwp: no lines
usp: no lines
-/
#guard_msgs in
#eval bugFindingLines (translate loopAfterExitText)

/-- A loop after an `assume false` the program writes: no path reaches its generated checks, but
    they are not dead code, so they keep their lines, as a check after a written `assume false`
    does. -/
private def loopAfterAssumeFalseText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  assume false;
  while (int.lt(i, n))
    invariant int.le(0, i)
  {
    i := int.add(i, 1);
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❌ fail: entry, maintenance
wp: insertLoopInvAssert_invariant_loop_0_0: ❌ fail: entry, maintenance
symexec: insertLoopInvAssert_invariant_loop_0_0: ❌ fail: entry, maintenance
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❌ fail: entry, maintenance
uwp: insertLoopInvAssert_invariant_loop_0_0: ❌ fail: entry, maintenance
usp: insertLoopInvAssert_invariant_loop_0_0: ❌ fail: entry, maintenance
-/
#guard_msgs in
#eval bugFindingLines (translate loopAfterAssumeFalseText)

/-- A call after an `exit`: call elimination's check of the callee's precondition is reached by
    no execution. -/
private def callAfterExitText :=
#strata
program Core;
procedure Q(x : int)
spec { requires [qpre]: int.gt(x, 0); }
{
};
procedure P() {
  l: {
    exit l;
    call Q(0);
  }
};
#end

/--
info: symbolic: no lines
wp: no lines
symexec: no lines
symexec:per-path: no lines
uwp: no lines
usp: no lines
-/
#guard_msgs in
#eval bugFindingLines (translate callAfterExitText)

-- Deductive mode passes the unreached maintenance and decrease checks under symbolic execution,
-- merged or not.
/--
info: insertLoopInvAssert_invariant_loop_0_0: ✅ pass, insertLoopInvAssert_measure_loop_0: ✅ pass, dead2: ✅ pass
-/
#guard_msgs in
#eval allLines (translate loopDeadText) { Core.VerifyOptions.quiet with vcgen := .symexec .always }
/--
info: insertLoopInvAssert_invariant_loop_0_0: ✅ pass, insertLoopInvAssert_measure_loop_0: ✅ pass, dead2: ✅ pass
-/
#guard_msgs in
#eval allLines (translate loopDeadText) { Core.VerifyOptions.quiet with vcgen := .symexec .never }

/-- A cover after an `exit`. -/
private def coverAfterExitText :=
#strata
program Core;
procedure P(x : int) {
  l: {
    exit l;
    cover [c]: int.gt(x, 0);
  }
};
#end

/--
info: symbolic: no lines
wp: no lines
symexec: no lines
symexec:per-path: no lines
uwp: no lines
usp: no lines
-/
#guard_msgs in
#eval bugFindingLines (translate coverAfterExitText)

/-- A loop body that exits through an inner block that does not catch the `exit`: the body never
    ends normally, so its maintenance check is dead code. -/
private def loopNestedExitText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      b: { exit l; }
    }
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
-/
#guard_msgs in
#eval bugFindingLines (translate loopNestedExitText)

/-- A loop body that exits at an `if` whose guard is the literal `true`: in the input of the
    phase that states obligations, its maintenance check follows a statement that never ends
    normally, so no VC generator gives it a line. -/
private def loopDecidedExitText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      if (true) { exit l; }
    }
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
-/
#guard_msgs in
#eval bugFindingLines (translate loopDecidedExitText)

/-- The loop of `loopDecidedExitText` with the guard `1 < 2`, which the phases before VC
    generation fold to `true`. -/
private def loopGroundGuardExitText :=
#strata
program Core;
procedure P(n : int, out i : int) {
  i := 0;
  l: {
    while (int.lt(i, n))
      invariant int.le(0, i)
    {
      i := int.add(i, 1);
      if (int.lt(1, 2)) { exit l; }
    }
  }
};
#end

/--
info: symbolic: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
wp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
symexec: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
symexec:per-path: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
uwp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
usp: insertLoopInvAssert_invariant_loop_0_0: ❓ satisfiable: entry
-/
#guard_msgs in
#eval bugFindingLines (translate loopGroundGuardExitText)

/-- A written check after an `if` whose guard is the literal `true` and whose then branch exits:
    no execution reaches it. -/
private def checkAfterDecidedExitText :=
#strata
program Core;
procedure P(x : int) {
  l: {
    if (true) { exit l; }
    check [a]: int.gt(x, 0);
  }
};
#end

/--
info: symbolic: no lines
wp: no lines
symexec: no lines
symexec:per-path: no lines
uwp: no lines
usp: no lines
-/
#guard_msgs in
#eval bugFindingLines (translate checkAfterDecidedExitText)

/-- A written check after an `if` whose guard `1 < 2` the phases before VC generation fold to
    `true`: dead code in the input of the phase that states obligations, though not in the
    program as written, so it gets no line and is not a gap of the back end, even under
    `strictCoverage`. -/
private def checkAfterFoldedExitText :=
#strata
program Core;
procedure P(x : int) {
  l: {
    if (int.lt(1, 2)) { exit l; }
    check [a]: false;
  }
};
#end

/--
info: symbolic: no lines
wp: no lines
symexec: no lines
symexec:per-path: no lines
uwp: no lines
usp: no lines
-/
#guard_msgs in
#eval bugFindingLines (translate checkAfterFoldedExitText)
/--
info: symbolic: no lines
wp: no lines
symexec: no lines
symexec:per-path: no lines
uwp: no lines
usp: no lines
-/
#guard_msgs in
#eval bugFindingLines (translate checkAfterFoldedExitText) (strict := true)

-- The same check with an entry naming a variable's model key in its metadata is found dead by
-- the key its results are traced with (`symExecCheckKey`), so it gets no line either.
/--
info: symbolic: no lines
wp: no lines
symexec: no lines
symexec:per-path: no lines
uwp: no lines
usp: no lines
-/
#guard_msgs in
#eval bugFindingLines (withVarAt (translate checkAfterFoldedExitText))

/-- A callee's assertion inlined at two calls, the second after an `if` whose guard `1 < 2` the
    phases fold to `true`: the second copy is dead code in the input of the phase that states
    obligations, the first is not. -/
private def inlinedAfterFoldedExitText :=
#strata
program Core;
procedure Q(x : int) {
  check [qa]: int.gt(x, 0);
};
procedure P() {
  call Q(1);
  l: {
    if (int.lt(1, 2)) { exit l; }
    call Q(0);
  }
};
#end

/-- A back end that passes every obligation except those labelled in `drop`, which get no
    result. -/
private def dropping (drop : List String) : Core.CoreSMTSolver := fun factory oblProgram =>
  match Core.obligationsOf oblProgram factory with
  | .ok obs =>
    let kept := obs.toList.filter fun o => !drop.contains o.label
    pure ((kept.map fun o => pass ⟨o.label, o.metadata⟩).toArray, {})
  | .error e => throw e

/-- `inlinedAfterFoldedExitText`'s lines in bug-finding mode under each VC generator, through
    the default pipeline with every call inlined before the loops of CFG bodies are cut and
    calls are eliminated, with a back end that gives the checks labelled in `drop` no result,
    and `strictCoverage` when `strict`. -/
private def inlinedLines (drop : List String) (strict : Bool := false) : IO Unit := do
  for (name, vcgen) in [("symbolic", Core.VCGenMode.symbolic), ("wp", .wp),
      ("symexec", .symexec .always), ("symexec:per-path", .symexec .never), ("uwp", .uwp),
      ("usp", .usp)] do
    let options := { Core.VerifyOptions.quiet with
      vcgen, checkMode := .bugFinding, strictCoverage := strict }
    let base := Core.corePipelinePhases options
    let first := [Core.cfgLoopElimPipelinePhase.phase.name, Core.callElimPipelinePhase.phase.name]
    let some i := base.findIdx? (first.contains ·.phase.name)
      | throw (IO.userError s!"{name}: no call elimination phase to inline before")
    let phases := base.take i ++ [Core.ProgramFact.assertPhase .noCFGBodies,
      Core.withDirectCexLink (Core.procedureInliningPipelinePhase {})] ++ base.drop i
    match Core.ValidatedPipeline.ofList phases with
    | .error e => IO.println s!"{name}: no pipeline: {e}"
    | .ok vp =>
      runShow (translate inlinedAfterFoldedExitText) options
        (fun rs => s!"{name}: {if rs.isEmpty then "no lines" else lines rs}")
        (pipeline := some vp) (solver := some (dropping drop))

-- The back end gives no result for `qa` in `Q` nor for its copy at the first call, which some
-- execution reaches: `qa` is a gap of the back end, though the dead copy's result is dropped.
/--
info: symbolic: qa: ❓ not checked: the verification back end returned no result
wp: qa: ❓ not checked: the verification back end returned no result
symexec: qa: ❓ not checked: the verification back end returned no result
symexec:per-path: qa: ❓ not checked: the verification back end returned no result
uwp: qa: ❓ not checked: the verification back end returned no result
usp: qa: ❓ not checked: the verification back end returned no result
-/
#guard_msgs in
#eval inlinedLines ["qa", "$__inline1_qa"]
/--
info: error: ❌ The verification back end did not return a result for each check of the program: no result for qa
error: ❌ The verification back end did not return a result for each check of the program: no result for qa
error: ❌ The verification back end did not return a result for each check of the program: no result for qa
error: ❌ The verification back end did not return a result for each check of the program: no result for qa
error: ❌ The verification back end did not return a result for each check of the program: no result for qa
error: ❌ The verification back end did not return a result for each check of the program: no result for qa
-/
#guard_msgs in
#eval inlinedLines ["qa", "$__inline1_qa"] (strict := true)
-- The back end gives no result for the dead copy only: `qa`'s line stands on the others.
/--
info: symbolic: qa: ✅ pass
wp: qa: ✅ pass
symexec: qa: ✅ pass
symexec:per-path: qa: ✅ pass
uwp: qa: ✅ pass
usp: qa: ✅ pass
-/
#guard_msgs in
#eval inlinedLines ["$__inline2_qa"]

/-- `p`'s lines in bug-finding mode under `vcgen`, through its default order without the
    `simplify` phase. -/
private def linesWithoutSimplify (p : Core.Program) (vcgen : Core.VCGenMode) : IO Unit := do
  let options := { Core.VerifyOptions.quiet with vcgen, checkMode := .bugFinding }
  let phases := (Core.corePipelinePhases options).filter (·.phase.name != "simplify")
  match Core.ValidatedPipeline.ofList phases with
  | .error e => IO.println s!"no pipeline: {e}"
  | .ok vp => runShow p options lines (pipeline := some vp)

-- Without `simplify`, nothing folds `1 < 2`: the check after it is not dead code in the input of
-- the phase that states obligations, so it keeps its line.
/--
info: a: ❌ fail
-/
#guard_msgs in
#eval linesWithoutSimplify (translate checkAfterFoldedExitText) .wp
/--
info: a: ❌ fail
-/
#guard_msgs in
#eval linesWithoutSimplify (translate checkAfterFoldedExitText) (.symexec .always)

/-- Checks on paths assuming `false`: no execution reaches them, but they do not follow an
    `exit`, so coverage asks each a result. -/
private def assumeFalseText :=
#strata
program Core;
procedure P(x : int) {
  assume false;
  check [a]: int.gt(x, 0);
};
procedure Q(x : int) {
  if (int.gt(x, 0)) { assume int.lt(x, 0); check [b]: false; }
};
#end

-- Every VC generator gives such a check a result of its own, so none reads not checked and the
-- run does not exit 3 for it.
#eval show IO Unit from do
  for vcgen in [Core.VCGenMode.symbolic, .wp, .symexec .never, .usp, .uwp] do
    let options := { Core.VerifyOptions.quiet with vcgen, strictCoverage := true }
    let rs ← EIO.toIO (fun e => IO.Error.userError e.message)
      (Core.verifyPipeline (translate assumeFalseText) "/tmp" options)
    unless rs.toList.map (·.obligation.label) == ["a", "b"] && rs.all (·.passes) do
      throw (IO.userError s!"{repr vcgen}: {rs.toList.map fun r => (r.obligation.label, r.formatOutcome)}")

/-- A check after an `if` whose branches both exit. -/
private def ifExitsText :=
#strata
program Core;
procedure P(x : int, out y : int) {
  check [ok]: x == x;
  l: { if (int.gt(x, 0)) { exit l; } else { exit l; } check [dead1]: false; }
};
#end

-- In bug-finding mode no VC generator prints a line for `dead1`: the passive generators' results
-- are traced back to it through their origin map, and symbolic execution's are matched up to
-- its message-only mark.
#eval show IO Unit from do
  for vcgen in [Core.VCGenMode.symbolic, .wp, .symexec .never, .usp, .uwp] do
    let options := { Core.VerifyOptions.quiet with vcgen, checkMode := .bugFinding }
    let rs ← EIO.toIO (fun e => IO.Error.userError e.message)
      (Core.verifyPipeline (translate ifExitsText) "/tmp" options)
    if rs.any (·.obligation.label == "dead1") then
      throw (IO.userError s!"{repr vcgen}: {rs.toList.map fun r => (r.obligation.label, r.formatOutcome)}")

private def condExitText :=
#strata
program Core;
procedure F(c : bool) {
  done: {
    outer: {
      if (c) {
        exit outer;
      }
      exit done;
    }
    check [reached]: false;
  }
  check [afterDone]: true;
};
#end

-- A conditional `exit` to a block's own label, before the statement that always exits: the block
-- can end normally (when `c` holds), so `reached` is reachable and is not an after-exit check.
-- `afterDone` follows `done`, which can also end normally.
#guard (Core.afterExitCheckIds afterExit).map (·.1.label) == ["dead"]
#guard Core.afterExitCheckIds (translate condExitText) == []

-- Under `strictCoverage`, a missing result fails the run.
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for b1 -/
#guard_msgs in
#eval bothWithOnlyA1 { Core.VerifyOptions.quiet with strictCoverage := true }

private def onlyDeadText :=
#strata
program Core;
procedure D() {
  L: {
    exit L;
    check [dead]: false;
  }
};
#end

-- A check no execution reaches is not a gap of the back end: under `strictCoverage` with
-- `--vcgen wp`, which gives it no result, the run still succeeds and reports it passing.
/-- info: dead: ✅ pass -/
#guard_msgs in
#eval runShow (translate onlyDeadText) { Core.VerifyOptions.quiet with vcgen := .wp, strictCoverage := true }
  lines (pipeline := corePipeline { Core.VerifyOptions.quiet with vcgen := .wp, strictCoverage := true })
  (solver := some noResults)

private def threeText :=
#strata
program Core;
procedure T() {
  check [first]: true;
  check [second]: true;
  check [third]: false;
};
#end

private def three : Core.Program := translate threeText

/-- A back end that reports `first` passing and `third` failing, and gives `second` no result. -/
private def skipSecond : Core.CoreSMTSolver := fun _ _ =>
  let ids := Core.reportedCheckIds three
  let fail (a : Imperative.AssertId Core.Expression) : Core.VCResult :=
    { pass a with outcome := .ok { satisfiabilityProperty := .unknown none,
                                   validityProperty := .sat [] } }
  pure (#[pass (ids.getD 0 ⟨"", {}⟩), fail (ids.getD 2 ⟨"", {}⟩)], {})

-- A result missing in the middle of a run: the later results keep their own verdicts, and the
-- missing check is reported not checked, after them.
/-- info: first: ✅ pass, third: ❌ fail, second: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval runShow three .quiet lines (pipeline := corePipeline .quiet) (solver := some skipSecond)

-- A run stopped at its first error is covered too: the check the back end gave no result is
-- reported not checked, after the result the run stopped at.
/-- info: first: ✅ pass, third: ❌ fail, second: ❓ not checked: the run stopped after third -/
#guard_msgs in
#eval runShow three { Core.VerifyOptions.quiet with stopOnFirstError := true } lines
  (pipeline := corePipeline { Core.VerifyOptions.quiet with stopOnFirstError := true })
  (solver := some skipSecond)

/-- The exit code of `verify` (`Strata.Cli.verifyExitCode`) on `p` under `options`, with the back end `solver`. -/
private def exitCodeOf (p : Core.Program) (options : Core.VerifyOptions)
    (solver : Core.CoreSMTSolver) : IO Unit :=
  runShow p options (fun rs => s!"exit: {Strata.Cli.verifyExitCode rs}")
    (pipeline := corePipeline options) (solver := some solver)

-- A check the back end returned no result for, in a run that did not stop, is a gap of the back
-- end: the run exits with code 3 (internal error) even though every other check passes.
/-- info: exit: (some 3) -/
#guard_msgs in
#eval exitCodeOf twoProcs .quiet onlyA1

-- In a run stopped at its first error, the check after the stop is not checked, which does not
-- decide the exit code: the failure the run stopped at does (code 2).
/-- info: exit: (some 2) -/
#guard_msgs in
#eval exitCodeOf three { Core.VerifyOptions.quiet with stopOnFirstError := true } skipSecond

/-- A stopped back end: it reports `first` passing, `third` failing and `second`, which it did not
    ask, not checked (`VCResult.ofNotChecked`), as the back ends do under `stopOnFirstError`. -/
private def stoppedAtThird : Core.CoreSMTSolver := fun _ _ =>
  let ids := Core.reportedCheckIds three
  let fail (a : Imperative.AssertId Core.Expression) : Core.VCResult :=
    { pass a with outcome := .ok { satisfiabilityProperty := .unknown none,
                                   validityProperty := .sat [] } }
  pure (#[pass (ids.getD 0 ⟨"", {}⟩), fail (ids.getD 2 ⟨"", {}⟩),
    Core.VCResult.ofNotChecked (pass (ids.getD 1 ⟨"", {}⟩)).obligation
      { Core.VerifyOptions.quiet with stopOnFirstError := true } (some "third")], {})

-- The not-checked results of a stopped run cover their checks: even under `strictCoverage`, the
-- run reports them and does not fail for a missing result.
/-- info: first: ✅ pass, third: ❌ fail, second: ❓ not checked: the run stopped after third -/
#guard_msgs in
#eval runShow three { Core.VerifyOptions.quiet with stopOnFirstError := true, strictCoverage := true }
  lines (pipeline := corePipeline
    { Core.VerifyOptions.quiet with stopOnFirstError := true, strictCoverage := true })
  (solver := some stoppedAtThird)

private def coverMissingText :=
#strata
program Core;
procedure C() {
  cover [k]: true;
};
#end

-- A cover with no result is reported not checked as a cover, not as an assertion.
/-- info: [(k, cover)] -/
#guard_msgs in
#eval runShow (translate coverMissingText) .quiet
  (fun rs => toString (rs.toList.map fun r =>
    (r.obligation.label, if r.obligation.property == .cover then "cover" else "assert")))
  (pipeline := corePipeline .quiet) (solver := some noResults)

/-! A front end that inlines every call, and Core's pipeline inlining again before call
elimination: every check answered reads as before, and an inlined cover copy after an `exit`
gets no line of its own. -/

private def callerCalleeText :=
#strata
program Core;
procedure callee(x : int) {
  assert [pos]: int.gt(x, 0);
};
procedure caller() {
  call callee(1);
  call callee(2);
};
#end

private def deadCoverCallText :=
#strata
program Core;
procedure Q(x : int) {
  assert [qa]: int.gt(x, 0);
  cover [qc]: int.gt(x, 0);
};
procedure P() {
  call Q(1);
  l: {
    exit l;
    call Q(0);
  }
};
#end

/-- `t` with every call inlined by the front end (`passInlineAll`), verified under `vcgen` and
    `strict` with Core's inlining again before call elimination when `coreInline`, and a back
    end that answers every obligation but those labeled in `drop`. -/
private def frontInlined (t : StrataDDM.Program) (vcgen : Core.VCGenMode) (strict : Bool)
    (coreInline : Bool) (drop : List String := []) (checkMode : Core.VerificationMode := .deductive) :
    IO Unit := do
  let p ← match ← (Strata.Core.runTransforms (translate t) [Strata.Core.passInlineAll]).toBaseIO with
    | .ok (p, _) => pure p
    | .error e => throw (IO.userError s!"transform failed: {e}")
  let options := { Core.VerifyOptions.quiet with vcgen, strictCoverage := strict, checkMode }
  let base := Core.corePipelinePhases options
  let first := [Core.cfgLoopElimPipelinePhase.phase.name, Core.callElimPipelinePhase.phase.name]
  let phases := if !coreInline then base else match base.findIdx? (first.contains ·.phase.name) with
    | some i => base.take i ++ [Core.ProgramFact.assertPhase .noCFGBodies,
        Core.withDirectCexLink (Core.procedureInliningPipelinePhase {})] ++ base.drop i
    | none => base
  match Core.ValidatedPipeline.ofList phases with
  | .error e => IO.println s!"no pipeline: {e}"
  | .ok vp =>
    runShow p options lines (pipeline := some vp) (solver := some (dropping drop))
      (externalPhases := [Strata.Core.passInlineAll.phase])

/-- info: pos: ✅ pass -/
#guard_msgs in
#eval frontInlined callerCalleeText .wp false true
/-- info: pos: ✅ pass -/
#guard_msgs in
#eval frontInlined callerCalleeText .wp true true
/-- info: pos: ✅ pass -/
#guard_msgs in
#eval frontInlined callerCalleeText (.symexec default) true true
/-- info: qa: ✅ pass, qc: ✅ pass -/
#guard_msgs in
#eval frontInlined deadCoverCallText .wp false false
/-- info: qa: ✅ pass, qc: ✅ pass -/
#guard_msgs in
#eval frontInlined deadCoverCallText .uwp false false

-- With real inlining, the callee's own obligation with no result, its two inlined copies
-- answered: the line reads not checked, and `--strict-coverage` fails.
/-- info: pos: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval frontInlined callerCalleeText .wp false false ["pos"]
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for pos -/
#guard_msgs in
#eval frontInlined callerCalleeText .wp true false ["pos"]
/-- info: pos: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval frontInlined callerCalleeText (.symexec default) false false ["pos"]

/-- `frontInlined t` with Core's inlining again, under each VC generator in `gens`, with and
    without `strictCoverage`, in `checkMode`. -/
private def frontInlinedLines (t : StrataDDM.Program) (gens : List (String × Core.VCGenMode))
    (checkMode : Core.VerificationMode := .deductive) : IO Unit := do
  for (name, vcgen) in gens do
    for strict in [false, true] do
      IO.print s!"{name}{if strict then " strict" else ""}: "
      frontInlined t vcgen strict true (checkMode := checkMode)

-- Under `uwp` and `usp` the passive VC phase adds an entry to each inlined copy's obligation, and
-- Core's inlining maps the copy to its callee's check: each copy is answered by its own result.
/--
info: uwp: pos: ✅ pass
uwp strict: pos: ✅ pass
usp: pos: ✅ pass
usp strict: pos: ✅ pass
-/
#guard_msgs in
#eval frontInlinedLines callerCalleeText [("uwp", .uwp), ("usp", .usp)]
/--
info: uwp: qa: ✅ pass, qc: ✅ pass
uwp strict: qa: ✅ pass, qc: ✅ pass
usp: qa: ✅ pass, qc: ✅ pass
usp strict: qa: ✅ pass, qc: ✅ pass
-/
#guard_msgs in
#eval frontInlinedLines deadCoverCallText [("uwp", .uwp), ("usp", .usp)]

-- In bug-finding mode the copy at the call after the folded `exit` is dead code where obligations
-- are stated, and its result is dropped: it is no gap, and `qa` reads as its live copy's result.
/--
info: symbolic: qa: ✅ pass
symbolic strict: qa: ✅ pass
wp: qa: ✅ pass
wp strict: qa: ✅ pass
symexec: qa: ✅ pass
symexec strict: qa: ✅ pass
symexec:per-path: qa: ✅ pass
symexec:per-path strict: qa: ✅ pass
uwp: qa: ✅ pass
uwp strict: qa: ✅ pass
usp: qa: ✅ pass
usp strict: qa: ✅ pass
-/
#guard_msgs in
#eval frontInlinedLines inlinedAfterFoldedExitText [("symbolic", .symbolic), ("wp", .wp),
  ("symexec", .symexec .always), ("symexec:per-path", .symexec .never), ("uwp", .uwp),
  ("usp", .usp)] (checkMode := .bugFinding)

-- A reached copy with no result is still a gap under `uwp` and `usp`: its callee's check, answered
-- by the other copy, does not stand for it.
/-- info: pos: ❓ not checked: the verification back end returned no result -/
#guard_msgs in
#eval frontInlined callerCalleeText .uwp false true ["$__inline1_pos"]
/-- info: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline1_pos (a copy of pos) -/
#guard_msgs in
#eval frontInlined callerCalleeText .usp true true ["$__inline1_pos"]

/-- `inlinedAfterFoldedExitText` with a second live call before the `exit`. -/
private def twoLiveAndDeadText :=
#strata
program Core;
procedure Q(x : int) {
  check [qa]: int.gt(x, 0);
};
procedure P() {
  call Q(1);
  call Q(2);
  l: {
    if (int.lt(1, 2)) { exit l; }
    call Q(0);
  }
};
#end

/-- `frontInlined t` with Core's inlining again and a back end that gives the checks labeled in
    `drop` no result, under `wp`, `symexec` and `uwp`, in both check modes, with and without
    `strictCoverage`. -/
private def droppedCopyLines (t : StrataDDM.Program) (drop : List String) : IO Unit := do
  for (n, vcgen) in [("wp", Core.VCGenMode.wp), ("symexec", .symexec .always), ("uwp", .uwp)] do
    for checkMode in [Core.VerificationMode.bugFinding, .deductive] do
      for strict in [false, true] do
        let mode := if checkMode == .bugFinding then "bug-finding" else "deductive"
        IO.print s!"{n} {mode}{if strict then " strict" else ""}: "
        frontInlined t vcgen strict true drop (checkMode := checkMode)

-- The copy at the call after the folded `exit` gets no result: no execution reaches it, so it is
-- no gap in either check mode, and `qa` reads as its live copy's result.
/--
info: wp bug-finding: qa: ✅ pass
wp bug-finding strict: qa: ✅ pass
wp deductive: qa: ✅ pass
wp deductive strict: qa: ✅ pass
symexec bug-finding: qa: ✅ pass
symexec bug-finding strict: qa: ✅ pass
symexec deductive: qa: ✅ pass
symexec deductive strict: qa: ✅ pass
uwp bug-finding: qa: ✅ pass
uwp bug-finding strict: qa: ✅ pass
uwp deductive: qa: ✅ pass
uwp deductive strict: qa: ✅ pass
-/
#guard_msgs in
#eval droppedCopyLines inlinedAfterFoldedExitText ["$__inline2_qa"]

-- Only the dead copy is answered: its result answers that copy, never the callee's own `qa`, which
-- reads not checked.
/--
info: wp bug-finding: qa: ❓ not checked: the verification back end returned no result
wp bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for qa; no result for $__inline1_qa (a copy of qa)
wp deductive: qa: ❓ not checked: the verification back end returned no result
wp deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for qa; no result for $__inline1_qa (a copy of qa)
symexec bug-finding: qa: ❓ not checked: the verification back end returned no result
symexec bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for qa; no result for $__inline1_qa (a copy of qa)
symexec deductive: qa: ❓ not checked: the verification back end returned no result
symexec deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for qa; no result for $__inline1_qa (a copy of qa)
uwp bug-finding: qa: ❓ not checked: the verification back end returned no result
uwp bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for qa; no result for $__inline1_qa (a copy of qa)
uwp deductive: qa: ❓ not checked: the verification back end returned no result
uwp deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for qa; no result for $__inline1_qa (a copy of qa)
-/
#guard_msgs in
#eval droppedCopyLines inlinedAfterFoldedExitText ["qa", "$__inline1_qa"]

-- Two live calls and a dead one: either live copy with no result is a gap.
/--
info: wp bug-finding: qa: ❓ not checked: the verification back end returned no result
wp bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline1_qa (a copy of qa)
wp deductive: qa: ❓ not checked: the verification back end returned no result
wp deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline1_qa (a copy of qa)
symexec bug-finding: qa: ❓ not checked: the verification back end returned no result
symexec bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline1_qa (a copy of qa)
symexec deductive: qa: ❓ not checked: the verification back end returned no result
symexec deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline1_qa (a copy of qa)
uwp bug-finding: qa: ❓ not checked: the verification back end returned no result
uwp bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline1_qa (a copy of qa)
uwp deductive: qa: ❓ not checked: the verification back end returned no result
uwp deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline1_qa (a copy of qa)
-/
#guard_msgs in
#eval droppedCopyLines twoLiveAndDeadText ["$__inline1_qa"]
/--
info: wp bug-finding: qa: ❓ not checked: the verification back end returned no result
wp bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline2_qa (a copy of qa)
wp deductive: qa: ❓ not checked: the verification back end returned no result
wp deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline2_qa (a copy of qa)
symexec bug-finding: qa: ❓ not checked: the verification back end returned no result
symexec bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline2_qa (a copy of qa)
symexec deductive: qa: ❓ not checked: the verification back end returned no result
symexec deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline2_qa (a copy of qa)
uwp bug-finding: qa: ❓ not checked: the verification back end returned no result
uwp bug-finding strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline2_qa (a copy of qa)
uwp deductive: qa: ❓ not checked: the verification back end returned no result
uwp deductive strict: error: ❌ The verification back end did not return a result for each check of the program: no result for $__inline2_qa (a copy of qa)
-/
#guard_msgs in
#eval droppedCopyLines twoLiveAndDeadText ["$__inline2_qa"]

/-- A loop whose invariant's maintenance is not provable. -/
private def loopInvText :=
#strata
program Core;
procedure L(n : int) {
  var i : int := 0;
  while (int.lt(i, n))
    invariant int.ge(i, 0)
  {
    i := int.add(i, 2);
    i := int.sub(i, 3);
  }
};
#end

/-- A precondition that holds at the first call site and fails at the second. -/
private def callSitePreText :=
#strata
program Core;
procedure G(x : int)
spec {
  requires [gpre]: int.gt(x, 0);
}
{ };
procedure H() {
  call G(1);
  call G(0);
};
#end

/-- `t` verified under `vcgen` and `strict`, with the Core pipeline inlining every call before the
    loops of CFG bodies are cut and calls are eliminated, and a back end that gives the checks
    labeled in `drop` no result (`none`: the real back end). -/
private def coreInlineOnly (t : StrataDDM.Program) (vcgen : Core.VCGenMode) (strict : Bool)
    (drop : Option (List String)) : IO Unit := do
  let options := { Core.VerifyOptions.quiet with vcgen, strictCoverage := strict }
  let base := Core.corePipelinePhases options
  let first := [Core.cfgLoopElimPipelinePhase.phase.name, Core.callElimPipelinePhase.phase.name]
  let phases := match base.findIdx? (first.contains ·.phase.name) with
    | some i => base.take i ++ [Core.ProgramFact.assertPhase .noCFGBodies,
        Core.withDirectCexLink (Core.procedureInliningPipelinePhase {})] ++ base.drop i
    | none => base
  match Core.ValidatedPipeline.ofList phases with
  | .error e => IO.println s!"no pipeline: {e}"
  | .ok vp => runShow (translate t) options lines (pipeline := some vp) (solver := drop.map dropping)

/-- `reachedTwiceText` with `dead` written twice exactly before the `exit`: both copies reached. -/
private def deadTwiceReached : Core.Program :=
  let p := translate reachedTwiceText
  let onBlock (ss : List Core.Statement) : List Core.Statement :=
    ss.flatMap fun s => match s with
      | .cmd (.cmd (.event _ "dead" _ _)) => [s, s]
      | s => [s]
  { p with decls := p.decls.map fun d => match d with
    | .proc q pmd => .proc { q with body := match q.body with
        | .structured ss opq => .structured (ss.map fun
            | .block l bs md => .block l (onBlock bs) md
            | s => s) opq
        | b => b } pmd
    | d => d }

/-- A back end that passes only the first obligation of each label. -/
private def firstPerLabel : Core.CoreSMTSolver := fun factory oblProgram =>
  match Core.obligationsOf oblProgram factory with
  | .ok obs =>
    let kept := obs.toList.foldl (init := ([], [])) fun (acc, seen) o =>
      if seen.contains o.label then (acc, seen) else (o :: acc, o.label :: seen)
    pure ((kept.1.reverse.map fun o => pass ⟨o.label, o.metadata⟩).toArray, {})
  | .error e => throw e

-- Not covered: a check written twice exactly, both copies reached, the back end answering one of
-- the two obligations. A result cannot tell the two copies apart, so the line reads the answered
-- copy's pass, also under `--strict-coverage`. That reading hides the missing result, so it is not
-- asserted here: the program stays for a change that covers this case.
#eval
  let o := { Core.VerifyOptions.quiet with strictCoverage := true }
  runShow deadTwiceReached o
    (fun rs => s!"{lines rs} ({(rs.toList.filter (·.obligation.label == "dead")).length} result(s) for dead)")
    (pipeline := corePipeline o) (solver := some firstPerLabel)

/-! ### Checks the Core pipeline generates or copies

Coverage compares the results with the assertions and covers the program writes and a front end's
copies of them. A check the Core pipeline generates (a loop invariant's maintenance, a call site's
precondition) or copies (the Core pipeline's inlining) is not compared, so with a back end that
returns no result for its obligation it still reads as passing under `--strict-coverage`. Those
readings are wrong passes, so they are not asserted: each program stays, with the real back end's
verdict in a comment, for a change that covers it. -/

-- The real back end: `insertLoopInvAssert_invariant_loop_0_0: ❓ unknown (pass on 1 path,
-- unknown on 1 path): maintenance`. With no result for the maintenance obligation it reads pass
-- today, a wrong pass.
#eval
  let o := { Core.VerifyOptions.quiet with vcgen := .wp, strictCoverage := true }
  runShow (translate loopInvText) o lines (pipeline := corePipeline o)
    (solver := some (dropping ["insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0"]))

-- `G`'s precondition fails at `call G(0)` (`$__callElimAssert_gpre_3`). With no result for that
-- call site, only the other one's pass is left today, a wrong pass.
#eval
  let o := { Core.VerifyOptions.quiet with vcgen := .wp, strictCoverage := true }
  runShow (translate callSitePreText) o lines (pipeline := corePipeline o)
    (solver := some (dropping ["$__callElimAssert_gpre_3"]))

-- `callerCalleeText` inlined by the Core pipeline only. The real back end:
/-- info: pos: ❌ fail (fail on 1 path, pass on 2 paths) -/
#guard_msgs in
#eval coreInlineOnly callerCalleeText .wp false none

-- With no result for the callee's own `pos`, its Core-made copies' passes answer it: it reads pass
-- today, a wrong pass.
#eval coreInlineOnly callerCalleeText .wp true (some ["pos"])

end Strata.OriginCoverageTests
