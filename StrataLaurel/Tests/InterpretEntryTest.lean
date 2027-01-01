/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Implementation
import Strata.Languages.Core.ProgramEvalM
import StrataDDM.Integration.Lean.HashCommands
import StrataLaurel.Tests.Util.TestLaurel

open Strata
open StrataTest.Util
open Std (ToFormat Format format)

/-! ## Entry-point marker for concrete interpretation (`laurelInterpret`)

The `laurelInterpret` CLI command picks the procedure(s) to run from the
producer's `entry` markers rather than by a hard-coded name: a Laurel procedure
written with an `entry` clause sets `isInterpretEntry`, the Laurel→Core translator
carries that into Core metadata, and `Core.Program.entryProcedures` reads it
back.

These tests exercise that path end-to-end at the Lean level (Laurel text → Core
→ `entryProcedures` → `runEntryEval`), since the CLI command itself consumes a Laurel
Ion file and there is no text→Ion CLI step to drive a shell test. The helper
mirrors `laurelInterpretCommand`: translate to Core, then run every marked
entry and report its result. -/

namespace StrataTest.Laurel.InterpretEntry

/-- Names of the procedures the producer marked `entry`, in declaration order. -/
private def markedEntryNames (core : Core.Program) : List String :=
  (Core.Program.entryProcedures core).map (·.header.name.name)

/-- Mirror of `laurelInterpretCommand`: translate a Laurel program to Core
    and run every procedure marked `entry`, reporting the entries that were
    selected and the outcome of each run. Prints, in order:
      * `entries: [..]` — the names selected purely from the markers, proving
        the marker (not a by-name `__main__`/`main` lookup) drove selection.
      * one line per entry: `ok` or why the run stopped (e.g. a failed `assert`).
    Each entry runs under `EvalM` (`Core.Program.runEntryEval`), halting at the first failed
    assertion, with `assume`s as no-ops (`AssumePolicy.ignore`), as in the `laurelInterpret`
    command. -/
private def runMarkedEntries (laurel : Laurel.LaurelProgram) (fuel : Nat := 10000) :
    IO Unit := do
  let core ← match ← Laurel.translate { analysisMode := .Execute } laurel with
    | (some core, _) => pure core
    | (none, diags) => IO.println s!"translation failed: {diags.map (·.message)}"; return
  let core ← match Core.typeCheck Core.VerifyOptions.quiet core with
    | .ok prog => pure prog
    | .error e => IO.println s!"type error: {e.message}"; return
  -- Inline bodied functions so concrete evaluation can reduce them, exactly as
  -- the real command and `TestLaurelVerification`'s interpret helper do. Operators reach
  -- Core as calls to their built-in wrapper functions (`$add`, …), so without
  -- this an `assert x + x == 4` never reduces to a bool.
  let core := Core.Program.inlineBodiedFunctions core
  IO.println s!"entries: {markedEntryNames core}"
  match core.run with
  | .error diag => IO.println s!"setup failed: {diag}"
  | .ok E =>
    match Core.Program.entryProcedures core with
    | [] => IO.println "no entry marked"
    | entries =>
      for p in entries do
        let name := p.header.name.name
        -- Report a stable outcome. Assertion labels are assigned from a global
        -- counter during translation, so we report `assert failed` rather than
        -- the volatile label; the command itself maps these back to source
        -- ranges instead of printing the raw label.
        -- `assume`s are no-ops at run time, as in the `laurelInterpret` command: the record
        -- `assume $tagOf(r) == C_TypeTag()` of a `new C` reads an abstract function.
        let opts : Core.EvalOpts := { fuel := E.exprEnv.config.fuel, assertPolicy := .halt,
                                      assumePolicy := .ignore, callMode := .execute }
        match (Core.Program.runEntryEval opts E p fuel).halt with
        | none => IO.println s!"{name}: ok"
        | some (.assertFailed _) => IO.println s!"{name}: assert failed"
        | some h => IO.println s!"{name}: {h.describe}"

/-- Parse a Laurel `#strata` program for use with `runMarkedEntries`. -/
private def parse (pgm : StrataDDM.Program) : IO Laurel.LaurelProgram :=
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProgram pgm) with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"parse error: {e}")

/-! ### A single marked entry is selected and run -/

private def markedPgm : StrataDDM.Program :=
#strata
program Laurel;
procedure helper()
  opaque
{
  check false
};
procedure runMe()
  entry
  opaque
{
  var x: int := 2;
  check x + x == 4
};
#end

-- Only `runMe` is marked, so `helper`'s `assert false` is never reached: the
-- marker selects the entry, not a by-name lookup or a run-everything default.
/-- info: entries: [runMe]
runMe: ok
-/
#guard_msgs in
#eval do runMarkedEntries (← parse markedPgm)

/-! ### A failing assertion in the marked entry surfaces as a runtime error -/

private def failingPgm : StrataDDM.Program :=
#strata
program Laurel;
procedure runMe()
  entry
  opaque
{
  var x: int := 5;
  check x == 10
};
#end

/-- info: entries: [runMe]
runMe: assert failed
-/
#guard_msgs in
#eval do runMarkedEntries (← parse failingPgm)

/-! ### Multiple marked entries all run, in declaration order -/

private def multiPgm : StrataDDM.Program :=
#strata
program Laurel;
procedure first()
  entry
  opaque
{
  check 1 + 1 == 2
};
procedure notMarked()
  opaque
{
  check false
};
procedure second()
  entry
  opaque
{
  check 2 * 3 == 6
};
#end

/-- info: entries: [first, second]
first: ok
second: ok
-/
#guard_msgs in
#eval do runMarkedEntries (← parse multiPgm)

/-! ### No marker → no entry selected

Mirrors the command's "no entry point found" guard: `entryProcedures` is empty
when nothing is marked, even though a `main` procedure exists. -/

private def unmarkedPgm : StrataDDM.Program :=
#strata
program Laurel;
procedure main()
  opaque
{
  check true
};
#end

/-- info: entries: []
no entry marked
-/
#guard_msgs in
#eval do runMarkedEntries (← parse unmarkedPgm)

/-! ### No marker is an error for `testLaurelExecution`

`testLaurelExecution` runs the concrete interpreter by default, so a block that marks
no `entry` has nothing to interpret and says so rather than passing quietly. A block
that genuinely cannot be interpreted opts out with `skipCoreInterpreter := true`. -/

/-- error: testLaurelExecution: no `entry` procedure is marked, so the interpreter has nothing to run. Mark a parameterless procedure `entry`, or say `skipCoreInterpreter := true` if this block cannot be interpreted.
-/
#guard_msgs in
#eval testLaurelExecution { skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure noEntryMarked()
  opaque
{
  check 1 + 1 == 2
};
#end

-- Opting out is how a block with no `entry` stays silent.
#guard_msgs in
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure noEntryOptedOut()
  opaque
{
  check 1 + 1 == 2
};
#end

/-! ### Transparent body with no assertions still survives as an entry

Regression: a transparent, no-assert body (e.g. plain `{ return 5 }`) hits the
`.Transparent` branch of `needsProcTwin` and — absent this test — would be
folded into a function-only twin during the transparency pass, dropping the
`Core.Decl.proc` arm that carries the `entryPoint` metadata. The entry marker
must be enough on its own to keep the procedure alive as a proc. -/

private def transparentEntryPgm : StrataDDM.Program :=
#strata
program Laurel;
procedure runMe(): int
  entry
{
  return 5
};
#end

/-- info: entries: [runMe]
runMe: ok
-/
#guard_msgs in
#eval do runMarkedEntries (← parse transparentEntryPgm)

/-! ### An `entry`-marked procedure with inputs is rejected at parse time

`runEntry` invokes an entry procedure with no arguments, so a marker on a
procedure that takes inputs would silently run it with unbound inputs. Reject
the combination here rather than papering over it downstream. -/

private def entryWithInputsPgm : StrataDDM.Program :=
#strata
program Laurel;
procedure takesInput(x: int)
  entry
  opaque
{
  check x == x
};
#end

/-- info: parse error: entry procedure 'takesInput' cannot take inputs: an entry point is invoked with no arguments
-/
#guard_msgs in
#eval do
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProgram entryWithInputsPgm) with
  | .ok _ => IO.println "parse ok (unexpected)"
  | .error e => IO.println s!"parse error: {e}"

/-! ### `Laurel.withEntryHarness` runs an unmarked procedure, as `--entry` does -/

private def harnessPgm : StrataDDM.Program :=
#strata
program Laurel;
var g: int := 0
constrained pos = x: int where x > 0 witness 1
composite Box {
  procedure m(self: Box)
    opaque
  { };
}
procedure marked()
  entry
  opaque
{ };
procedure target()
  opaque
{
  var b: Box := new Box;
  g := 1
};
procedure caller()
  opaque
{
  target()
};
procedure withContract() returns (r: int)
  opaque
  ensures r == 2
{
  r := 1
};
procedure withRequires()
  requires false
  opaque
{ };
procedure reentrant()
  requires g == 0
  opaque
{
  g := g + 1;
  if g < 2 then { reentrant() }
};
datatype Tag {
  collides?entry()
}
procedure collides()
  opaque
{ };
procedure withInput(x: int)
  opaque
{ };
procedure overloaded(x: int)
  opaque
{ };
procedure overloaded()
  opaque
{ };
procedure transparent(): int
{
  return failing()
};
procedure failing(): int
{
  check false;
  return 0
};
procedure positive(): pos
{
  return 5
};
procedure throwing()
  throws (e: int)
  opaque
{
  throw 42
};
coroutine spawned()
{ };
#end

private def runHarnessed (pgm : StrataDDM.Program) (name : String)
    (prepare : Laurel.LaurelProgram → Laurel.LaurelProgram := id) : IO Unit := do
  match Laurel.withEntryHarness (prepare (← parse pgm)) name with
  | .ok harnessed => runMarkedEntries harnessed
  | .error e => IO.println e

-- `target` allocates and writes `g`, so it takes `$heap` and `g`, and has a caller, which
-- marking it would break. Only the new entry runs, not `marked`, and `target`'s frame does not
-- halt the run.
/-- info: entries: [target?entry]
target?entry: ok
-/
#guard_msgs in
#eval runHarnessed harnessPgm "target"

-- Every producer entry is replaced, including a method's, which only an Ion producer can mark:
-- the parser rejects an entry with inputs.
/-- info: entries: [target?entry]
target?entry: ok
-/
#guard_msgs in
#eval runHarnessed harnessPgm "target"
  (prepare := Laurel.mapLaurelProgramProcedures ({ · with isInterpretEntry := true }))

-- The target's postcondition is checked when the harness's call returns.
/-- info: entries: [withContract?entry]
withContract?entry: assert failed
-/
#guard_msgs in
#eval runHarnessed harnessPgm "withContract"

-- An entry point's `requires` is assumed rather than checked.
/-- info: entries: [withRequires?entry]
withRequires?entry: ok
-/
#guard_msgs in
#eval runHarnessed harnessPgm "withRequires"

-- A recursive call still checks the `requires` that the entry's call skips.
/-- info: entries: [reentrant?entry]
reentrant?entry: assert failed
-/
#guard_msgs in
#eval runHarnessed harnessPgm "reentrant"

-- The entry is named apart from every name the program declares.
/-- info: entries: [collides?entry@1]
collides?entry@1: ok
-/
#guard_msgs in
#eval runHarnessed harnessPgm "collides"

/--
info: entry procedure 'withInput' cannot take inputs or type parameters: an entry point is invoked
with no arguments
-/
#guard_msgs in
#eval runHarnessed harnessPgm "withInput"

-- The overload without parameters runs, though another is declared first.
/-- info: entries: [overloaded?entry]
overloaded?entry: ok
-/
#guard_msgs in
#eval runHarnessed harnessPgm "overloaded"

-- A transparent target runs as a procedure, as it would if marked, so its callee's assert runs.
/-- info: entries: [transparent?entry]
transparent?entry: assert failed
-/
#guard_msgs in
#eval runHarnessed harnessPgm "transparent"

-- A transparent target with a constrained result runs.
/-- info: entries: [positive?entry]
positive?entry: ok
-/
#guard_msgs in
#eval runHarnessed harnessPgm "positive"

-- An exception escaping the target fails the run, as it would escape a program's entry point.
/-- info: entries: [throwing?entry]
throwing?entry: assert failed
-/
#guard_msgs in
#eval runHarnessed harnessPgm "throwing"

/-- info: entry procedure 'spawned' cannot be a coroutine: calling one only constructs it -/
#guard_msgs in
#eval runHarnessed harnessPgm "spawned"

/-! ### Transitional shim: the pre-`entry` 8-argument procedure shape still parses

The `procedure` operator gained a positional `entry` argument (8 → 9 args).
A post-CR binary must still consume Ion artifacts produced by an older
grammar, so `parseProcedure` accepts the legacy 8-argument shape and treats
the missing entry clause as absent. `#strata` always emits the current 10-arg
form, so we synthesize the legacy shape by dropping the entry arg from a parsed
procedure op. -/

private def entryProc : StrataDDM.Program :=
#strata
program Laurel;
procedure runMe()
  entry
  opaque
{
  check true
};
#end

/-- Extract the inner `Laurel.procedure` operation from the single
    `procedureCommand` in a parsed program. -/
private def procedureOp (prog : StrataDDM.Program) : Option StrataDDM.Operation := do
  let cmd ← prog.commands[0]?
  match (cmd.args[0]? : Option StrataDDM.Arg) with
  | some (.op procOp) => some procOp
  | _ => none

/-- Reproduce the legacy pre-`typeParams`, pre-`throws`, pre-`entry` 8-argument procedure
    shape from the current 14-argument op (`name, typeParams, parameters, returnType,
    returnParameters, throws, requires, invokeOn, entry, implicit, frame, unverified, opaqueSpec,
    body`) by keeping only `name, parameters, returnType, returnParameters, requires, invokeOn,
    opaqueSpec, body` (indices 0,2,3,4,6,7,12,13 — dropping the `typeParams`, `throws`, `entry`,
    `implicit`, `frame` and `unverified` slots). An
    older producer — before those clauses were added — would emit exactly this shape; the
    transitional shim in the concrete-to-abstract translator upgrades it back to the current
    form. -/
private def dropEntryArg (op : StrataDDM.Operation) : StrataDDM.Operation :=
  { op with args := #[0, 2, 3, 4, 6, 7, 12, 13].filterMap (fun i => op.args[i]?) }

-- The legacy 8-arg shape parses without error and yields `isInterpretEntry := false`
-- (no entry clause present): the transitional shim upgrades the pre-typeParams/throws/entry
-- shape to the current 11-arg form by splicing those slots in as absent.
/-- info: 8-arg parse ok, isInterpretEntry = false
-/
#guard_msgs in
#eval do
  let some op := procedureOp entryProc | IO.println "no procedure op"
  let legacy := dropEntryArg op
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProcedure (.op legacy)) with
  | .ok proc => IO.println s!"{legacy.args.size}-arg parse ok, isInterpretEntry = {proc.isInterpretEntry}"
  | .error e => IO.println s!"parse error: {e}"

/-! ### Transitional shim: the pre-exception 9-argument shape still parses

A producer built after the `entry` clause was added but before the
exceptional contract (`throws` and `throwsOn` cases)
emits the 9-argument shape (`entry` present, no exception clauses).
`parseProcedure` upgrades it to the current 10-arg form by splicing in the
absent exception clauses while keeping `entry` — so, unlike the 8-arg shape
(which predates `entry`), `isInterpretEntry` stays `true`. This exercises the
9-arg → 10-arg shim arm, distinct from the 8-arg arm above. -/

/-- Reproduce the pre-`typeParams`, pre-`throws` 9-argument procedure shape (with `entry`
    but without the polymorphism or exceptional-contract clauses) from the current 14-argument
    op by keeping only `name, parameters, returnType, returnParameters, requires, invokeOn,
    entry, opaqueSpec, body` (indices 0,2,3,4,6,7,8,12,13 — dropping the `typeParams`,
    `throws`, `implicit`, `frame` and `unverified` slots). -/
private def drop9ArgShape (op : StrataDDM.Operation) : StrataDDM.Operation :=
  { op with args := #[0, 2, 3, 4, 6, 7, 8, 12, 13].filterMap (fun i => op.args[i]?) }

-- The legacy 9-arg shape parses without error and preserves `isInterpretEntry := true`,
-- since the entry clause is kept (only the exceptional-contract clauses are absent).
/-- info: 9-arg parse ok, isInterpretEntry = true
-/
#guard_msgs in
#eval do
  let some op := procedureOp entryProc | IO.println "no procedure op"
  let legacy := drop9ArgShape op
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProcedure (.op legacy)) with
  | .ok proc => IO.println s!"{legacy.args.size}-arg parse ok, isInterpretEntry = {proc.isInterpretEntry}"
  | .error e => IO.println s!"parse error: {e}"

/-! ### Transitional shim: the 2-argument `opaqueSpec` shape still parses

`opaqueSpec` carries the exceptional behavior cases alongside the normal-path
clauses, so it takes three arguments (`ensures`, `modifies`, `throwsOn`). A
producer emitting a contract without exceptional cases emits only the first two,
and `parseProcedure` reads that shape as having no cases. This is a separate shim
arm from the procedure-level ones above: the arity that differs is the *nested*
`opaqueSpec` operation's, not the enclosing `procedure`'s. -/

/-- Reproduce the 2-argument `opaqueSpec` shape by dropping the `throwsOn` slot
    from the procedure's `opaqueSpec` argument (index 12 in the 14-arg op), leaving
    `#[ensures, modifies]`. The enclosing `procedure` keeps its current 14-arg
    form, so this isolates the `opaqueSpec` shim arm. -/
private def drop2ArgOpaqueSpec (op : StrataDDM.Operation) : StrataDDM.Operation :=
  match (op.args[12]? : Option StrataDDM.Arg) with
  | some (.option ann (some (.op os))) =>
    let os' := { os with args := os.args.take 2 }
    { op with args := op.args.set! 12 (.option ann (some (.op os'))) }
  | _ => op

/-- The arity of the `opaqueSpec` operation nested at index 12, or `none` when that
    argument is not a present `opaqueSpec`. Reported by the test below so the
    shape being parsed is pinned, rather than assumed. -/
private def opaqueSpecArity (op : StrataDDM.Operation) : Option Nat :=
  match (op.args[12]? : Option StrataDDM.Arg) with
  | some (.option _ (some (.op os))) => some os.args.size
  | _ => none

-- The 2-arg `opaqueSpec` parses without error and yields no exceptional behavior
-- cases, rather than failing to match the current (5-argument) shape. The arities
-- are printed on both sides so the test cannot pass vacuously: were the rewrite
-- not to fire, `before` and `after` would both read 5.
/-- info: opaqueSpec arity before = (some 5), after = (some 2)
opaqueSpec 2-arg parse ok, throwsOn cases = 0
-/
#guard_msgs in
#eval do
  let some op := procedureOp entryProc | IO.println "no procedure op"
  let legacy := drop2ArgOpaqueSpec op
  IO.println s!"opaqueSpec arity before = {opaqueSpecArity op}, after = {opaqueSpecArity legacy}"
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProcedure (.op legacy)) with
  | .ok proc => IO.println s!"opaqueSpec 2-arg parse ok, throwsOn cases = {proc.throwsOn.length}"
  | .error e => IO.println s!"parse error: {e}"

private def dropImplicitArg (op : StrataDDM.Operation) : StrataDDM.Operation :=
  { op with args := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13].filterMap (fun i => op.args[i]?) }

/-- info: 11-arg parse ok, isInterpretEntry = true, isImplicit = false
-/
#guard_msgs in
#eval do
  let some op := procedureOp entryProc | IO.println "no procedure op"
  let legacy := dropImplicitArg op
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProcedure (.op legacy)) with
  | .ok proc => IO.println s!"{legacy.args.size}-arg parse ok, isInterpretEntry = {proc.isInterpretEntry}, isImplicit = {proc.isImplicit}"
  | .error e => IO.println s!"parse error: {e}"

private def dropFrameArg (op : StrataDDM.Operation) : StrataDDM.Operation :=
  { op with args := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13].filterMap (fun i => op.args[i]?) }

/-- info: 12-arg parse ok, isInterpretEntry = true, isFrame = false
-/
#guard_msgs in
#eval do
  let some op := procedureOp entryProc | IO.println "no procedure op"
  let legacy := dropFrameArg op
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProcedure (.op legacy)) with
  | .ok proc => IO.println s!"{legacy.args.size}-arg parse ok, isInterpretEntry = {proc.isInterpretEntry}, isFrame = {proc.isFrame}"
  | .error e => IO.println s!"parse error: {e}"

private def dropUnverifiedArg (op : StrataDDM.Operation) : StrataDDM.Operation :=
  { op with args := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13].filterMap (fun i => op.args[i]?) }

/-- info: 13-arg parse ok, isInterpretEntry = true, isUnverified = false
-/
#guard_msgs in
#eval do
  let some op := procedureOp entryProc | IO.println "no procedure op"
  let legacy := dropUnverifiedArg op
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProcedure (.op legacy)) with
  | .ok proc => IO.println s!"{legacy.args.size}-arg parse ok, isInterpretEntry = {proc.isInterpretEntry}, isUnverified = {proc.isUnverified}"
  | .error e => IO.println s!"parse error: {e}"

end StrataTest.Laurel.InterpretEntry
