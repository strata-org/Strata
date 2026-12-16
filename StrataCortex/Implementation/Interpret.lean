/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelCompilationPipeline
public import StrataLaurel.Implementation.DropDeadCode
public import StrataLaurel.Implementation.CopyMutatedInputs
public import StrataCortex.Implementation.Pipeline
public import Strata.Languages.Cortex.Interpreter
public import Strata.Languages.Cortex.LowerCTE
public import Strata.Languages.Cortex.Cleanup
public import Strata.Languages.Cortex.LowerDispatch
public import Strata.Languages.Cortex.LowerGlobals

namespace Cortex

open Strata Strata.Laurel

open Cortex.Interp

public section

def cortexStopMessage : StopReason → String
  | .engine .replayFuelExhausted => "resource-limit: out of fuel"
  | .engine .callDepthExceeded => "resource-limit: the call-depth limit was exceeded"
  | .engine r => r.describe
  | .stop summary => summary
  | .lowering msg => s!"lowering: {msg}"
  | .typeError msg => s!"type error: {msg}"
  | .notLowered c => s!"`{c}` was not lowered"
  | .procedureWithoutBody n => s!"entry procedure {n} has no body"
  | .callWithoutBody n => s!"a call to '{n}', which has no body to run"
  | .invalidDatatypes msg => s!"invalid datatypes: {msg}"
  | .danglingReference => "dangling-reference: a reference to no object"
  | .indexOutOfRange i n => s!"index-out-of-range: index {i} is out of range for an array of length {n}"
  | .negativeArrayLength n => s!"negative-array-length: array length {n} is negative"
  | .arrayLengthOverLimit n limit =>
    s!"resource-limit: array length {n} is over the interpreter's limit of {limit}"
  | .arrayTypeMismatch t a =>
    s!"array-type-mismatch: array type {Std.format a} is not a subtype of (Array {Std.format (t : Lambda.LTy)})"
  | .notAnArray => "the object is not an array"
  | .elementNotAReference a => s!"the elements of array type {Std.format a} are not references"
  | .missingField f => s!"the object has no field {f.owner}.{f.field}"
  | .uninitializedField f =>
    s!"no-model: the field {f.owner}.{f.field} is read before it is written, and its type has no default value"
  | .noDefault msg => s!"allocation: {msg}"
  | .implementationDefined w => s!"implementation-defined: {w}"
  | .raised _ _ => "uncaught exception"
  | .at _ r => cortexStopMessage r

/-- Where a run stopped (`StopReason.locate`), when that has a source location. -/
def stopLocation : StopReason → Option Strata.FileRange
  | .at md _ => Imperative.getFileRange md
  | _ => none

/-- Whether `r` is one of the interpreter's bounds, its fuel, its call depth or the length of an
array, running out. -/
def isResourceLimit : StopReason → Bool
  | .engine .replayFuelExhausted | .engine .callDepthExceeded | .arrayLengthOverLimit .. => true
  | .at _ r => isResourceLimit r
  | _ => false

/-- Whether `r` is a stop, a frontend's (`stopSummary?`), a heap access that Java answers with an exception (a
dereference of no object, an index out of range, an array of negative length, an element type the array does not
have), past which the run has no model either, a read of a field that holds no value, a use of an unspecified value
that the language leaves open, or a resource limit: a run that a stop ends has no verdict. Any other reason is an
interpreter error. -/
def isStop : StopReason → Bool
  | .stop _ | .danglingReference | .indexOutOfRange .. | .negativeArrayLength _
  | .arrayTypeMismatch .. | .uninitializedField _ | .implementationDefined _ => true
  | .at _ r => isStop r
  | r => isResourceLimit r

/-- What running the `entry` procedures of a program on the Cortex interpreter
produced. -/
structure InterpretOutcome where
  /-- The failed and the undecided assertions, the uncaught exceptions, the stops and the places of the interpreter
  errors, each reported once. -/
  diagnostics : Array Message := #[]
  /-- The entry procedures in which a check failed at a source location. A failed check is a verdict even when a stop
  ends the run later: the run reached it before using anything it has no model of. So is a failed check that a
  reference is not null (`JavaPrelude.nullCheckSummary`), located or not, when an interpreter error ends the run
  later: the run reached it before unwrapping the null reference it guarded. One with no source location, such as
  one in a library body, is reported at the entry. -/
  failed : Array String := #[]
  /-- The entry procedures that a stop ended, or in which an unspecified value left a check undecided. -/
  stops : Array String := #[]
  /-- The entry procedures that ended on an interpreter error, could not evaluate an assertion, or failed or stopped
  without a source location, each with the reason. -/
  errors : Array (String × String) := #[]

/-- How a run of a program's entry procedures ended. -/
inductive RunOutcome where
  | passed
  | stopped
  | failed
  | error
  deriving DecidableEq, Repr

/-- How the run ended: the worst of its entries, an interpreter error before a failed check, and a failed check
before a stop. -/
def InterpretOutcome.outcome (o : InterpretOutcome) : RunOutcome :=
  if !o.errors.isEmpty then .error
  else if !o.failed.isEmpty then .failed
  else if !o.stops.isEmpty then .stopped
  else .passed

/-- Run every `entry` procedure of `m` on the Cortex interpreter, after the
cleanup passes, giving each procedure and each call `fuel` steps. With
`cleanup := false` the cleanup passes are skipped, for comparing the two runs.
The program is prepared once (`prepare`), not once per entry procedure. A program that `prepare`
rejects is not run: its reason is the error of each entry procedure, but for a time binder that the run does not
evaluate, which is the error. The error is the reason a pass rejected the program, or `prepare` one without an
entry procedure. -/
def interpretProgram (m : Cortex.UnorderedProgram) (fuel : Nat) (cleanup : Bool := true) :
    Except String InterpretOutcome := do
  let m ← if cleanup then (Cortex.Cleanup.run m).mapError (s!"Cleanup: {·}") else pure m
  let pre ← match prepare m with
    | .ok pre => pure pre
    | .error (.lowering e) => throw s!"lowering: {e}"
    | .error e =>
      let entries := m.procedures.filter isEntry
      if entries.isEmpty then throw (cortexStopMessage e)
      return { errors := (entries.map fun p => (p.name, cortexStopMessage e)).eraseDups.toArray }
  let m := pre.prog
  let entries := m.procedures.filter isEntry
  let mut out : Array Message := #[]
  let mut errors : Array (String × String) := #[]
  let mut failed : Array String := #[]
  let mut stops : Array String := #[]
  let unspecified := hasOpaqueValues m
  for p in entries do
    let (result, trace) : Except StopReason Config × Trace :=
      if p.body.isNone then (.error (.procedureWithoutBody p.name), []) else
      runPrepared pre fuel p.name
    let (result, trace) := if unspecified then stopAtUndecidedAssumption result trace else (result, trace)
    let checks := classify trace
    if let .error e := result then
      unless isStop e do
        let fails := failuresOf checks
        if fails.any (·.2 == JavaPrelude.nullCheckSummary) then
          for (md, summary) in fails do
            match Imperative.getFileRange md with
            | some fr => out := out.push (Message.withRange fr s!"{summary} does not hold")
            | none =>
              match if summary == JavaPrelude.nullCheckSummary then Imperative.getFileRange p.md else none with
              | some fr => out := out.push (Message.withRange fr s!"{summary} does not hold")
              | none => errors := errors.push (p.name, s!"{summary} does not hold, at a check with no source location")
          failed := failed.push p.name
        else
          errors := errors.push (p.name, cortexStopMessage e)
        if let some fr := stopLocation e then
          out := out.push (Message.withRange fr s!"the interpreter fails here: {cortexStopMessage e}")
        continue
    if checks.any (·.2.2 matches .unevaluated) then
      errors := errors.push (p.name, "an assertion could not be evaluated")
    let mut checkFailed := false
    let mut stopped := false
    for (md, summary, outcome) in checks do
      match outcome, Imperative.getFileRange md with
      | .fails, some fr =>
        out := out.push (Message.withRange fr s!"{summary} does not hold")
        checkFailed := true
      | .fails, none => errors := errors.push (p.name, s!"{summary} does not hold, at a check with no source location")
      | .undecided why, some fr =>
        out := out.push
          (Message.withRange fr s!"{summary} is not decided: {cortexStopMessage (.implementationDefined why)}")
        stopped := true
      | .undecided _, none =>
        errors := errors.push (p.name, s!"{summary} is not decided, at a check with no source location")
      | _, _ => pure ()
    if let .error e := result then
      -- A stop is reported where it happened, after the checks that failed before it. A resource limit that nothing
      -- located, such as the fuel running out at a lowering's jump, is the entry's.
      match (stopLocation e).orElse fun _ => if isResourceLimit e then Imperative.getFileRange p.md else none with
      | some fr =>
        out := out.push (Message.withRange fr s!"the run stops here: {cortexStopMessage e}")
        stopped := true
      | none => errors := errors.push (p.name, s!"{cortexStopMessage e}, at a stop with no source location")
    if checkFailed then
      failed := failed.push p.name
    if stopped then
      stops := stops.push p.name
  return { diagnostics := out.toList.eraseDups.toArray, failed, stops, errors := errors.toList.eraseDups.toArray }

def laurelToCortexForRun (program : LaurelProgram)
    (options : LaurelTranslateOptions := {}) (reachableOnly : Bool := true) :
    Except String Cortex.UnorderedProgram := do
  let (resolved, model, _) ← match resolveLaurel options program with
    | .ok r => pure r
    | .error ds => throw s!"Laurel resolution failed: {ds.map (·.message)}"
  let (copied, changed, copyDiags) := copyMutatedInputsLaurel resolved
  if copyDiags.any (·.kind != .warning) then
    throw s!"Laurel to Cortex translation failed: {copyDiags.map (·.message)}"
  let (resolved, model) ← if !changed then pure (resolved, model) else
    let again := resolve copied (some model)
      (realizeCoercion := options.realizeCoercion) (toBool := options.toBool)
      (reservedNames := options.reservedNames) (entryConstrainedGlobals := true)
    if again.errors.any (·.kind != .warning) then
      throw s!"Laurel resolution failed: {again.errors.toList.map (·.message)}"
    pure (again.program, again.model)
  let resolved := Id.run (mapLaurelProgramProceduresM (mapProcedureBodiesM (m := Id) (pure ∘ dropDeadCode)) resolved)
  let (mod?, diags) := FromLaurel.run model resolved options.overflowChecks (uncheck := false) (reachableOnly := reachableOnly)
  let some m := mod?
    | throw s!"Laurel to Cortex translation failed: {diags.map (·.message)}"
  pure m

/-- `laurelToCortexForRun` for a consumer that lowers the program to Core, as `toCortex` gives it
(`laurelCortexForCore`), with a warning for each free postcondition it drops. -/
def laurelToCortexForCore (program : LaurelProgram)
    (options : LaurelTranslateOptions := {}) (reachableOnly : Bool := true) :
    Except String (Cortex.UnorderedProgram × List String) :=
  laurelToCortexForRun program options reachableOnly >>= laurelCortexForCore

/-- Run every `entry` procedure of a Laurel program on the Cortex interpreter,
as `interpretProgram` does. The error is the reason the program could not be
run at all: it does not resolve, Cortex does not accept it, or it has no
`entry` procedure. -/
def interpretEntries (program : LaurelProgram) (fuel : Nat := 10000)
    (options : LaurelTranslateOptions := {}) :
    Except String InterpretOutcome := do
  let m ← laurelToCortexForRun program options
  unless m.procedures.any isEntry do
    throw "no entry point found: mark a procedure with `entry` in the Laurel source, or pass --entry <proc>"
  interpretProgram m fuel

/-- The diagnostics of `interpretEntries`, or, when it has `errors`, one error that
covers them. -/
def interpretLaurel (program : LaurelProgram) (fuel : Nat := 10000) :
    IO (Except String (Array Message)) := do
  match interpretEntries program fuel with
  | .error e => return .error e
  | .ok outcome =>
    if outcome.errors.isEmpty then return .ok outcome.diagnostics
    let errors := outcome.errors.toList.map fun (name, reason) => s!"'{name}': {reason}"
    return .error s!"{String.intercalate "; " errors} (diagnostics: {outcome.diagnostics.toList.map (·.message)})"

/-- The options `verifyLaurel` verifies with: `options`, with Core's path explorer
(`--vcgen symexec`) as the verification condition generator. -/
def laurelVerifyOptions (options : LaurelVerifyOptions) : _root_.Core.VerifyOptions :=
  { options.verifyOptions with vcgen := .symexec .default }

/-- Verify a Laurel program through Cortex: translate every procedure to Cortex, lower the
program to Core and verify the Core program with Core's path explorer, which cuts each loop at
its header using the loop's invariants. The warnings of the translation to Cortex come with the
outcome, also when the outcome is an error, which names the step that rejected the program. -/
def verifyLaurel (program : LaurelProgram) (options : LaurelVerifyOptions) :
    IO (List String × Except String _root_.Core.VCResults) := do
  let (m, warnings) ← match laurelToCortexForCore program options.translateOptions (reachableOnly := false) with
    | .ok r => pure r
    | .error msg => return ([], .error msg)
  let coreProgram ← match toCoreProgram m with
    | .ok c => pure c
    | .error e => return (warnings, .error s!"Cortex lowering failed: {e}")
  IO.FS.withTempDir fun dir => do
    match ← (_root_.Core.verify coreProgram dir (laurelVerifyOptions options)).toBaseIO with
    | .ok r => pure (warnings, .ok r)
    | .error e => pure (warnings, .error s!"Core verification failed: {e}")

/-- The diagnostics of the results of `verifyLaurel`: one for each part of a goal that does not
pass. -/
def verifyLaurelMessages (options : LaurelVerifyOptions) (results : _root_.Core.VCResults) :
    Array Message :=
  let phases := _root_.Core.coreAbstractedPhases (options := laurelVerifyOptions options)
  (results.mergeSameDisplay.toList.flatMap (toMessages · phases)).toArray

/-- Run the `entry` procedures of a wire program on the Cortex interpreter, as
`interpretProgram` does. The error is the reason the wire program is not a
Cortex program. -/
def interpretWire (program : Wire.Program) (fuel : Nat) : Except String InterpretOutcome := do
  let m ← (wireToCortexForRun program).mapError (s!"invalid Cortex program: {·}")
  interpretProgram m fuel

/-- Check a wire program without running it or translating it to Core: translate it to
Cortex, clean it up as `interpretProgram` does and type-check the Cortex program. For a consumer
of the Cortex program, which accepts what the route to Core does not, such as arrays. The error
names the step that rejected the program. -/
def typeCheckWire (program : Wire.Program) : Except String Unit := do
  let m ← (wireToCortexForRun program).mapError (s!"invalid Cortex program: {·}")
  let m ← (Cortex.Cleanup.run m).mapError (s!"Cleanup: {·}")
  match checkProgram m with
  | .ok _ => pure ()
  | .error (.typeError e) => throw s!"Cortex type checking failed: {e}"
  | .error e => throw (cortexStopMessage e)

end

end Cortex
