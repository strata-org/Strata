/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelCompilationPipeline
public import StrataLaurel.Implementation.RestructureGotos
public import StrataLaurel.Implementation.CopyMutatedInputs
public import StrataCortex.Implementation.Pipeline
public import Strata.Languages.Cortex.Interpreter
public import Strata.Languages.Cortex.DirectInterpreter
public import Strata.Languages.Cortex.LowerCTE
public import Strata.Languages.Cortex.Cleanup
public import Strata.Languages.Cortex.LowerDispatch
public import Strata.Languages.Cortex.LowerGlobals
public import Strata.Languages.Cortex.FieldCasts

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
  | .exceptionsUnsupported => "exceptions are not supported"
  | .inoutArgumentMismatch n => s!"call of {n}: an inout argument is not the variable its result is assigned to"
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
cleanup passes and the lowerings of `Cortex.Interp.lower`, giving
each procedure and each call `fuel` steps. With `cleanup := false` the cleanup
passes are skipped, for comparing the two runs. The error is the reason a pass
rejected the program. -/
def interpretProgram (m : Cortex.UnorderedProgram) (fuel : Nat) (cleanup : Bool := true) :
    Except String InterpretOutcome := do
  let m ← if cleanup then (Cortex.Cleanup.run m).mapError (s!"Cleanup: {·}") else pure m
  let entries := m.procedures.filter isEntry
  let prepared ← match prepare m with
    | .ok m => pure (some m)
    | .error (.lowering e) => throw s!"lowering: {e}"
    | .error _ => pure none
  let mut out : Array Message := #[]
  let mut errors : Array (String × String) := #[]
  let mut failed : Array String := #[]
  let mut stops : Array String := #[]
  let unspecified := prepared.any hasOpaqueValues
  for p in entries do
    let (result, trace) : Except StopReason Config × Trace :=
      if p.body.isNone then (.error (.procedureWithoutBody p.name), []) else
      match prepared with
      | some m => runPreparedTraced m fuel p.name
      | none => match runEntry m fuel p with
        | .ok r => (.ok r.final, r.trace)
        | .error e => (.error e, [])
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

def directStopMessage : DirectInterp.StopReason → String
  | .fuelExhausted => "out of fuel"
  | .noChoice => "no value to choose"
  | .missingBlock l => s!"missing block {l}"
  | .expressionDidNotEvaluate => "an expression did not evaluate"
  | .expressionWasNotBoolean => "a branch condition was not a Boolean"
  | .unknownProcedure n => s!"unknown procedure {n}"
  | .procedureWithoutBody n => s!"entry procedure {n} has no body"
  | .unknownComposite n => s!"unknown composite {n}"
  | .unknownField f => s!"unknown field {f.owner}.{f.field}"
  | .notAReference => "not a reference"
  | .unsupportedLocation => "a field or element location reached the interpreter"
  | .danglingReference => "dangling reference"
  | .missingObjectField f => s!"object has no field {f.owner}.{f.field}"
  | .illTypedValue => "ill-typed value"
  | .notAValue => "not a value"
  | .undefinedVariable => "undefined variable"
  | .variableAlreadyDefined => "variable already defined"
  | .variableNotDefined => "variable not defined"
  | .arityMismatch => "arity mismatch"
  | .aliasedResults => "aliased call results"
  | .exceptionWithoutType => "thrown value has no runtime type"
  | .calleeDidNotTerminate n => s!"callee {n} did not terminate"
  | .invalidDatatypes msg => s!"invalid datatypes: {msg}"
  | .notAnArray => "not an array"
  | .negativeArrayLength n => s!"array length {n} is negative"
  | .arrayLengthOverLimit n limit => s!"array length {n} is over the interpreter's limit of {limit}"
  | .indexOutOfRange i n => s!"index {i} is out of range for an array of length {n}"
  | .elementTypeMismatch t a =>
    s!"array type {Std.format a} is not a subtype of (Array {Std.format (t : Lambda.LTy)})"
  | .elementNotAReference a => s!"the elements of array type {Std.format a} are not references"
  | .unsupported what => s!"`{what}` is not supported"
  | .at _ r => directStopMessage r

/-- Where a run of the direct interpreter stopped (`DirectInterp.StopReason.locate`), when that has a source
location. -/
def directStopLocation : DirectInterp.StopReason → Option Strata.FileRange
  | .at md _ => Imperative.getFileRange md
  | _ => none

/-- Run every `entry` procedure of `m` on the direct Cortex interpreter (`Cortex.DirectInterp`),
after the cleanup, LowerDispatch, LowerGlobals, the split of a `new` with initializers into its
allocation and its field writes (`splitNews`), FieldCasts, the witness writes of constrained
fields (`withWitnessWrites`) and LowerCTE: a debugging aid, to compare with `interpretProgram`.
The route differs from `interpretProgram`'s: `LowerGlobals` runs before `FieldCasts`, LowerCTE
is `runWith true` instead of `runTests`, there is no `noObjectPass` (the direct interpreter has
its own value for no object), and no shared pass runs beyond the cleanup and LowerDispatch. The
run takes the names of the globals before LowerGlobals, so that a call that raises gives the
caller back the callee's global writes (`DirectInterp.callProc`). -/
def interpretProgramDirect (m : Cortex.UnorderedProgram) (fuel : Nat) (cleanup : Bool := true) :
    Except String InterpretOutcome := do
  let m ← if cleanup then (Cortex.Cleanup.run m).mapError (s!"Cleanup: {·}") else pure m
  let lowered := m.globals.map Prod.fst
  let m ← (Cortex.LowerDispatch.run m >>= Cortex.LowerGlobals.run >>= Cortex.splitNews
    >>= Cortex.FieldCasts.run
    >>= (pure <| Cortex.withWitnessWrites ·) >>= Cortex.LowerCTE.runWith true).mapError
    (s!"lowering: {·}")
  let mut out : Array Message := #[]
  let mut errors : Array (String × String) := #[]
  for p in m.procedures do
    unless DirectInterp.isEntry p do continue
    match DirectInterp.runEntry m lowered fuel p with
    | .error e =>
      errors := errors.push (p.name, directStopMessage e)
      -- An interpreter error is also reported where it happened, when that has a source range.
      if let some fr := directStopLocation e then
        out := out.push (Message.withRange fr s!"the interpreter fails here: {directStopMessage e}")
    | .ok (final, trace) =>
      if DirectInterp.unevaluated trace > 0 then
        errors := errors.push (p.name, "an assertion could not be evaluated")
      let escaped := match final with
        | .raised ρ v md =>
          let fallback := match dynType ρ.heap v with
            | some ty => s!"uncaught exception '{Std.format ty}' is not thrown"
            | none => "uncaught exception is not thrown"
          [(md, ((md : Cortex.MD).getPropertySummary).getD fallback)]
        | _ => []
      -- A failure without a source range cannot be reported where it is, and dropping it would end the run as a pass:
      -- it ends the entry as an error.
      for (md, summary) in DirectInterp.failures trace ++ escaped do
        match Imperative.getFileRange md with
        | some fr => out := out.push (Message.withRange fr s!"{summary} does not hold")
        | none => errors := errors.push (p.name, s!"{summary} does not hold, at a check with no source location")
  return { diagnostics := out.toList.eraseDups.toArray, errors := errors.toList.eraseDups.toArray }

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
  let (resolved, st) :=
    (mapLaurelProgramProceduresM (mapProcedureBodiesM RestructureGotos.structureBody) resolved).run {}
  if st.diags.any (·.kind != .warning) then
    throw s!"Laurel to Cortex translation failed: {st.diags.map (·.message)}"
  let (mod?, diags) := FromLaurel.run model resolved options.overflowChecks (uncheck := false) (reachableOnly := reachableOnly)
  let some m := mod?
    | throw s!"Laurel to Cortex translation failed: {diags.map (·.message)}"
  pure m

/-- `laurelToCortexForRun` for a consumer that lowers the program to Core: with its names that are
names of the heap API renamed (`renameApiNames`), as `toCortex` renames them, since every route to
Core refuses them. -/
def laurelToCortexForCore (program : LaurelProgram)
    (options : LaurelTranslateOptions := {}) (reachableOnly : Bool := true) :
    Except String Cortex.UnorderedProgram :=
  laurelToCortexForRun program options reachableOnly >>= renameApiNames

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

/-- Run the `entry` procedures of a wire program on the Cortex interpreter, as
`interpretProgram` does. The error is the reason the wire program is not a
Cortex program. -/
def interpretWire (program : Wire.Program) (fuel : Nat) : Except String InterpretOutcome := do
  let m ← (wireToCortexForRun program).mapError (s!"invalid Cortex program: {·}")
  interpretProgram m fuel

/-- Check a wire program without running it or translating it to Core: translate it to
Cortex, lower it as `interpretProgram` does and type-check the Cortex program. For a consumer
of the Cortex program, which accepts what the route to Core does not, such as arrays. The error
names the step that rejected the program. -/
def typeCheckWire (program : Wire.Program) : Except String Unit := do
  let m ← (wireToCortexForRun program).mapError (s!"invalid Cortex program: {·}")
  let m ← (Cortex.Cleanup.run m).mapError (s!"Cleanup: {·}")
  match prepare m with
  | .ok _ => pure ()
  | .error (.lowering e) => throw s!"lowering: {e}"
  | .error (.typeError e) => throw s!"Cortex type checking failed: {e}"
  | .error e => throw (cortexStopMessage e)

end

end Cortex
