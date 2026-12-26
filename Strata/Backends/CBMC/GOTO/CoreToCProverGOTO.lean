/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.GOTO.CoreToCProverGOTO
import Strata.Backends.CBMC.GOTO.DefaultSymbols
import Strata.Backends.CBMC.GOTO.LowerStringAssigns
import Strata.Backends.CBMC.GOTO.HoistFnApps
import Strata.Languages.Core.DDMTransform.Translate
import Strata.Languages.Core.ProgramType
import Strata.Util.Json

public section

open Std (ToFormat Format format)

/-
Emit the `CProverGOTO.Context` produced by the Core→GOTO translation
(`Strata.Languages.GOTO.CoreToCProverGOTO`) as CBMC-compatible JSON files that
contain all the necessary information to construct a GOTO binary.

Also see `mkGotoBin.sh`, where we use CBMC's `symtab2gb` to construct and
model-check a Strata-generated GOTO binary.
-/

-------------------------------------------------------------------------------

namespace CoreToGOTO

structure CProverGOTO.Json where
  symtab : Lean.Json := .null
  goto   : Lean.Json := .null

open Strata in
open StrataDDM in
def CProverGOTO.Context.toJson (programName : String) (ctx : CProverGOTO.Context) :
  Except String CProverGOTO.Json := do
  -- CBMC 6.11.0 aborts on some string assignments (see `LowerStringAssigns`).
  let ctx := ctx.lowerStringAssigns programName
  let fn_symbol : Map String CProverGOTO.CBMCSymbol :=
    [CProverGOTO.createFunctionSymbol programName ctx.formals ctx.ret ctx.contracts]
  let formals : Map String CProverGOTO.CBMCSymbol :=
    ctx.formals.map (fun (name, ty) =>
        CProverGOTO.createGOTOSymbol programName name (CProverGOTO.mkFormalSymbol programName name)
          (isParameter := true) (isStateVar := true) (ty := some ty))
  let locals : Map String CProverGOTO.CBMCSymbol :=
    ctx.locals.map (fun name =>
        CProverGOTO.createGOTOSymbol programName name (CProverGOTO.mkLocalSymbol programName name)
          (isParameter := false) (isStateVar := false) (ty := ctx.localTypes.get? name))
  let fnAppSymbols : Map String CProverGOTO.CBMCSymbol :=
    (CProverGOTO.collectFnApps ctx.program).map CProverGOTO.createFnAppSymbol
  let knownSymbols := fn_symbol ++ formals ++ locals ++ fnAppSymbols
  let knownNames := knownSymbols.map (·.1)
  let extraSymbols : Map String CProverGOTO.CBMCSymbol :=
    (CProverGOTO.collectSymbolRefs ctx.program).filter (fun info => !knownNames.contains info.name)
      |>.map fun info =>
        CProverGOTO.createGOTOSymbol programName info.name info.name
          (isParameter := false) (isStateVar := false) (ty := some info.type)
  let symbols := Lean.toJson (knownSymbols ++ extraSymbols)
  let goto_functions ← CProverGOTO.programsToJson [(programName, ctx.program)]
  return { symtab := symbols, goto := goto_functions }

/-- The warning for the uninterpreted string operators `ops` that an emitted
program applies, or `none` when there are none. -/
def uninterpretedWarning (ops : List String) : Option String :=
  if ops.isEmpty then none else
    let (verb, emitted, noun, pronoun) := if ops.length == 1 then
      ("has", "is", "an uninterpreted function", "it")
    else
      ("have", "are", "uninterpreted functions", "them")
    some s!"warning: {", ".intercalate ops} {verb} no CBMC 6.11 built-in and {emitted} emitted \
      as {noun}, so an assertion over {pronoun} can fail spuriously"

/-- The warning to print for a GOTO program whose functions apply the Core
string operators in `Imperative.cbmcUninterpretedStringOps`, or `none`. -/
def uninterpretedStringOpsWarning (programs : List CProverGOTO.Program) : Option String :=
  uninterpretedWarning ((programs.flatMap fun p => (CProverGOTO.collectFnApps p).map (·.name))
    |>.filter Imperative.cbmcUninterpretedStringOps.contains |>.eraseDups)

/-- The error for the first of `covers`, the `cover` commands of a procedure,
when `applied`, the names of the functions that the GOTO emitted for the
procedure applies anywhere (its body, its contracts and the bodies of the
functions and procedures it calls), contains a string operator in
`Imperative.cbmcUninterpretedStringOps`; `none` otherwise. The operator may
decide a cover's condition or its reachability through assignments, assumptions
or function results, so a witness CBMC reports for any cover of the procedure
may not exist. -/
def uninterpretedCoverError? (covers applied : List String) : Option String := do
  let cover ← covers.head?
  let ops := applied.filter Imperative.cbmcUninterpretedStringOps.contains |>.eraseDups
  if ops.isEmpty then none else
  some s!"{cover}: the procedure applies {", ".intercalate ops}, which CBMC 6.11 does \
    not interpret, so a witness CBMC reports for this cover may not exist"

private def functionCallCallee? (j : Lean.Json) : Option String :=
  match j.getObjValD "instructionId", (j.getObjValD "code").getObjValD "sub" with
  | .str "FUNCTION_CALL", .arr operands =>
    match operands.toList.drop 1 with
    | callee :: _ =>
      match callee.getObjValD "id",
          ((callee.getObjValD "namedSub").getObjValD "identifier").getObjValD "id" with
      | .str "symbol", .str name => some name
      | _, _ => none
    | _ => none
  | _, _ => none

/-- The callee names of `FUNCTION_CALL` instructions in serialized GOTO JSON. -/
private partial def jsonFunctionCallNames (j : Lean.Json) : List String :=
  let here := (functionCallCallee? j).toList
  let children := match j with
    | .obj fields => fields.toList.flatMap fun (_, value) => jsonFunctionCallNames value
    | .arr values => values.toList.flatMap jsonFunctionCallNames
    | _ => []
  here ++ children

private def directAppliedNames (json : CProverGOTO.Json) : List String :=
  CProverGOTO.jsonFnAppNames json.symtab ++
    CProverGOTO.jsonFnAppNames json.goto ++ jsonFunctionCallNames json.goto

/-- The names applied by `json`, the emitted JSON of one procedure, and,
transitively, by the bodies of the functions and procedures it reaches;
`appliedByName` maps each emitted body to the names its own JSON applies. -/
private def reachedAppliedNames (appliedByName : Std.HashMap String (List String))
    (json : CProverGOTO.Json) : List String := Id.run do
  let mut reached := directAppliedNames json
  let mut seen : Std.HashSet String := {}
  let mut queue := reached
  -- Each body is expanded at most once, so `appliedByName.size + 1` rounds suffice.
  for _ in [0:appliedByName.size + 1] do
    let pending :=
      (queue.filter fun n => !seen.contains n && appliedByName.contains n).eraseDups
    if pending.isEmpty then break
    queue := []
    for n in pending do
      seen := seen.insert n
      let more := appliedByName.getD n []
      reached := reached ++ more
      queue := queue ++ more
  return reached

private def appliedNamesByBody
    (procs : List (String × List String × CProverGOTO.Json))
    (funcs : List (String × CProverGOTO.Json)) : Std.HashMap String (List String) :=
  let bodies := (procs.map fun (name, _, json) => (name, json)) ++ funcs
  bodies.foldl (init := {}) fun m (name, json) =>
    m.insert name (directAppliedNames json)

/-- The checks of `uninterpretedStringOpsWarning` and
`uninterpretedCoverError?` for output that emits several procedures and
functions as separate GOTO functions. `procs` holds each procedure's name,
`cover` commands and emitted JSON, and `funcs` each function's name and emitted
JSON. Each procedure reaches the names its JSON applies and, transitively, the
names applied by the bodies of the functions and procedures it calls.

Returns the warnings for every relevant string operator that some procedure
reaches, or `none`, and the cover error of the first procedure whose covers
`uninterpretedCoverError?` rejects against what that procedure and every caller
that can reach it apply, or `none`. A procedure without covers is never rejected.
Caller context matters because an uninterpreted operation may determine a
covered callee's argument or reachability. Unrelated procedures remain separate. -/
def uninterpretedStringOpsPerProc
    (procs : List (String × List String × CProverGOTO.Json))
    (funcs : List (String × CProverGOTO.Json)) : Option String × Option String :=
  let appliedByName := appliedNamesByBody procs funcs
  let reached := procs.map fun (name, covers, json) =>
    (name, covers, reachedAppliedNames appliedByName json)
  let allReached := reached.flatMap fun (_, _, names) => names
  let ops := allReached.filter Imperative.cbmcUninterpretedStringOps.contains |>.eraseDups
  let warning := uninterpretedWarning ops
  let coverError := reached.findSome? fun (name, covers, names) =>
    let callerContext := reached.foldl (init := names) fun acc (caller, _, callerNames) =>
      if caller == name || callerNames.contains name then acc ++ callerNames else acc
    uninterpretedCoverError? covers callerContext
  (warning, coverError)

inductive CbmcTranslationFailure where
  /-- Malformed or ill-typed source that the caller can correct. -/
  | inputError (message : String)
  /-- An input construct the CBMC route intentionally does not support. -/
  | knownLimitation (message : String)
  /-- A translation or serialization failure that indicates a tool bug. -/
  | internalError (message : String)
  deriving Repr, Inhabited

/-- Whether a direct-route error is exactly the refusal `transformToGoto`
reports for a rejected operation in the procedure's commands
(`directCbmcRejection?`). -/
private def directErrorMatchesKnownRejection (program : Core.Program)
    (error : Std.Format) : Bool :=
  program.decls.any fun declaration =>
    match declaration.getProc? with
    | some procedure =>
      let cmds := procedure.body.getStructuredOrEmpty.toOption.bind fun statements =>
        statements.mapM fun
          | .cmd (.cmd c) => some c
          | _ => none
      match cmds.bind directCbmcRejection? with
      | some refusal => toString refusal == toString error
      | none => false
    | none => false

/-- Whether a direct-route type error is exactly the failure from one
of the procedure types that the route translates. -/
def directTypeErrorMatchesKnownRejection (program : Core.Program)
    (error : Std.Format) : Bool :=
  program.decls.any fun declaration =>
    match declaration.getProc? with
    | some procedure =>
      let types := procedure.header.inputs.values ++ procedure.header.outputs.values ++
        Core.bodyCollect Lambda.gotoExprTypes ([·]) procedure.body
      let prefixes := "" :: coreStatementGotoSourcePrefixes none procedure.body.statements
      Lambda.gotoTypeErrorMatches types prefixes error
    | none => false

/-- Whether `error` names a route limitation `transformToGoto` reports before
expression translation. -/
private def directErrorIsKnownRouteLimitation (error : Std.Format) : Bool :=
  (toString error).startsWith "[transformToGoto]"

private def classifyTransformFailure (program : Core.Program)
    (error : Std.Format) : CbmcTranslationFailure :=
  let rawMessage := toString error
  let message := s!"GOTO translation error: {rawMessage}"
  if directErrorIsKnownRouteLimitation error ||
      directErrorMatchesKnownRejection program error ||
      directTypeErrorMatchesKnownRejection program error then
    .knownLimitation message
  else
    .internalError message

open Strata in
open StrataDDM in
def getGotoJsonResult (programName : String) (env : Program) :
    IO (Except CbmcTranslationFailure CProverGOTO.Json) := do
  let (program, errors) := TransM.run Inhabited.default (translateProgram env)
  unless errors.isEmpty do
    return .error (.inputError s!"DDM Transform Error: {repr errors}")
  match CoreToGOTO.transformToGoto program with
  | .error e =>
    match Core.Program.typeCheck Core.initTyContext Lambda.TEnv.default program with
    | .error dm =>
      return .error (.inputError s!"GOTO translation error: {dm.format none}")
    | .ok (typedProgram, _) =>
      return .error (classifyTransformFailure typedProgram e)
  | .ok ctx =>
    if let some e := uninterpretedCoverError? ctx.covers
        ((CProverGOTO.collectFnApps ctx.program).map (·.name)) then
      return .error (.knownLimitation s!"GOTO translation error: {e}")
    if let some w := uninterpretedStringOpsWarning [ctx.program] then IO.eprintln w
    match CProverGOTO.Context.toJson programName ctx with
    | .error e => return .error (.internalError e)
    | .ok json => return .ok json

/-- Compatibility wrapper for API callers that do not inspect CLI failure
classification. Command entry points use `getGotoJsonResult` directly. -/
def getGotoJson (programName : String) (env : StrataDDM.Program) : IO CProverGOTO.Json := do
  match ← getGotoJsonResult programName env with
  | .ok json => return json
  | .error (.inputError message) | .error (.knownLimitation message)
  | .error (.internalError message) =>
    throw (IO.userError message)

open Strata in
open StrataDDM in
def writeToGotoJsonResult (programName symTabFileName gotoFileName : String) (env : Program) :
    IO (Except CbmcTranslationFailure Unit) := do
  match ← getGotoJsonResult programName env with
  | .error e => return .error e
  | .ok json =>
    let symtabObj := match json.symtab with | .obj m => m | _ => .empty
    let symtab := CProverGOTO.wrapSymtab symtabObj (moduleName := programName)
    writeJsonFile symTabFileName symtab
    writeJsonFile gotoFileName json.goto
    return .ok ()

/-- Compatibility wrapper for callers that use translation failures as
`IO.Error`. CLI commands use `writeToGotoJsonResult` to preserve exit codes. -/
def writeToGotoJson (programName symTabFileName gotoFileName : String)
    (env : StrataDDM.Program) : IO Unit := do
  match ← writeToGotoJsonResult programName symTabFileName gotoFileName env with
  | .ok () => pure ()
  | .error (.inputError message) | .error (.knownLimitation message)
  | .error (.internalError message) =>
    throw (IO.userError message)

end CoreToGOTO

-------------------------------------------------------------------------------
