/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelCompilationPipeline
public import StrataLaurel.Implementation.InferThrows
public import StrataLaurel.Implementation.TypeAliasElim
public import StrataLaurel.Implementation.InferHoleTypes
public import StrataCortex.Implementation.FromLaurel
public import Strata.Languages.Cortex.Pipeline
public import Strata.Languages.Cortex.RenameApiNames
public import Strata.Languages.Cortex.Wire
public import Strata.Languages.Cortex.JavaPrelude

namespace Cortex

open Strata Strata.Laurel

public section

/-- `program` with every hole typed from its context (`inferHoleTypes`), as the Laurel pipeline
types them: the translation to Cortex refuses an expression of no type. A hole that has no
context keeps no type, and its error is not kept: the translation refuses such a hole in a
procedure it translates, and leaves out a procedure that no entry reaches. -/
def typeHoles (program : LaurelProgram) (model : SemanticModel) (errs : List Message) :
    Except (List Message) (LaurelProgram × List Message) :=
  let (typed, ds, _) := inferHoleTypes model (.Unordered program)
  let all := errs ++ ds.filter (·.kind == .warning)
  match typed with
  | .Unordered typed => .ok (typed, all)
  | other =>
    .error [Message.fromString s!"inferHoleTypes returned a {other.kind} program" .strataBug]

/-- Whether a hole of `program`, in a body or a specification, has no type or the type
`Unknown`, which resolution gives a hole it checks against no type. -/
def hasUntypedHole (program : LaurelProgram) : Bool :=
  ((mapLaurelProgramProceduresM (m := StateM Bool) (mapProcedureM fun b => do
    if anyStmtExpr (fun e => match e.val with
        | .Hole _ t => t.all (·.val matches .Unknown)
        | _ => false) b then set true
    pure b) program).run false).2

/-- `program` with the definitions of the Laurel prelude in front of its own. -/
def withCoreDefinitions (program : LaurelProgram) : LaurelProgram :=
  { program with
    staticProcedures := coreDefinitionsForLaurel.staticProcedures ++ program.staticProcedures
    types := coreDefinitionsForLaurel.types ++ program.types }

/-- The first resolution of `program`, which infers its `throws` clauses and gives the program and
model that the translation reads, also when the resolution reports errors. -/
def firstResolution (options : LaurelTranslateOptions) (program : LaurelProgram) :=
  resolveWithInferredThrows program
    (realizeCoercion := options.realizeCoercion) (toBool := options.toBool)
    (reservedNames := options.reservedNames) (entryConstrainedGlobals := true)

def resolveLaurel (options : LaurelTranslateOptions) (program : LaurelProgram) :
    Except (List Message) (LaurelProgram × SemanticModel × List Message) := do
  let dollar := validateNoDollarNames program
  if dollar.any (·.kind != .warning) then throw dollar
  let program := withCoreDefinitions program
  -- `program` resolved, after a resolution to `model?` if any, with the messages `errs` and
  -- those of the resolution. The first resolution infers the `throws` clauses, which a later one
  -- keeps; a later one carries `model?`, whose `nextId` is above every id the program carries.
  let resolveFrom (model? : Option SemanticModel) (errs : List Message) (program : LaurelProgram) :
      Except (List Message) (LaurelProgram × SemanticModel × List Message) :=
    -- An entry procedure may use a global of a constrained type here. The Laurel pipeline
    -- enforces such a global's constraint through contracts on the procedures that take it
    -- as a hidden parameter, and an entry procedure takes none, so it refuses that use.
    -- `LowerCTE` instead checks the constraint in the body: where the global is
    -- initialized, at each assignment and around each call, which an entry procedure has.
    let result := match model? with
      | none => firstResolution options program
      | some model => resolve program (some model)
          (realizeCoercion := options.realizeCoercion) (toBool := options.toBool)
          (reservedNames := options.reservedNames) (entryConstrainedGlobals := true)
    let new := result.errors.toList
    let all := errs ++ new.filter (!errs.contains ·)
    if new.any (·.kind != .warning) then .error all else .ok (result.program, result.model, all)
  let (program, model, errs) ← resolveFrom none [] program
  -- The translation to Cortex types expressions with the type translation of the Laurel
  -- pipeline, which does not unfold type aliases, so they are eliminated, as the Laurel
  -- pipeline does: after a resolution, which checks their declarations and gives each type
  -- parameter its own type variable, and before another.
  let (program, model, errs) ← if (buildAliasMap program.types).isEmpty then pure (program, model, errs)
    else resolveFrom model errs (typeAliasElim model program)
  let (program, model, errs) ← if !programTouchesStack program then pure (program, model, errs) else
    let (eliminated, stackDiags) := eliminateStack program (exprReadsHeap model.objectTypes model.heapReaders)
      (some model.heapWriters)
    if !stackDiags.isEmpty then throw (errs ++ stackDiags)
    resolveFrom model errs eliminated
  -- Resolution types a hole where its context is checked; `inferHoleTypes` types the others,
  -- at types that a resolution then resolves.
  if !hasUntypedHole program then return (program, model, errs)
  let (typed, errs) ← typeHoles program model errs
  resolveFrom model errs typed

/-- The Cortex program of a Laurel program as the routes to Core lower it: without the free
postconditions that keep a time binder (`EntryReads.dropFreeTimed`), as the route to Core refuses
time binders in contracts, and with its names that are names of the heap API renamed
(`renameApiNames`), or refused when they cannot be. With a warning naming each dropped
postcondition, which a call no longer assumes. -/
def laurelCortexForCore (m : UnorderedProgram) :
    Except String (UnorderedProgram × List String) := do
  let warnings := (EntryReads.droppedFreeTimed m).map fun (p, l) =>
    s!"procedure {p}: the free postcondition {l} reads an earlier state that the route to Core \
      does not lower, and is dropped; a call no longer assumes it"
  return (← renameApiNames (EntryReads.dropFreeTimed m), warnings)

/-- Translate a Laurel program to Cortex. There is no Cortex program when the
Laurel program does not resolve or Cortex does not accept it; the messages say
why. The program is the one the routes to Core lower (`laurelCortexForCore`), with a warning
for each free postcondition it drops. -/
def toCortex (options : LaurelTranslateOptions) (program : LaurelProgram) :
    Option UnorderedProgram × List Message :=
  match resolveLaurel options program with
  | .error ds => (none, ds)
  | .ok (resolved, model, ds) =>
    match FromLaurel.run model resolved options.overflowChecks with
    | (none, d) =>
      let all := ds ++ d
      (none, if all.isEmpty then [Message.fromString "Laurel to Cortex translation failed" MessageKind.strataBug] else all)
    | (some m, d) => match laurelCortexForCore m with
      | .ok (r, ws) => (some r, ds ++ d ++ ws.map (Message.fromString · MessageKind.warning))
      | .error e => (none, ds ++ d ++ [Message.fromString e MessageKind.userError])

/-- The diagnostics that Cortex gives for a Laurel program: those of the translation to Cortex
(`FromLaurel.run`), and the error of the type checker (`TypeCheck.run .source`) when the translation
yields a program. The translation is given the program that Laurel's resolution produces, also
when that resolution reports errors, and translates every procedure. -/
def checkLaurel (options : LaurelTranslateOptions) (program : LaurelProgram) : List Message :=
  let (resolved, model) := match resolveLaurel options program with
    | .ok (resolved, model, _) => (resolved, model)
    | .error _ =>
      let result := firstResolution options (withCoreDefinitions program)
      (result.program, result.model)
  match FromLaurel.run model resolved options.overflowChecks (reachableOnly := false) with
  | (none, ds) => ds
  | (some m, ds) =>
    match TypeCheck.run .source m with
    | .ok _ => ds
    | .error e => ds ++ [Message.fromString e MessageKind.userError]

/-- Translate a Laurel program to Core through Cortex, choosing `route` for references and the
heap (`monolithic` by default). Procedure bodies are
Core CFG bodies, which Core can type-check, print and run
(`Core.Program.interpretEntriesEval`). The verifier (`Core.verify`) accepts CFG bodies only
under `--vcgen symexec`. -/
def translate (options : LaurelTranslateOptions) (program : LaurelProgram)
    (route : HeapRoute := .monolithic) :
    Option Core.Program × List Message :=
  if options.passes.isSome then
    (none, [Message.fromString "--phases and --skip-phases select Laurel phases, which the Cortex pipeline does not run"
      MessageKind.userError])
  else
  match toCortex options program with
  | (none, ds) => (none, ds)
  | (some m, ds) =>
    match toCoreProgram m (route := route) with
    | .ok core => (some core, ds)
    | .error e => (none, ds ++ [Message.fromString s!"Cortex lowering failed: {e}" MessageKind.strataBug])

/-- The initializers that a `new` of the class `c` gets in a program of a Java front end: each
field whose type is neither a reference type nor a constrained type, and has a default value
(`defaultOf`), gets it, as the JVM gives it (`0`, `false`, `Null()` for a `NullableRef`). A field
of a class type holds an arbitrary object, as Cortex's `new` gives it, and so does a field of a
constrained type, whose constraint the default may break, even over a class type. -/
def javaDefaultInits (prog : UnorderedProgram) (c : TypeName) : List (FieldRef × Expr) :=
  (objectFields prog (tcon c)).filterMap fun (r, t) =>
    if (Lambda.LTy.toMonoType? t).any (isRefElem prog) ||
        (conTyName? t).any (fun n => prog.constrained.any (·.name == n)) then none
    else (defaultOf prog t).toOption.map (r, ·)

/-- The program with each `new` without initializers given `javaDefaultInits`. It stands in for
the Java front end, which is to emit these initializers itself. -/
def withJavaDefaults (prog : UnorderedProgram) : UnorderedProgram :=
  prog.mapProcedures fun p => { p with body := p.body.map (mapBody (fun
    | .new x c [] md => [.new x c (javaDefaultInits prog c) md]
    | c => [c]) id) }

/-- The Cortex program that a wire program describes, with the preludes it names. A program
whose preludes include `java` comes from a Java front end, which relies on the JVM's default
field values: each of its `new`s initializes the fields that have one (`withJavaDefaults`).
Every operator and binder that the wire program leaves without a type annotation is annotated
as the type checker annotates it (`TypeCheck.annotateOps`). The interpreter runs it under the
program's own names, as `laurelToCortexForRun` gives a Laurel program. -/
def wireToCortexForRun (program : Wire.Program) : Except String UnorderedProgram := do
  let m ← program.toCortexWithPreludes
  return TypeCheck.annotateOps (if program.preludes.contains "java" then withJavaDefaults m else m)

/-- The Cortex program that the routes to Core lower from a wire program: `wireToCortexForRun`
with its names that are names of the heap API renamed (`renameApiNames`), since every route to
Core refuses them. -/
def wireToCortex (program : Wire.Program) : Except String UnorderedProgram :=
  wireToCortexForRun program >>= renameApiNames

/-- Check a wire program without running it: translate it to Cortex, lower it
to Core and type-check the Core program. The error names the step that
rejected the program. -/
def checkWire (program : Wire.Program) : Except String Unit := do
  let m ← (wireToCortex program).mapError (s!"invalid Cortex program: {·}")
  let core ← (toCoreProgram m).mapError (s!"Cortex lowering failed: {·}")
  match _root_.Core.typeCheck .quiet core with
  | .ok _ => pure ()
  | .error e => throw s!"Core type checking failed: {e}"

/-- `options` with the verification condition generator the verification of a wire program
uses: Core's path explorer (`--vcgen symexec`), in the merge mode `options` names, or the
default one. -/
def wireVerifyOptions (options : _root_.Core.VerifyOptions) : _root_.Core.VerifyOptions :=
  { options with vcgen := match options.vcgen with
    | .symexec mode => .symexec mode
    | _ => .symexec .default }

/-- The options to verify the Core program of the route `route` with: `wireVerifyOptions`, and on
the route over the heap API also Core's heap API (`heapApiVerifyOptions`), as its Core program is a
client of it. -/
def wireRouteVerifyOptions (route : HeapRoute) (options : _root_.Core.VerifyOptions) :
    _root_.Core.VerifyOptions :=
  if route matches .heapApi then heapApiVerifyOptions (wireVerifyOptions options)
  else wireVerifyOptions options

/-- Verify a wire program: translate it to Cortex, lower it to Core with the heap encoding
`route`, and verify the Core program with Core's path explorer (`wireRouteVerifyOptions`), which cuts
each loop at its header using the loop's invariants. Each procedure with a body is verified on its
own, and a call is known by the callee's contract. The result is the outcome of each goal; the
error names the step that rejected the program. -/
def verifyWireProgram (program : Wire.Program) (options : _root_.Core.VerifyOptions)
    (route : HeapRoute := .monolithic) : IO (Except String _root_.Core.VCResults) := do
  let m ← match wireToCortex program with
    | .ok m => pure m
    | .error e => return .error s!"invalid Cortex program: {e}"
  let core ← match toCoreProgram m (route := route) with
    | .ok c => pure c
    | .error e => return .error s!"Cortex lowering failed: {e}"
  IO.FS.withTempDir fun dir => do
    match ← (_root_.Core.verify core dir (wireRouteVerifyOptions route options)).toBaseIO with
    | .ok r => pure (.ok r)
    | .error e => pure (.error s!"Core verification failed: {e}")

end

end Cortex
