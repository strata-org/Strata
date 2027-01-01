/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages
public meta import StrataDDM.Integration.Lean.HashCommands
public import StrataDDM.Elab
public import StrataDDM.BuiltinDialects.Init
public import StrataLaurel.Implementation.Grammar.LaurelGrammar
public import StrataLaurel.Implementation.Grammar.ConcreteToAbstractTreeTranslator
public import StrataLaurel.Implementation.Resolution
public import StrataLaurel.Implementation.EliminateValueInReturns
public import StrataLaurel.Implementation.GlobalParameterization
public import StrataLaurel.Implementation.CoreDefinitionsForLaurel
public import StrataLaurel.Implementation.LaurelCompilationPipeline
public import StrataCortex.Implementation.Interpret
public import StrataLaurel.Implementation.InferThrows
public import StrataLaurel.Implementation
public import Strata.Languages.Core.ProgramEval
public import Strata.Languages.Core.Verifier
public import StrataLaurel.Implementation.Interpreter
public import Strata.Languages.Core.ProgramEvalM

open Strata
open Strata.Laurel
open StrataDDM (SourcedProgram)

namespace Strata.Laurel

public section

def Program.laurelProgram! : Program → LaurelProgram
  | .Unordered p => p
  | program => panic! s!"expected an unordered Laurel program, got a {program.kind} program"

end

end Strata.Laurel

namespace StrataTest.Util

/-- Translate a `StrataDDM.Program` (typically produced by `#strata`) to a Laurel
    `LaurelProgram`. Used by tests that need to plug in a custom post-translation
    pipeline stage; throws if translation fails. -/
public def translateLaurel (program : StrataDDM.Program) : IO Laurel.LaurelProgram := do
  match Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProgram program) with
  | .error e => throw (IO.userError s!"Translation errors: {e}")
  | .ok laurelProgram => pure laurelProgram

/-- Prepend Laurel's built-in definitions to a program, exactly as the real
    pipeline does (`runLaurelPasses`).

    Operators are calls to the `$`-prefixed wrapper procedures declared in
    `CoreDefinitionsForLaurel` (`$add`, `$eq`, `$lt`, …), so a test that resolves
    a snippet without these would see every `+`, `==`, `<`, … as an undefined
    name — and any pass keying off the callee's declaration (e.g.
    `InferHoleTypes` reading its parameter types to type a hole operand) would
    silently get nothing. Any test driving `resolve` on a bare snippet needs
    this. -/
public def withBuiltins (program : Laurel.LaurelProgram) : Laurel.LaurelProgram :=
  { program with
    staticProcedures :=
      Laurel.coreDefinitionsForLaurel.staticProcedures ++ program.staticProcedures,
    types := Laurel.coreDefinitionsForLaurel.types ++ program.types }

/-- Drop the always-on prelude declarations from a program, by name, keeping
    everything the snippet declared plus anything a pass injected (e.g. the
    `Result` datatype `EliminateExceptions` adds). Used so an idiomaticity golden
    shows only what the program and the pass contribute, not the ~hundred prelude
    operator wrappers `withBuiltins` prepended. Filtering by NAME rather than by
    `isExternal`, because the operator wrappers (`$add`, `$implies`, …) are
    transparent procedures, not externals. -/
def dropPrelude (program : Laurel.LaurelProgram) : Laurel.LaurelProgram :=
  let preludeProcNames := Laurel.coreDefinitionsForLaurel.staticProcedures.map (·.name.text)
  let preludeTypeNames := Laurel.coreDefinitionsForLaurel.types.map (·.name.text)
  { program with
    staticProcedures := program.staticProcedures.filter (!preludeProcNames.contains ·.name.text),
    types := program.types.filter (!preludeTypeNames.contains ·.name.text) }

/-- Right-trim each line of a rendered declaration: the pretty-printer emits e.g.
    `return ` with a trailing space, which would trip the repo's
    trailing-whitespace lint. Blank lines are KEPT — an empty block body renders
    as `{` then a blank line then `}`, and dropping it would corrupt the body. -/
private def trimLines (fmt : Std.Format) : String :=
  "\n".intercalate (((toString fmt.pretty).splitOn "\n").map (·.trimAsciiEnd.toString))

/-- Render a list of top-level declarations for a golden, each on its own,
    separated by a SINGLE newline. `formatProgram` separates declarations with a
    blank line;
    a single newline keeps the golden compact, while `trimLines` preserves the
    blank line inside an empty body. -/
private def renderDecls (decls : List Std.Format) : String :=
  "\n".intercalate (decls.map trimLines)

/-- Print a Laurel program for an idiomaticity golden: drop the unchanged prelude
    (see `dropPrelude`), then render its declarations — types, constants,
    file-scope fields, procedures — one per line group. The renderer
    `runPassForIdiomaticity` uses. -/
public def renderProgramForIdiomaticity (p : Laurel.LaurelProgram) : IO Unit :=
  let p := dropPrelude p
  IO.println (renderDecls (
    (p.types.map Std.ToFormat.format) ++ (p.constants.map Std.ToFormat.format)
      ++ (p.staticFields.map Std.ToFormat.format) ++ (p.heapFields.map Laurel.formatHeapField)
      ++ (p.staticProcedures.map Std.ToFormat.format)))

/-- Print a `LaurelProgram` that the Transparency pass has split into
    `staticFunctions` and `staticProcedures`, for an idiomaticity golden. It drops
    the prelude operator wrappers and prelude types by name so the golden shows
    only what the snippet and the pass contribute, and prints the types, the
    constants, the functions, then the procedures. -/
def renderStaticFunctionsForIdiomaticity (p : Laurel.LaurelProgram) : IO Unit :=
  let procNames := Laurel.coreDefinitionsForLaurel.staticProcedures.map (·.name.text)
  let typeNames := Laurel.coreDefinitionsForLaurel.types.map (·.name.text)
  IO.println (renderDecls (
    ((p.types.filter (!typeNames.contains ·.name.text)).map Std.ToFormat.format)
      ++ (p.constants.map Std.ToFormat.format)
      ++ ((p.staticFunctions.filter (!procNames.contains ·.name.text)).map Std.ToFormat.format)
      ++ ((p.staticProcedures.filter (!procNames.contains ·.name.text)).map Std.ToFormat.format)))

/-- The generalized idiomaticity-test core. An idiomaticity test is only allowed
    to parse the program, resolve it, run ONE pass, and compare the result against
    an expected program — this does exactly that and nothing else.

    It covers a pass over a front-end `LaurelProgram` and a pass over one the
    Transparency pass has already split into `staticFunctions`/`staticProcedures`
    alike. The pass runs on `.Unordered` of its input, and its output must be
    `.Unordered` too:

    * `toInput` builds the pass-under-test's input from the resolved program and
      its model. It is `fun p _ => p` for a pass over the resolved program. Where the pass's
      contract assumes a predecessor has already run (e.g. `EliminateDeterministicHoles`
      assumes `InferHoleTypes` has typed the holes, `LiftImperativeExpressions`
      takes procedures already split into `staticFunctions`/`staticProcedures`),
      `toInput` runs that predecessor — it prepares the input the pass requires,
      the same role `resolve` plays, so the test still pins ONE pass's output.
    * `render` prints the output for the golden.

    Resolution errors and the pass's own diagnostics are printed FIRST, each on
    its own line, so an input the pass cannot accept fails the golden loudly
    rather than quietly printing the wrong thing. `options` is threaded into the
    pass (some read `analysisMode`, `verifyCoroutine`, …). The pass runs ONCE and
    is not re-resolved afterwards, even when its `needsResolves` is set — the
    comparison is against the pass's immediate output.

    Set `prelude := false` for a pass that DERIVES new declarations from the
    procedures it is given, because it would then derive one from every prelude
    procedure too and `dropPrelude` recognises only the prelude's own names:
    `Contracts` lowers each `requires` into a helper (`$div$pre0`,
    `seqSelect$pre0`, …), `TransparencyPass` makes an `$asFunction` copy
    (`$havocHeap$asFunction`, …), and `FunctionalRewrite` binds each bodied
    function's output to a `$declHole_<owner>_<uniqueId>`.

    Teaching `dropPrelude` those derived shapes would not be enough, because
    `FunctionalRewrite`'s `uniqueId` is a GLOBAL resolver counter (see
    `FunctionalRewrite.lean`): with the prelude attached its forty-odd holes consume
    ids first, so a snippet's own hole numbers jump from single digits into the
    hundreds and move again on any future prelude edit. Keeping the prelude out is
    what makes those goldens stable.

    Such a snippet then has to avoid EVERY operator, not just arithmetic: `+`,
    `>`, `==`, `!`, `&&`, `++` are all calls to prelude wrapper procedures
    (`$add`, `$gt`, `$eq`, `$not`, `$and`, `$strConcat`), so with no prelude none
    of them resolve. A snippet can use literals, parameters, locals, and calls to
    procedures it declares itself. Resolution errors are printed either way, so a
    snippet that does need the prelude says so in its golden rather than silently
    running the pass over an unresolved program. -/
public def runPassForIdiomaticityCore (pass : Laurel.LaurelPass)
    (toInput : Laurel.LaurelProgram → Laurel.SemanticModel → Laurel.LaurelProgram)
    (render : Laurel.LaurelProgram → IO Unit)
    (prelude : Bool) (options : Laurel.LaurelTranslateOptions) (program : StrataDDM.Program) :
    IO Unit := do
  let parsed ← translateLaurel program
  let resolved := Laurel.resolveWithInferredThrows (if prelude then withBuiltins parsed else parsed)
  for e in resolved.errors do
    IO.println s!"resolution diagnostic: {e.message}"
  let (out, messages, _stats) :=
    pass.run options (.Unordered (toInput resolved.program resolved.model)) resolved.model
  for m in messages do
    IO.println s!"{pass.name} diagnostic[{m.kind}]: {m.message}"
  render out.laurelProgram!

/-- Idiomaticity driver for a `Program → Program` lowering pass: parse, resolve,
    run the pass, print the resulting program (prelude dropped). The common case;
    see `runPassForIdiomaticityCore` for the general contract, including when to
    pass `prelude := false`. -/
public def runPassForIdiomaticity (pass : Laurel.LaurelPass) (program : StrataDDM.Program)
    (options : Laurel.LaurelTranslateOptions := {}) (prelude : Bool := true) : IO Unit :=
  runPassForIdiomaticityCore pass (fun p _ => p) renderProgramForIdiomaticity prelude options program

/-- Idiomaticity driver for a `Program → Program` pass whose input needs a
    predecessor pass to have run first (which may read the model). `prepare` runs
    that predecessor on the resolved program+model; the driver then runs `pass` on
    its result. The test still pins ONE pass's output — `prepare` prepares the
    input, as `resolve` does. -/
public def runPassAfterForIdiomaticity (pass : Laurel.LaurelPass)
    (prepare : Laurel.LaurelProgram → Laurel.SemanticModel → Laurel.LaurelProgram)
    (program : StrataDDM.Program) (options : Laurel.LaurelTranslateOptions := {}) : IO Unit :=
  runPassForIdiomaticityCore pass prepare renderProgramForIdiomaticity true options program

/-- Idiomaticity driver for a pass that splits a program's procedures into
    `staticFunctions` and `staticProcedures` (e.g. `transparencyPass`): parse,
    resolve, run the pass, print the resulting functions and procedures. -/
public def runProgramToCorePassForIdiomaticity
    (pass : Laurel.LaurelPass)
    (program : StrataDDM.Program) (options : Laurel.LaurelTranslateOptions := {})
    (prelude : Bool := true) : IO Unit :=
  runPassForIdiomaticityCore pass (fun p _ => p) renderStaticFunctionsForIdiomaticity prelude options program

/-- Idiomaticity driver for a pass that runs after Transparency (e.g.
    `functionalRewritePass`, `liftImperativeExpressionsPass`). The pass's input
    is assembled from the resolved program by `toCore` — the input-shaping the
    pass's contract assumes (whether a procedure goes in `staticFunctions` or
    `staticProcedures`, whether returns are already eliminated), not a second
    semantic pass. -/
public def runCorePassForIdiomaticity
    (pass : Laurel.LaurelPass)
    (toCore : Laurel.LaurelProgram → Laurel.SemanticModel → Laurel.LaurelProgram)
    (program : StrataDDM.Program) (options : Laurel.LaurelTranslateOptions := {})
    (prelude : Bool := true) : IO Unit :=
  runPassForIdiomaticityCore pass toCore renderStaticFunctionsForIdiomaticity prelude options program

public def printGlobalParameterization (includeStaticFieldCount : Bool)
    (program : StrataDDM.Program) : IO Unit := do
  let parsed ← translateLaurel program
  let builtinNames := Laurel.coreDefinitionsForLaurel.staticProcedures.map (·.name.text)
  let laurelProgram := withBuiltins parsed
  let first := Laurel.resolve laurelProgram
  for diagnostic in first.errors do
    IO.println s!"initial diagnostic: {diagnostic.message}"
  let prepared := (Laurel.eliminateValueInReturnsTransform (.Unordered first.program)).laurelProgram!
  let preparedResult := Laurel.resolve prepared (some first.model)
  for diagnostic in preparedResult.errors do
    IO.println s!"pre-lowering diagnostic: {diagnostic.message}"
  let (lowered, diagnostics, _) :=
    Laurel.globalParameterizationPass.run {} (.Unordered preparedResult.program) preparedResult.model
  let lowered := lowered.laurelProgram!
  for diagnostic in diagnostics do
    IO.println s!"lowering diagnostic: {diagnostic.message}"
  let second := Laurel.resolve lowered (some preparedResult.model)
  for diagnostic in second.errors do
    IO.println s!"post-lowering diagnostic: {diagnostic.message}"
  if includeStaticFieldCount then
    IO.println s!"staticFields: {lowered.staticFields.length}"
  for proc in lowered.staticProcedures do
    unless builtinNames.contains proc.name.text do
      let rendered := toString (Std.Format.pretty
        (Laurel.formatProgram
          { staticProcedures := [proc], staticFields := [], types := [] }))
      IO.println (rendered.replace "return \n" "return\n")

/-- Convert pipeline `Message`s (carrying file-global byte offsets in
    their `FileRange`) into `Diagnostic`s with snippet-local line/col, by
    subtracting `basePos` and looking up in a snippet `FileMap`. -/
private def renderSnippetLocal (basePos : Nat) (snippet : String)
    (dms : Array Strata.Message) : Array Strata.Diagnostic :=
  let fileMap := Lean.FileMap.ofString snippet
  dms.map fun dm =>
    let startB := dm.fileRange.range.start.byteIdx
    let stopB  := dm.fileRange.range.stop.byteIdx
    let startB' : Nat := if startB ≥ basePos then startB - basePos else 0
    let stopB'  : Nat := if stopB  ≥ basePos then stopB  - basePos else 0
    let startPos := fileMap.toPosition ⟨startB'⟩
    let endPos   := fileMap.toPosition ⟨stopB'⟩
    { start := { line := startPos.line, column := startPos.column }
      ending := { line := endPos.line, column := endPos.column }
      message := dm.message
      type := dm.kind }

/-- Default options used by `testLaurelExecution` when the caller doesn't override:
    quiet verifier, default solver. Override by passing
    `(options := …)` to `testLaurelExecution`. -/
public def defaultLaurelTestOptions : LaurelVerifyOptions :=
  { verifyOptions := { Core.VerifyOptions.quiet with useArrayTheory := true } }

/-- Run translate + resolve only on a parsed program. Skips SMT verification.
    Returns diagnostics as `Message`s so the caller can choose how to
    render them (snippet-local for inline annotations, file-global for editor
    navigation). -/
private def runLaurelResolutionRaw (program : StrataDDM.Program) :
    IO (Array Strata.Message) := do
  let uri := Strata.Uri.file "<#strata>"
  match Laurel.TransM.run uri (Laurel.parseProgram program) with
  | .error e =>
    return #[Strata.Message.fromString s!"Translation error: {e}"]
  | .ok laurelProgram =>
    let result := Laurel.resolveWithInferredThrows (withBuiltins laurelProgram)
    return result.errors

/-- Run the full Laurel pipeline (translate + resolve + verify).
    Returns diagnostics as `Message`s. -/
private def runLaurelPipelineRaw (program : StrataDDM.Program)
    (options : LaurelVerifyOptions) : IO (Array Strata.Message) := do
  let uri := Strata.Uri.file "<#strata>"
  match Laurel.TransM.run uri (Laurel.parseProgram program) with
  | .error e =>
    return #[Strata.Message.fromString s!"Translation error: {e}"]
  | .ok laurelProgram =>
    -- Use the *capturing* entry point: a verify-phase type/symbolic error comes
    -- back as a structured `Message` (rather than thrown like the CLI),
    -- so it flows through the same snippet-local `line:col` rendering as every
    -- other diagnostic instead of leaking a raw byte offset in its message.
    Laurel.verifyToMessagesCapturing laurelProgram options

/-! ## Concrete-interpretation path

Alongside the verifier, `testLaurelExecution` drives a Laurel program through the
`laurelInterpret` pipeline — Laurel → Core → concretely execute the procedures the
producer marked `entry` — and checks the *runtime* assertion failures against the
very same inline `// ^^^` annotations the verifier is checked against. This runs by
default, so a block marks a parameterless procedure `entry` or opts out with
`skipCoreInterpreter := true`; having neither is an error rather than a silent skip.

This shares its implementation with `laurelInterpretCommand` in
`StrataLaurel.Implementation.Cli`:
translate to Core and type-check here, then hand off to
`Core.Program.interpretEntriesEval`, which the CLI command also calls. So the parts
that define what interpretation means — inlining bodied functions, the `EvalM`
options, mapping a failed assertion back to source via the metadata the failure
carries — cannot drift between the two.

Only *deterministic* assertion failures reproduce under concrete execution:
verifier-only diagnostics (a precondition that "does not hold" over all inputs,
a loop invariant that "could not be proved", a symbolic division-by-zero check)
do not fire when the single concrete path happens to satisfy them. Because
`testLaurelExecution` holds the interpreter to the *same* annotations as the
verifier (every annotation must fire in both modes), a block carrying such
verifier-only negatives must turn the interpreter off with
`skipCoreInterpreter := true`.

**`assume` semantics under interpretation:** Laurel's `assume <E>` is a no-op
during concrete execution — a false assume does not stop execution and following
asserts run unconstrained. This matches the language-level semantics: `assume`
constrains the verifier's symbolic state but has no runtime effect. Consequently
`assume E; assert E` reports one failure (the assert), not two. The harness runs with
the assume policy `.ignore` to implement this; the verifier treats the same assume as
a hypothesis that makes the assert pass. A test whose annotations rely on the
assume constraining the interpreter (e.g. expecting zero failures because the
assume makes the assert unreachable) must set `skipCoreInterpreter := true`. -/

/-- Run the interpret path on a translated, type-checked Core program: execute
    every `entry` procedure from a fresh environment and return the runtime
    assertion failures as `Message`s (mapped back to source), so they
    flow through the same snippet-local rendering and annotation matching as the
    verifier's diagnostics.

    The run itself is `Core.Program.interpretEntriesEval`, the same implementation
    the `laurelInterpret` CLI command uses, so these tests exercise the CLI's
    `EvalM` options (notably the assertion policy `.collect`, the assume
    policy `.ignore` and the choice policy `.pickDefault`) directly. This function only decides how to *report* what
    that run found.

    A run that stops for another reason than an assertion (out of fuel, or a
    stuck evaluation such as marking a procedure with parameters `entry`), and an
    assertion failure that maps to no source range, are both test *mis-setup* rather
    than properties of the program under test, so they are thrown rather than reported as diagnostics. A run can
    hit both; the error is reported first because it says the interpreter stopped,
    which subsumes an unmapped label as a diagnosis. The message still counts the
    unmapped labels so neither signal is lost. -/
private def runLaurelInterpretCore (core : Core.Program) (fuel : Nat := 10000) :
    IO (Array Strata.Message) := do
  let outcome ← match Core.Program.interpretEntriesEval .execute .ignore core
      (Core.Program.entryProcedures core) fuel (precondChecks := false)
      (choicePolicy := .pickDefault) with
    | .error diag => throw <| IO.userError s!"interpreter setup failed: {diag.message}"
    | .ok outcome => pure outcome
  let dms := outcome.diagnostics
  if let some (procName, e) := outcome.errors[0]? then
    let collected := if dms.isEmpty then "" else
      "\ncollected assertion failures before the error:" ++
        String.join (dms.toList.map fun d => s!"\n  {d.message}")
    let alsoUnmapped := if outcome.unmapped.isEmpty then "" else
      s!"\nalso {outcome.unmapped.size} assertion failure(s) with no source range"
    let formatted := e.describe
    throw <| IO.userError
      s!"interpret: '{procName}' raised a non-assertion error: {formatted}{collected}{alsoUnmapped}"
  if let some (procName, label) := outcome.unmapped[0]? then
    throw <| IO.userError
      s!"interpret: assertion '{label}' in '{procName}' failed with no source range"
  return dms

/-- Translate + type-check a Laurel program for the interpret path, then run
    every `entry` procedure. Returns `none` when the program marks *no* entry
    point (nothing to interpret — the test is verify-only), and `some dms`
    otherwise.

    The `entry` markers are read off the *parsed Laurel* program before
    translating, so a verify-only block is skipped without translating at all.
    That matters: some verify-only tests deliberately provoke a Laurel→Core
    translation error (e.g. "void procedure cannot return a value"), and the
    verifier reports it through its own capturing path; the interpret path must
    not turn that expected diagnostic into a thrown test failure. Once a program
    *does* mark an entry, a translate/type-check failure here is a real problem
    and is thrown. -/
private def runLaurelInterpretRaw (program : StrataDDM.Program) (fuel : Nat := 10000) :
    IO (Option (Array Strata.Message)) := do
  let uri := Strata.Uri.file "<#strata>"
  let laurelProgram ← match Laurel.TransM.run uri (Laurel.parseProgram program) with
    | .error _ => return none  -- doesn't even parse as Laurel → leave it to verify
    | .ok p => pure p
  -- Gate on the producer's `entry` markers at the Laurel level: nothing marked
  -- → verify-only, skip (without translating, so expected translation errors in
  -- verify-only negatives don't surface here).
  unless laurelProgram.staticProcedures.any (·.isInterpretEntry) do
    return none
  let core ← match ← Laurel.translate { analysisMode := .Execute } laurelProgram with
    | (some core, _) => pure core
    | (none, diags) =>
      throw (IO.userError s!"interpret: Laurel→Core failed: {diags.map (·.message)}")
  let core ← match Core.typeCheck Core.VerifyOptions.quiet core with
    | .ok prog => pure prog
    | .error e => throw (IO.userError s!"interpret: Core type checking failed: {e.message}")
  return some (← runLaurelInterpretCore core fuel)

/-- The diagnostics that Cortex gives for a `#strata`-parsed Laurel program that Laurel's resolution
has resolved (`Cortex.checkLaurel`): those of the translation to Cortex and of its type checker. -/
private def runCortexResolutionRaw (program : StrataDDM.Program) : IO (Array Strata.Message) := do
  let uri := Strata.Uri.file "<#strata>"
  match Laurel.TransM.run uri (Laurel.parseProgram program) with
  | .error e => return #[Strata.Message.fromString s!"Translation error: {e}"]
  | .ok laurelProgram =>
    return (Cortex.checkLaurel defaultLaurelTestOptions.translateOptions laurelProgram).toArray

/-- Verify a `#strata`-parsed Laurel program through Cortex, as `cortexVerifyBinary` does
(`Cortex.verifyLaurel`), and return the diagnostics of the goals that do not pass. `none` when
the block does not parse as Laurel, which the Laurel verification path reports. -/
private def runCortexVerifyRaw (program : StrataDDM.Program) (options : LaurelVerifyOptions) :
    IO (Option (Array Strata.Message)) := do
  let uri := Strata.Uri.file "<#strata>"
  let .ok laurelProgram := Laurel.TransM.run uri (Laurel.parseProgram program) | return none
  match (← Cortex.verifyLaurel laurelProgram options).2 with
  | .ok results => return some (Cortex.verifyLaurelMessages options results)
  | .error msg => throw (IO.userError s!"cortex-verify: {msg}")

private def runCortexInterpretRaw (program : StrataDDM.Program) (fuel : Nat := 10000) :
    IO (Option (Array Strata.Message)) := do
  let uri := Strata.Uri.file "<#strata>"
  let laurelProgram ← match Laurel.TransM.run uri (Laurel.parseProgram program) with
    | .error _ => return none
    | .ok p => pure p
  unless laurelProgram.staticProcedures.any (·.isInterpretEntry) do
    return none
  match ← Cortex.interpretLaurel laurelProgram fuel with
  | .ok dms => return some dms
  | .error msg => throw (IO.userError s!"cortex-interpret: {msg}")

/-- Run the **standalone Laurel interpreter** (`Evaluator.evalProgram`) on a
    `#strata`-parsed program and return its runtime assertion failures as
    `Message`s (mapped back to source), so they flow through the same
    snippet-local rendering and annotation matching as the verifier and the
    Core interpret path.

    Unlike `runLaurelInterpretRaw`, this does *not* go through Laurel→Core: it
    drives the Laurel-level evaluator directly. An unsupported construct
    surfaces as a thrown `IO.userError` from `evalProgram`.

    The program is resolved first, against the prelude, because resolution is what
    tells overloads apart: a resolved call carries its overload's id, and the
    prelude is where the partial operators' preconditions live. A program
    resolution rejects is an error, as it is for the Core path; a warning resolution
    reports is one of this path's diagnostics, as it is the verifier's.

    Entry selection mirrors `runLaurelInterpretRaw`: the `entry` markers are read
    off the parsed Laurel program. `none` means no entry is marked (verify-only,
    skip). Otherwise each `entry` procedure is run once from a fresh evaluator
    (the evaluator itself never iterates), and their failures are concatenated in
    entry order with repeats dropped, as `Core.Program.interpretEntriesEval` does, so
    an assert failing on every loop iteration is reported once. -/
private def runLaurelEvalRaw (program : StrataDDM.Program) :
    IO (Option (Array Strata.Message)) := do
  let uri := Strata.Uri.file "<#strata>"
  let laurelProgram ← match Laurel.TransM.run uri (Laurel.parseProgram program) with
    | .error _ => return none  -- doesn't even parse as Laurel → leave it to verify
    | .ok p => pure p
  let entries := laurelProgram.staticProcedures.filter (·.isInterpretEntry)
  if entries.isEmpty then
    return none
  let resolved := Laurel.resolveWithInferredThrows (withBuiltins laurelProgram)
  let fatal := resolved.errors.filter (·.kind.impact.isFatal)
  unless fatal.isEmpty do
    throw (IO.userError
      s!"laurel-interpret: resolution failed: {fatal.map (·.message)}")
  let program := resolved.program
  let mut allMessages : Array Strata.Message := resolved.errors
  let mut seen : Std.HashSet Strata.Message := Std.HashSet.ofArray resolved.errors
  for p in entries do
    let (_, failures) ← Strata.Laurel.Interpreter.evalProgram
      ({} : Strata.Laurel.Interpreter.ExternalBackend)
      { entryProcedure := p.name.text, dumpState := false, printAsserts := false,
        fuel := 1000000 }
      program
    for f in failures do
      unless seen.contains f do
        allMessages := allMessages.push f
        seen := seen.insert f
  return some allMessages

/-! ## Inline-annotation matcher

Negative tests embed `// ^^^^^^ <kind>: <message>` annotations directly in the
source of a `#strata` block. Each annotation pins one expected diagnostic to
the line above it. Example:

```
#strata
program Laurel;
procedure foo() opaque {
  var x: int := 1;
  var y: x := 2
//       ^ error: 'x' resolves to variable, but expected ...
};
#end
```

The `testLaurelVerification` / `testLaurelResolution` helpers parse these
annotations from the snippet, run the pipeline, and assert exact match
between actual diagnostics and annotations: every diagnostic must have an
annotation, every annotation must fire, positions must match exactly,
and the actual message must contain the annotation text as a substring.
-/

/-- One expected diagnostic parsed from a `// ^^^ <kind>: <message>` comment. -/
private structure DiagnosticAnnotation where
  /-- 1-indexed line within the snippet that the diagnostic applies to. -/
  line : Nat
  /-- 0-indexed column of first caret. -/
  colStart : Nat
  /-- 0-indexed column past the last caret. -/
  colEnd : Nat
  /-- Diagnostic kind: "error", "warning", "not-yet-implemented", "strata-bug". -/
  kind : String
  /-- Substring expected to appear in the diagnostic message. -/
  message : String

/-- Render the `kind` of a `Diagnostic` to the string used in annotations. -/
private def messageKindString (k : Strata.MessageKind) : String :=
  match k.category with
  | "warning" => "warning"
  | "userError" => "error"
  | "notYetImplemented" => "not-yet-implemented"
  | _ => "strata-bug"

/-! ## Unified reporting normal form

Actual diagnostics (`Strata.Diagnostic`) and expected annotations
(`DiagnosticAnnotation`) are two views of the *same* thing — a kinded message
pinned to a `line:col` range. They are compared against each other and printed
side-by-side in mismatch reports, so they MUST share one coordinate system and
one layout. Rather than keep two parallel formatters in sync by discipline
(they drifted once — actuals went file-relative while expecteds stayed
snippet-local), both project into a single `LocatedMessage` and flow through
the *one* `render` / `matches` below. There is no other way to format or
compare a located message, so the two views cannot diverge again. -/

/-- The common normal form: a kinded, located message in **snippet-local**
    coordinates (1-indexed line, 0-indexed columns), the system both
    `Strata.Diagnostic` and `DiagnosticAnnotation` natively use. `message` is
    the substring to match (when this is an expected annotation) or the full
    diagnostic text (when this is an actual diagnostic). -/
private structure LocatedMessage where
  line : Nat
  colStart : Nat
  colEnd : Nat
  kind : String
  message : String

/-- View an actual pipeline `Diagnostic` as a `LocatedMessage`. -/
private def LocatedMessage.ofDiagnostic (d : Strata.Diagnostic) : LocatedMessage :=
  { line := d.start.line, colStart := d.start.column, colEnd := d.ending.column
    kind := messageKindString d.type, message := d.message }

/-- View an expected `DiagnosticAnnotation` as a `LocatedMessage`. -/
private def LocatedMessage.ofAnnotation (a : DiagnosticAnnotation) : LocatedMessage :=
  { line := a.line, colStart := a.colStart, colEnd := a.colEnd
    kind := a.kind, message := a.message }

/-- The single renderer for any located message — used for BOTH the
    "actual diagnostics" and "expected (annotated)" halves of every report, so
    the two are always in the same coordinate system and layout.

    Prints the **file-relative** `line:col` range (snippet line `L` is file line
    `block.baseLine + L - 1`; columns coincide). The filename is intentionally
    omitted: the Lean test runner already reports which file a diagnostic came
    from, and dropping it keeps `#guard_msgs` goldens stable regardless of how
    the file was opened. With `showSnippet := true` the snippet-relative range
    is appended in parens — useful for correlating against inline `// ^^^`
    annotations, which are snippet-local.

    Format: `<fileLine>:<colStart>-<colEnd>  <kind>: <message>`, or with
    `showSnippet`:
    `<fileLine>:<colStart>-<colEnd> (snippet <line>:<colStart>-<colEnd>)  <kind>: <message>` -/
private def LocatedMessage.render (block : SourcedProgram) (m : LocatedMessage)
    (showSnippet : Bool := false) : String :=
  let fileLine := block.baseLine + m.line - 1
  let snippet := if showSnippet then
      s!" (snippet {m.line}:{m.colStart}-{m.colEnd})"
    else ""
  s!"{fileLine}:{m.colStart}-{m.colEnd}{snippet}  {m.kind}: {m.message}"

/-- Format an actual `Diagnostic` for reporting. Thin wrapper over
    `LocatedMessage.render` so callers don't project by hand. -/
public def formatDiagnostic (block : SourcedProgram) (d : Strata.Diagnostic)
    (showSnippet : Bool := false) : String :=
  (LocatedMessage.ofDiagnostic d).render block showSnippet

/-- Number of leading whitespace characters (`' '` or `'\t'`) in a list. -/
private def leadingWhitespace (cs : List Char) : Nat :=
  (cs.takeWhile (fun c => c == ' ' || c == '\t')).length

private def listStartsWith (xs : List Char) (prefix_ : String) : Bool :=
  let p := prefix_.toList
  p.length ≤ xs.length && (xs.take p.length) == p

/-- Parse `// ^^^^ <kind>: <message>` annotations out of a snippet. The
    annotation lives on the line *after* the offending source line. Lines
    are returned 1-indexed (matching `Lean.Position.line`). -/
private def parseAnnotations (snippet : String) : Array DiagnosticAnnotation := Id.run do
  let lineLists : Array (List Char) :=
    ((snippet.splitOn "\n").map String.toList).toArray
  let mut annotations : Array DiagnosticAnnotation := #[]
  for i in [0:lineLists.size] do
    let chars : List Char := lineLists[i]!
    let leadWs := leadingWhitespace chars
    let body : List Char := chars.drop leadWs
    unless listStartsWith body "//" do continue
    if listStartsWith body "// current " then continue
    -- Past the `//`: any non-caret prefix (typically spaces), then carets, then
    -- optional whitespace, then `<kind>: <message>`.
    let afterMarker : List Char := body.drop 2
    let preCarets : List Char := afterMarker.takeWhile (· != '^')
    let carets : List Char :=
      (afterMarker.drop preCarets.length).takeWhile (· == '^')
    if carets.isEmpty then continue
    let trailing : List Char :=
      (afterMarker.drop (preCarets.length + carets.length)).dropWhile
        (fun c => c == ' ' || c == '\t')
    let some colonIdx := trailing.findIdx? (· == ':')
      | continue
    let kind := (String.ofList (trailing.take colonIdx)).trimAscii.toString
    let message := (String.ofList (trailing.drop (colonIdx + 1))).trimAscii.toString
    -- Caret columns: leadWs + 2 (for `//`) + offset of first caret.
    let colStart := leadWs + 2 + preCarets.length
    let colEnd := colStart + carets.length
    -- Diagnostic applies to the *previous* non-comment, non-blank line.
    let mut target := i
    let mut found := false
    while target > 0 && !found do
      target := target - 1
      let prev : List Char := lineLists[target]!
      let prevWs := leadingWhitespace prev
      let prevBody : List Char := prev.drop prevWs
      if listStartsWith prevBody "//" || prevBody.isEmpty then continue
      found := true
    unless found do continue
    annotations := annotations.push {
      line := target + 1, colStart, colEnd, kind, message
    }
  pure annotations

private def isSubstrOf (needle haystack : String) : Bool :=
  !needle.isEmpty && (haystack.splitOn needle).length > 1

/-! ## Known failures of a path

A path that does not yet do what a block expects records exactly how it falls short in the block,
with lines `// current <path>: <kind> <text>`, rather than skipping the path. The path still runs,
and the lines have to describe its mismatch with the annotations exactly:

- `missing L<n> <kind>: <message>`: the annotation on line `n` of the snippet that the path does
  not reproduce (`missing L3 error: assertion does not hold`),
- `extra L<n> <kind>: <message>`: a diagnostic of the path on line `n` that no annotation expects,
- `fails <text>`: the path stops with an error whose whole message, without the name of the path,
  is `<text>`.

The numbers in a message that are ids and offsets (the digits of a name with a `$`, the offsets
of a range `(473-485)`, the label of an `assert(2282)`) are written `#`. A line matches its
mismatch exactly: kind, line and message. Each line accounts for one mismatch, and the lines have
to account for all of them, so another missed goal, or another diagnostic, fails the test, also
when it has the same message as a recorded one. A path that passes despite the lines fails the
test as well, so the lines go once the path is fixed. Only the Cortex paths, `cortex-resolve`,
`cortex-verify`, `cortex-interpret` and `cortex-cfg`, record failures this way. -/

private def knownFailureMarker : String := "// current "

private def knownFailureLabels : List String := ["cortex-resolve", "cortex-verify", "cortex-interpret", "cortex-cfg"]

private def knownFailureKinds : List String := ["missing", "extra", "fails"]

/-- One `// current <label>: <kind> <text>` line of a block. -/
private structure KnownFailure where
  label : String
  kind : String
  line : Option Nat
  text : String

/-- `s` with each run of digits written `#`. -/
private def normalizeDigits (s : String) : String := Id.run do
  let mut out := ""
  let mut inDigits := false
  for c in s.toList do
    if c.isDigit then
      unless inDigits do out := out.push '#'
      inDigits := true
    else
      out := out.push c
      inDigits := false
  return out

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$' || c == '#' || c == '.' || c == '\''

/-- `s` with the numbers that are ids and offsets written `#`: the digits of a name that contains a
`$` (`$c12`, `k$7`), the byte offsets of a range `(473-485)` and the label of an `assert(2282)`.
Other numbers, such as the `0` of `loop invariant 0`, are part of the message. -/
private partial def normalizeVolatileAux (cs : List Char) (acc : String) : String :=
  match cs with
  | [] => acc
  | '(' :: rest =>
    let (d1, r1) := rest.span Char.isDigit
    match d1, r1 with
    | [], _ => normalizeVolatileAux rest (acc.push '(')
    | _, '-' :: r2 =>
      let (d2, r3) := r2.span Char.isDigit
      match d2, r3 with
      | _ :: _, ')' :: r4 => normalizeVolatileAux r4 (acc ++ "(#-#)")
      | _, _ => normalizeVolatileAux rest (acc.push '(')
    | _, ')' :: r2 =>
      if acc.endsWith "assert" then normalizeVolatileAux r2 (acc ++ "(#)")
      else normalizeVolatileAux rest (acc.push '(')
    | _, _ => normalizeVolatileAux rest (acc.push '(')
  | c :: rest =>
    if isWordChar c then
      let (w, r) := (c :: rest).span isWordChar
      let word := String.ofList w
      normalizeVolatileAux r (acc ++ (if word.contains '$' then normalizeDigits word else word))
    else normalizeVolatileAux rest (acc.push c)

/-- `s` on one line, with the numbers that are ids and offsets written `#`. -/
private def oneLine (s : String) : String :=
  normalizeVolatileAux (s.replace "\n" " ").trimAscii.toString.toList ""

/-- The line `n` of a token `L<n>`. -/
private def parseLineToken (tok : String) : Option Nat :=
  if tok.startsWith "L" then (tok.drop 1).toString.toNat? else none

private def isKnownFailureLine (line : String) : Bool :=
  line.trimAsciiStart.toString.startsWith knownFailureMarker

/-- The `// current <label>: <kind> <text>` lines of a snippet. An unknown label or kind, or an
empty text, is an error. -/
private def parseKnownFailures (snippet : String) : IO (Array KnownFailure) := do
  let mut out : Array KnownFailure := #[]
  for line in snippet.splitOn "\n" do
    unless isKnownFailureLine line do continue
    let rest := (line.trimAsciiStart.toString.drop knownFailureMarker.length).toString
    let some colon := rest.toList.findIdx? (· == ':')
      | throw <| IO.userError s!"known failure line without `<path>: <kind> <text>`: {line}"
    let label := (String.ofList (rest.toList.take colon)).trimAscii.toString
    let reason := (String.ofList (rest.toList.drop (colon + 1))).trimAscii.toString
    unless knownFailureLabels.contains label do
      throw <| IO.userError
        s!"known failure line names path '{label}', expected one of {knownFailureLabels}: {line}"
    let (kind, text) := match reason.splitOn " " with
      | k :: t => (k, (" ".intercalate t).trimAscii.toString)
      | [] => ("", "")
    unless knownFailureKinds.contains kind do
      throw <| IO.userError
        s!"known failure line has kind '{kind}', expected one of {knownFailureKinds}: {line}"
    let (line?, text) ←
      if kind == "fails" then pure (none, text) else
      match text.splitOn " " with
      | tok :: t =>
        match parseLineToken tok with
        | some n => pure (some n, (" ".intercalate t).trimAscii.toString)
        | none => throw <| IO.userError s!"known failure line without a line `L<n>` after the kind: {line}"
      | [] => throw <| IO.userError s!"known failure line without a line `L<n>` after the kind: {line}"
    if text.isEmpty then
      throw <| IO.userError s!"known failure line without a text: {line}"
    out := out.push { label, kind, line := line?, text }
  return out

/-- Does an actual diagnostic satisfy an expected annotation? Both are viewed
    as `LocatedMessage`s and compared in the shared snippet-local coordinate
    system: start line and the full column range must agree exactly, kinds must
    be equal, and the expected `message` must appear as a substring of the
    actual one (real messages carry volatile detail — unique-id suffixes, full
    types — so we pin only the stable fragment). The diagnostic's *ending* line
    is intentionally not constrained, so a future multi-line diagnostic doesn't
    silently fail to match. -/
private def LocatedMessage.matches (actual expected : LocatedMessage) : Bool :=
  actual.line == expected.line
    && actual.colStart == expected.colStart
    && actual.colEnd == expected.colEnd
    && actual.kind == expected.kind
    && isSubstrOf expected.message actual.message

/-- Format a single annotation for reporting. Thin wrapper over
    `LocatedMessage.render` — the SAME renderer used for actual diagnostics, so
    the "expected (annotated)" and "actual diagnostic" halves of a mismatch
    report are always in the same coordinate system and layout. -/
private def formatAnnotation (block : SourcedProgram) (a : DiagnosticAnnotation)
    (showSnippet : Bool := false) : String :=
  (LocatedMessage.ofAnnotation a).render block showSnippet

/-- The diagnostics of `actual` that no annotation expects, and, when `requireAllAnnotationsFire`,
the annotations that no diagnostic satisfies: every actual diagnostic is paired with a distinct
annotation that it satisfies. -/
private def unmatchedAgainst (annotations : Array DiagnosticAnnotation)
    (actual : Array Strata.Diagnostic) (requireAllAnnotationsFire : Bool := true) :
    Array Strata.Diagnostic × Array DiagnosticAnnotation := Id.run do
  let mut unmatchedDiags : Array Strata.Diagnostic := #[]
  let mut matchedAnnotationIdxs : Array Nat := #[]
  for d in actual do
    let mut matchIdx? : Option Nat := none
    for h : i in [0:annotations.size] do
      let a := annotations[i]
      if !matchedAnnotationIdxs.contains i
          && (LocatedMessage.ofDiagnostic d).matches (LocatedMessage.ofAnnotation a) then
        matchIdx? := some i
        break
    match matchIdx? with
    | some i => matchedAnnotationIdxs := matchedAnnotationIdxs.push i
    | none => unmatchedDiags := unmatchedDiags.push d
  let mut unmatchedAnnotations : Array DiagnosticAnnotation := #[]
  if requireAllAnnotationsFire then
    for h : i in [0:annotations.size] do
      if !matchedAnnotationIdxs.contains i then
        unmatchedAnnotations := unmatchedAnnotations.push annotations[i]
  return (unmatchedDiags, unmatchedAnnotations)

/-- Check an already-rendered set of `actual` diagnostics against the block's
    inline `// ^^^` annotations. Shared by the verifier and the interpreter
    paths so both are held to the same annotations in the same coordinate
    system. `label` names the path in mismatch reports (e.g. `verify` /
    `interpret`) so a failure says which path disagreed.

    - If the snippet contains no annotations, succeeds iff `actual` is empty.
    - Otherwise, every actual diagnostic must match a distinct annotation (no
      spurious or mislocated diagnostics). `requireAllAnnotationsFire` further
      controls whether every annotation must also be matched:
      * `true` (the default) — an exact match: every annotation must fire.
        Both the verifier and the interpreter path (`testLaurelExecution`) use
        this, so the two modes are held to the same annotations. A block whose
        negatives are verifier-only (they cannot reproduce on the single
        concrete path the interpreter walks) therefore must not run through the
        interpreter — set `skipCoreInterpreter := true` (verification only).
      * `false` — the actuals may be a subset of the annotations (no annotation
        is required to fire). Currently unused; retained for callers that want
        an under-approximation check.
    Throws on mismatch. -/
private def checkAgainstAnnotations (block : SourcedProgram) (label : String)
    (annotations : Array DiagnosticAnnotation) (actual : Array Strata.Diagnostic)
    (requireAllAnnotationsFire : Bool := true)
    (showLocations : Bool := false) (showSnippet : Bool := false) : IO Unit := do
  -- By default the suite stays silent on success — the inline `// ^^^`
  -- annotations (matched below) are what assert correctness. `showLocations`
  -- opts a test into echoing each diagnostic's file-relative `line:col`
  -- (computed from the snippet's `baseLine`, no manual offsets) so a
  -- `#guard_msgs` golden can pin it; `showSnippet` further appends the
  -- snippet-relative range for correlating against the inline markers. Note the
  -- *failure* reports below always use this same file-relative format, so a
  -- mismatch points straight at the offending `.lean` line regardless.
  if showLocations then
    for d in actual do
      IO.println (formatDiagnostic block d showSnippet)
  if annotations.isEmpty then
    unless actual.isEmpty do
      let mut report := s!"[{label}] expected no diagnostics, got {actual.size}:\n"
      for d in actual do
        report := report ++ s!"  {formatDiagnostic block d showSnippet}\n"
      throw <| IO.userError report
    return
  let (unmatchedDiags, unmatchedAnnotations) :=
    unmatchedAgainst annotations actual requireAllAnnotationsFire
  if unmatchedDiags.isEmpty && unmatchedAnnotations.isEmpty then return
  let mut report := s!"[{label}] diagnostics did not match annotations\n"
  if !unmatchedAnnotations.isEmpty then
    report := report ++ s!"\nExpected (annotated) but never fired:\n"
    for a in unmatchedAnnotations do
      report := report ++ s!"  {formatAnnotation block a showSnippet}\n"
  if !unmatchedDiags.isEmpty then
    report := report ++ s!"\nActual diagnostics with no matching annotation:\n"
    for d in unmatchedDiags do
      report := report ++ s!"  {formatDiagnostic block d showSnippet}\n"
  throw <| IO.userError report

/-- One mismatch of a path with the annotations: `kind`, the snippet line it is on (`0` for an error
the path stops with), and its message with runs of digits written `#`. -/
private structure MismatchItem where
  kind : String
  line : Nat
  text : String

private def MismatchItem.render (i : MismatchItem) : String :=
  if i.kind == "fails" then s!"fails {i.text}" else s!"{i.kind} L{i.line} {i.text}"

private def KnownFailure.render (k : KnownFailure) : String :=
  match k.line with
  | some n => s!"{k.kind} L{n} {k.text}"
  | none => s!"{k.kind} {k.text}"

/-- The line that records the item `i` of the path `label`. -/
private def MismatchItem.record (label : String) (i : MismatchItem) : String :=
  s!"{knownFailureMarker}{label}: {i.render}"

/-- The mismatch of a path with the annotations. -/
private def mismatchItems (annotations : Array DiagnosticAnnotation)
    (actual : Array Strata.Diagnostic) : Array MismatchItem :=
  let (extra, missing) := unmatchedAgainst annotations actual
  missing.map (fun a => { kind := "missing", line := a.line,
                          text := oneLine s!"{a.kind}: {a.message}" })
    ++ extra.map fun d =>
      let m := LocatedMessage.ofDiagnostic d
      { kind := "extra", line := m.line, text := oneLine s!"{m.kind}: {m.message}" }

/-- The error `e` of the path `label`, as an item. The name of the path that the harness puts in
front of the message is not part of it, and a message is on one line. -/
private def failsItem (label : String) (e : IO.Error) : MismatchItem :=
  let msg := toString e
  let msg := if msg.startsWith label then
      match msg.splitOn ": " with
      | _ :: rest@(_ :: _) => ": ".intercalate rest
      | _ => msg
    else msg
  { kind := "fails", line := 0,
    text := oneLine msg }

/-- Does the recorded line `k` account for the item `i`? A line matches its mismatch exactly: kind,
line and whole message. -/
private def MismatchItem.matches (i : MismatchItem) (k : KnownFailure) : Bool :=
  i.kind == k.kind && (k.kind == "fails" || k.line == some i.line) && i.text == oneLine k.text

/-- Where the harness appends the lines that record the mismatches of the blocks that have none, for
the script that writes the lines (the file named by the environment variable
`STRATA_RECORD_KNOWN`; none when unset). Each entry is `<file> <TAB> <first line of the snippet>
<TAB> <line>`. A block's entries are written under a lock on the file, as one write, since modules
build in parallel; a file that cannot be written is ignored. The text of what a test reports does
not change. -/
private def recordTo (block : SourcedProgram) (label : String) (items : Array MismatchItem) : IO Unit := do
  let some path ← IO.getEnv "STRATA_RECORD_KNOWN" | return
  unless items.isEmpty do
    let entries := items.foldl (init := "") fun acc i =>
      acc ++ s!"{block.fileName}\t{block.baseLine}\t{i.record label}\n"
    try
      let h ← IO.FS.Handle.mk path .append
      h.lock
      try
        h.putStr entries
        h.flush
      finally
        h.unlock
    catch _ => pure ()

/-- The recorded `mine` lines have to account for exactly the `items` of the path `label`. -/
private def reconcileKnown (label : String) (mine : Array KnownFailure)
    (items : Array MismatchItem) : IO Unit := do
  if items.isEmpty then
    throw <| IO.userError
      s!"[{label}] passes, but the block records `{knownFailureMarker}{label}:` lines. \
         Remove them."
  let mut pending := items
  let mut notOccurring : Array KnownFailure := #[]
  for k in mine do
    match pending.findIdx? (·.matches k) with
    | some i => pending := pending.eraseIdxIfInBounds i
    | none => notOccurring := notOccurring.push k
  if pending.isEmpty && notOccurring.isEmpty then return
  let mut report := s!"[{label}] the recorded failures are not the failures of the path\n"
  unless notOccurring.isEmpty do
    report := report ++ "\nRecorded but not occurring:\n"
    for k in notOccurring do
      report := report ++ s!"  {k.render}\n"
  unless pending.isEmpty do
    report := report ++ "\nOccurring but not recorded:\n"
    for i in pending do
      report := report ++ s!"  {i.render}\n"
  throw <| IO.userError report

/-- The error `e` of the path `label` when the block has no line for it. -/
private def unrecordedError (block : SourcedProgram) (label : String) (e : IO.Error) : IO Unit := do
  recordTo block label #[failsItem label e]
  throw e

/-- Run a Cortex path that yields diagnostics and hold it to the annotations. With no line of the
block for `label` it has to match them. With lines, they have to record its mismatch exactly
(`reconcileKnown`). `onNoProgram` is what happens when the path has nothing to run. -/
private def checkCortexLeg (block : SourcedProgram) (label : String)
    (known : Array KnownFailure) (annotations : Array DiagnosticAnnotation)
    (run : IO (Option (Array Strata.Message))) (onNoProgram : IO Unit)
    (debug showLocations showSnippet : Bool) : IO Unit := do
  let mine := known.filter (·.label == label)
  match ← run.toBaseIO with
  | .error e =>
    if mine.isEmpty then unrecordedError block label e
    reconcileKnown label mine #[failsItem label e]
  | .ok none => onNoProgram
  | .ok (some dms) =>
    let actual := renderSnippetLocal block.basePos block.source dms
    if debug then
      IO.println s!"[debug {label}] {actual.size} diagnostic(s):"
      for d in actual do
        IO.println s!"  {formatDiagnostic block d (showSnippet := true)}"
    if mine.isEmpty then
      match ← (checkAgainstAnnotations block label annotations actual
          (showLocations := showLocations) (showSnippet := showSnippet)).toBaseIO with
      | .ok () => pure ()
      | .error e =>
        recordTo block label (mismatchItems annotations actual)
        throw e
    else
      reconcileKnown label mine (mismatchItems annotations actual)

/-- Run a Cortex path that either passes or stops with an error, as `checkCortexLeg` does. -/
private def checkCortexThrowingLeg (block : SourcedProgram) (label : String)
    (known : Array KnownFailure) (run : IO Unit) : IO Unit := do
  let mine := known.filter (·.label == label)
  match ← run.toBaseIO with
  | .ok () => unless mine.isEmpty do reconcileKnown label mine #[]
  | .error e =>
    if mine.isEmpty then unrecordedError block label e
    reconcileKnown label mine #[failsItem label e]

/-- Drive a `SourcedProgram` against its inline annotations.

    - If the snippet contains no annotations, succeeds iff the pipeline
      produces no diagnostics and prints `ok`.
    - Otherwise asserts an exact match: every diagnostic must be annotated,
      every annotation must fire. Throws on mismatch. -/
private def runAndCheck (block : SourcedProgram)
    (run : StrataDDM.Program → IO (Array Strata.Message))
    (label : String := "verify")
    (showLocations : Bool := false) (showSnippet : Bool := false) : IO Unit := do
  let annotations := parseAnnotations block.source
  let dms ← run block.program
  let actual := renderSnippetLocal block.basePos block.source dms
  checkAgainstAnnotations block label annotations actual
    (showLocations := showLocations) (showSnippet := showSnippet)

/-- Shared verification pass used by both `testLaurelVerification` and `testLaurelExecution`:
    run the full Laurel pipeline (translate + resolve + verify) and check the
    diagnostics against the block's inline `// ^^^` annotations. Inlined here
    (rather than via `runAndCheck`) so the raw diagnostics can be echoed under
    `debug` before they're matched. -/
private def runVerifyPath (block : SourcedProgram) (options : LaurelVerifyOptions)
    (annotations : Array DiagnosticAnnotation) (knownFailures : Array KnownFailure)
    (skipCortex : Bool) (showLocations showSnippet debug : Bool) : IO Unit := do
  let verifyDms ← runLaurelPipelineRaw block.program options
  let verifyActual := renderSnippetLocal block.basePos block.source verifyDms
  if debug then
    IO.println s!"[debug verify] {verifyActual.size} diagnostic(s):"
    for d in verifyActual do
      IO.println s!"  {formatDiagnostic block d (showSnippet := true)}"
  checkAgainstAnnotations block "verify" annotations verifyActual
    (showLocations := showLocations) (showSnippet := showSnippet)
  let skipsCortexVerify := knownFailures.any (·.label == "cortex-verify")
  if skipCortex then
    if skipsCortexVerify then
      throw <| IO.userError
        "the block records a `// current cortex-verify:` failure, but skips the Cortex \
         verification, so nothing checks it. Remove the line."
    return
  checkCortexLeg block "cortex-verify" knownFailures annotations
    (runCortexVerifyRaw block.program options) (pure ()) debug showLocations showSnippet

/-- Which execution paths a `testLaurelExecution` block should run. Each enabled
    path is checked against the *same* inline `// ^^^` annotations, so the modes
    are held honest against each other.

    - `skipVerification` — skip the full Laurel pipeline (translate + resolve +
      verify), and the verification through Cortex that runs with it. `false` by default (verification runs); this is what every block
      wants unless it is exercising the interpreter in isolation.
    - `skipCoreInterpreter` — skip the concrete interpret path (Laurel → Core →
      `Core.Program.interpretEntriesEval`). `false` by default, so a block is
      interpreted as well as verified and the two modes are checked against each
      other without the block having to ask. That makes marking a parameterless
      procedure `entry` (see `isInterpretEntry`) mandatory: a block with none has
      nothing to interpret and says so rather than passing quietly. Set this `true`
      on a block that cannot be interpreted — its annotations are ones the
      interpreter cannot reproduce (see below), or its program never reaches Core.
    - `skipLaurelInterpreter` — skip the standalone Laurel interpreter path
      (`Strata.Laurel.Interpreter.evalProgram`, driven directly on the
      Laurel program without going through Core). `false` by default, like the
      Core path, so a block is run by both interpreters and the verifier, all held
      to the same annotations. Like the Core path it requires a parameterless
      `entry` procedure, so a block with none says `skipLaurelInterpreter := true`.
    - `skipCortexInterpreter` — skip the Cortex interpreter path (Laurel → Cortex,
      run by `Cortex.interpretLaurel`). Unset by default, which runs it whenever the
      Core or the Laurel interpreter runs: a block that one interpreter can run is
      one Cortex should run too. A block that runs it needs a parameterless `entry`
      procedure and is held to the same annotations. The Core program that Cortex
      emits for the block is type-checked as well (`checkCortexCFGTypes`). Where
      Cortex does not yet do what the block expects, the block records that with a
      `// current cortex-interpret: <reason>` line rather than skipping the path;
      see `parseKnownFailures`.    - `skipCortexVerification` — skip the verification through Cortex, which runs with the
      verifier, for a block on a feature Cortex does not have.
    - `skipCortexCoreCheck` — skip that type check, for a block whose Cortex program
      the translation to Core does not support yet, such as one with arrays. -/
public structure MultiplePathTestOptions where
  skipVerification : Bool := false
  skipCoreInterpreter : Bool := false
  skipLaurelInterpreter : Bool := false
  skipCortexInterpreter : Option Bool := none
  skipCortexVerification : Bool := false
  skipCortexCoreCheck : Bool := false
  deriving Inhabited

/-- Whether `testLaurelExecution` skips the Cortex interpreter path: as the block says, or,
when it does not say, exactly when it skips both other interpreters. -/
public def MultiplePathTestOptions.skipsCortex (paths : MultiplePathTestOptions) : Bool :=
  paths.skipCortexInterpreter.getD (paths.skipCoreInterpreter && paths.skipLaurelInterpreter)

/-- Run the full Laurel pipeline (translate + resolve + verify) on a
    `#strata`-parsed program and check its diagnostics against the block's inline
    `// ^^^ kind: message` annotations: with annotations, assert an exact match;
    without them, expect no diagnostics.

    This is the **verification-only** entry point — it never runs the concrete
    interpreter, even when the program marks a procedure `entry`; use
    `testLaurelExecution` for that. Keeping verification standalone lets a test
    carry verifier-only annotations (a precondition or invariant that "does not
    hold"/"could not be proved" over all inputs, a symbolic division-by-zero
    check) without reproducing them under concrete execution.

    The program is verified through Cortex as well (`Cortex.verifyLaurel`, as
    `cortexVerifyBinary` does), held to the same annotations, unless the block
    records that this does not yet hold with a `// current cortex-verify: <reason>`
    line; see `parseKnownFailures`.

    `options`, `showLocations`, `showSnippet`, and `debug` behave as in
    `testLaurelExecution`; `skipCortexVerification` as in `MultiplePathTestOptions`. -/
public def testLaurelVerification (block : SourcedProgram)
    (options : LaurelVerifyOptions := defaultLaurelTestOptions)
    (showLocations : Bool := false) (showSnippet : Bool := false)
    (debug : Bool := false) (skipCortexVerification : Bool := false) : IO Unit := do
  let annotations := parseAnnotations block.source
  let knownFailures ← parseKnownFailures block.source
  if knownFailures.any (·.label != "cortex-verify") then
    throw <| IO.userError
      "testLaurelVerification: the block records a `// current cortex-…` failure of a path \
       that only testLaurelExecution runs. Remove the line."
  runVerifyPath block options annotations knownFailures skipCortexVerification showLocations
    showSnippet debug

/-- Check the Core program that Cortex emits for `program`. When Cortex accepts
the program, the translation to Core has to succeed and the Core program, whose
procedure bodies are CFGs, has to type-check. A program that does not parse or
resolve, or that Cortex does not accept, is left to the path that reports it.
The error thrown carries the message of the failed translation or type check. -/
private def checkCortexCFGTypes (program : StrataDDM.Program)
    (options : Laurel.LaurelTranslateOptions) : IO Unit := do
  let .ok laurelProgram :=
    Laurel.TransM.run (Strata.Uri.file "<#strata>") (Laurel.parseProgram program) | return
  let (some cortex, _) := Cortex.toCortex options laurelProgram | return
  -- The monolithic and per-field routes are checked. The heap-API route remains abstract and is
  -- checked separately by its own tests.
  for route in [Cortex.HeapRoute.monolithic, .perField] do
    match Cortex.toCoreProgram cortex (route := route) with
    | .error e =>
      throw (IO.userError
        s!"cortex-cfg ({repr route}): translation to Core with CFG bodies failed: {e}")
    | .ok core =>
      if let .error e := Core.typeCheck .quiet core then
        throw (IO.userError s!"cortex-cfg ({repr route}): Core type checking failed: {e}")

/-- Translate a `#strata`-parsed Laurel program to Cortex and check the
diagnostics of the translation against the inline annotations, as
`testLaurelVerification` does for the Laurel pipeline. It pins what Cortex
rejects, and needs no `entry` procedure. For a program that Cortex accepts it
also checks the Core program, as `checkCortexCFGTypes` describes. -/
public def testCortexTranslation (block : SourcedProgram) : IO Unit := do
  let options := defaultLaurelTestOptions.translateOptions
  runAndCheck block (label := "cortex") fun program => do
    return (Cortex.toCortex options (← translateLaurel program)).2.toArray
  checkCortexCFGTypes block.program options

/-- Print the named procedures of the Core program with CFG bodies that Cortex
translates a `#strata`-parsed Laurel program to, then the result of
type-checking that program. -/
public def printCortexCoreCFG (block : SourcedProgram) (procs : List String) : IO Unit := do
  let laurelProgram ← translateLaurel block.program
  let core ← match Cortex.translate {} laurelProgram with
    | (some core, _) => pure core
    | (none, messages) =>
      let reasons := "; ".intercalate (messages.map fun m => s!"[{m.kind}] {m.message}")
      throw (IO.userError s!"cortex-cfg: translation to Core with CFG bodies failed: {reasons}")
  -- The program is printed whole, so that its types and functions are in scope
  -- for the printer, and only the named procedures are kept: each runs from its
  -- `procedure <name> (` line to the `};` that closes it.
  let mut keep := false
  for line in (toString (Std.format core)).splitOn "\n" do
    if procs.any (fun p => line.startsWith s!"procedure {p} (") then keep := true
    if keep then IO.println line
    if line == "};" then keep := false
  match Core.typeCheck .quiet core with
  | .ok _ => IO.println "type check: ok"
  | .error e => IO.println s!"type check: {e}"

/-- Run a `#strata`-parsed program through the execution paths selected by
    `paths`, checking each enabled path against the block's inline
    `// ^^^ kind: message` annotations: with annotations, assert an exact match;
    without them, expect no diagnostics.

    With the default `paths` this runs **two** modes: the verifier, and — when the
    program marks a parameterless procedure `entry` — the concrete Core
    interpreter, held to the *same* annotations as the verifier. That is an exact
    match: every annotation must fire in both modes, so the interpreter is not
    allowed to report fewer diagnostics than the annotations expect. Running one
    set of annotations through both keeps the two honest against each other — a
    deterministic `assert`/postcondition failure must surface identically whether
    proved false by SMT or hit at runtime.

    Because the interpreter is strict, a block whose negative cases are
    verifier-only (they cannot reproduce on the single concrete path the
    interpreter walks) must set `skipCoreInterpreter := true`: mixing
    verifier-only annotations into an interpreter run would make the interpret
    path fail on the un-fired annotations. Typical cases are a precondition or
    invariant that "does not hold"/"could not be proved" over all inputs and a
    symbolic division-by-zero check.

    **Known limitation — wording must agree across both paths.** An annotation's
    message is matched as a substring against *both* paths' diagnostics, but the
    verifier and the interpreter can word the *same* failing assert differently:
    the verifier distinguishes "does not hold" from "could not be proved" based
    on the SMT outcome (see `Core/Verifier.lean`), whereas the interpret path
    always renders a concretely-failed assert as "{summary} does not hold". So an
    assert that the verifier reports as "could not be proved" (e.g. one reachable
    only through a loop head with a weak invariant) cannot be annotated to match
    both paths at once. For now such a case sets `skipCoreInterpreter := true` —
    keep it verification-only. (Unifying the two wordings in the matcher is
    possible but deliberately not done here.)

    Multiple preconditions at a single call site are each reported independently,
    matching the verifier: `mkPreChecks` emits one `Assert` per precondition at
    the *same* call-site source position, and each failure carries its own
    metadata.

    If the program marks no `entry` the interpreter has nothing to run, which is an
    error: mark one, or opt out with `skipCoreInterpreter := true`. A silent skip
    would let a block lose its interpreter coverage without anything noticing.

    The standalone Laurel interpreter (`Evaluator.evalProgram`, driven directly
    on the Laurel program without going through Core) is a third path, on by
    default and held to the *same* annotations. Like the Core path it requires a
    parameterless `entry` procedure and throws if none is marked, so a block that
    cannot be interpreted says `skipLaurelInterpreter := true` as well.

    `options` defaults to `defaultLaurelTestOptions` (quiet verifier, default
    solver). Pass an explicit value to override the solver, timeout, etc. — for
    example, `(options := { verifyOptions := { .quiet with solver := "z3" } })`.

    Succeeds silently by default; the inline `// ^^^` annotations assert
    correctness. Set `showLocations := true` to echo each diagnostic's
    file-relative `line:col` range (so a `#guard_msgs` golden can pin the
    localization), and `showSnippet := true` to also append the snippet-relative
    range. (Failure reports always use the file-relative format regardless.) -/
public def testLaurelExecution (paths : MultiplePathTestOptions := {}) (block : SourcedProgram)
    (options : LaurelVerifyOptions := defaultLaurelTestOptions)
    (showLocations : Bool := false) (showSnippet : Bool := false)
    (debug : Bool := false) : IO Unit := do
  let annotations := parseAnnotations block.source
  let knownFailures ← parseKnownFailures block.source
  if knownFailures.any (·.label == "cortex-resolve") then
    throw <| IO.userError
      "testLaurelExecution: the block records a `// current cortex-resolve:` failure of a path \
       that only testLaurelResolution runs. Remove the line."
  if paths.skipVerification && paths.skipCoreInterpreter && paths.skipLaurelInterpreter &&
      paths.skipsCortex then
    throw <| IO.userError
      "testLaurelExecution: all paths are skipped (skipVerification, \
       skipCoreInterpreter, skipLaurelInterpreter, and skipCortexInterpreter are all \
       true), so nothing would run."
  if !paths.skipVerification then
    runVerifyPath block options annotations knownFailures paths.skipCortexVerification
      showLocations showSnippet debug
  else if knownFailures.any (·.label == "cortex-verify") then
    throw <| IO.userError
      "testLaurelExecution: the block records a `// current cortex-verify:` failure, but \
       sets skipVerification, so nothing checks it. Remove the line."
  if !paths.skipCoreInterpreter then
    -- Drive the interpret path. The runner returns `none` when nothing is marked
    -- `entry`, which is a mis-setup: this path is on by default, so a block that
    -- cannot be interpreted has to say so with `skipCoreInterpreter := true`.
    match ← runLaurelInterpretRaw block.program with
    | some dms =>
      let actual := renderSnippetLocal block.basePos block.source dms
      if debug then
        IO.println s!"[debug interpret] {actual.size} diagnostic(s):"
        for d in actual do
          IO.println s!"  {formatDiagnostic block d (showSnippet := true)}"
      -- Strict: `requireAllAnnotationsFire` defaults to `true`, so the interpreter
      -- must fire every annotation, exactly like the verifier.
      checkAgainstAnnotations block "interpret" annotations actual
        (showLocations := showLocations) (showSnippet := showSnippet)
    | none =>
      throw <| IO.userError
        "testLaurelExecution: no `entry` procedure is marked, so the interpreter has \
         nothing to run. Mark a parameterless procedure `entry`, or say \
         `skipCoreInterpreter := true` if this block cannot be interpreted."
  if paths.skipsCortex then
    if knownFailures.any (·.label != "cortex-verify") then
      throw <| IO.userError
        "testLaurelExecution: the block records a `// current cortex-…` failure, but \
         skips the Cortex interpreter path, so nothing checks it. Remove the line."
  else
    checkCortexLeg block "cortex-interpret" knownFailures annotations
      (runCortexInterpretRaw block.program)
      (throw <| IO.userError
        "testLaurelExecution: the Cortex interpreter path runs but no `entry` procedure \
         is marked, so it has nothing to run.")
      debug showLocations showSnippet
    if paths.skipCortexCoreCheck then
      if knownFailures.any (·.label == "cortex-cfg") then
        throw <| IO.userError
          "testLaurelExecution: the block records a `// current cortex-cfg:` failure, but \
           sets skipCortexCoreCheck, so nothing checks it. Remove one of the two."
    else
      checkCortexThrowingLeg block "cortex-cfg" knownFailures
        (checkCortexCFGTypes block.program options.translateOptions)
  if !paths.skipLaurelInterpreter then
    -- Standalone Laurel interpreter path, checked against the same annotations.
    -- Like the Core path above, `none` means nothing is marked `entry`; with
    -- the interpreter explicitly requested that is a mis-setup.
    match ← runLaurelEvalRaw block.program with
    | some dms =>
      let actual := renderSnippetLocal block.basePos block.source dms
      if debug then
        IO.println s!"[debug laurel-interpret] {actual.size} diagnostic(s):"
        for d in actual do
          IO.println s!"  {formatDiagnostic block d (showSnippet := true)}"
      -- Strict, exactly like verify/interpret: every annotation must fire.
      checkAgainstAnnotations block "laurel-interpret" annotations actual
        (showLocations := showLocations) (showSnippet := showSnippet)
    | none =>
      throw <| IO.userError
        "testLaurelExecution: skipLaurelInterpreter is false but no `entry` procedure \
         is marked, so the Laurel interpreter has nothing to run."

/-- Path to the directory for intermediate files, inside the build directory.
    Resolved from the current working directory so it works on any machine. -/
public def buildDir : IO String := do
  let cwd ← IO.currentDir
  return s!"{cwd}/.lake/build/intermediatePrograms/"

public def testLaurelKeepIntermediates (block : SourcedProgram) : IO Unit := do
  let dir ← buildDir
  runAndCheck block (runLaurelPipelineRaw · { translateOptions := { keepAllFilesPrefix := dir}})

/-- Like `testLaurelVerification` but skips SMT verification
    (translate + resolve only). Use when the test only cares about resolution,
    not the verifier — e.g. "shadowing in nested blocks is OK", or asserting a
    specific resolution error without the verifier surfacing unrelated noise.

    The diagnostics of Cortex for the resolved program (`Cortex.checkLaurel`) are held to the same
    annotations, unless the block says `skipCortexResolution := true`, or records that this does not
    yet hold with a `// current cortex-resolve: <reason>` line; see `parseKnownFailures`.

    As with `testLaurelVerification`, succeeds silently by default; `showLocations := true`
    echoes each diagnostic's file-relative `line:col` range and
    `showSnippet := true` appends the snippet-relative range. -/
public def testLaurelResolution (block : SourcedProgram)
    (showLocations : Bool := false) (showSnippet : Bool := false)
    (skipCortexResolution : Bool := false) : IO Unit := do
  runAndCheck block runLaurelResolutionRaw (label := "resolve")
    (showLocations := showLocations) (showSnippet := showSnippet)
  let knownFailures ← parseKnownFailures block.source
  if knownFailures.any (·.label != "cortex-resolve") then
    throw <| IO.userError
      "testLaurelResolution: the block records a `// current cortex-…` failure of a path \
       that only testLaurelExecution or testLaurelVerification runs. Remove the line."
  if skipCortexResolution then
    if knownFailures.any (·.label == "cortex-resolve") then
      throw <| IO.userError
        "the block records a `// current cortex-resolve:` failure, but skips the Cortex \
         resolution, so nothing checks it. Remove the line."
    return
  checkCortexLeg block "cortex-resolve" knownFailures (parseAnnotations block.source)
    (some <$> runCortexResolutionRaw block.program) (pure ()) false showLocations showSnippet

end StrataTest.Util
