/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Lean.Parser.Extension
public import Strata.Cli.Framework
public import Strata.Cli.VerifyOptions
-- Installs the verifier of `--vcgen lean-comp|lean-step` that `Core.verifyProgram` calls.
import Strata.Cli.LeanVCGen
-- `loadEnv`, the environment of the Lean modes.
import Strata.Languages.Core.Monadic.LeanVCGen.Runtime
public import Strata.Cli.DialectCommands
public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core.IncrementalSolve
public import Strata.Languages.Core.SarifOutput
public import Strata.Pipeline.Context
public import Strata.Transform.ProcedureInlining
public import Strata.Transform.MigrateDeclOrderText
public import Strata.Backends.CBMC.GOTO.CoreToCProverGOTO
public import StrataDDM.Util.IO
public import Strata.SimpleAPI
public import StrataDDM.BuiltinDialects
public meta import Strata.Cli.Framework
public meta import Strata.Cli.VerifyOptions
public meta import Strata.Cli.DialectCommands
public meta import Strata.Languages.Core
public meta import Strata.Languages.SMT.DDMTransform.Parse

public section

open Strata
open StrataDDM.Elab (LoadedDialects)

open Core (VerifyOptions VerboseMode VerificationMode CheckLevel)

namespace Strata.Cli

/-- Parse already-read Strata program text via the DDM API. Returns the parsed
    program and the input context (for source location resolution). Throws an
    `IO.userError` with formatted diagnostics on parse failure, and a separate
    error if the text defines a dialect rather than a program. -/
private def parseStrataProgram (fm : StrataDDM.DialectFileMap) (file text : String)
    : IO (StrataDDM.Program × Lean.Parser.InputContext) := do
  let displayPath := StrataDDM.Util.displayName file
  let inputCtx := Lean.Parser.mkInputContext text displayPath
  match ← StrataDDM.readStrataText fm displayPath text.toUTF8 with
  | .program pgm => pure (pgm, inputCtx)
  | .dialect _ =>
    throw (IO.userError s!"Expected a program file, got a dialect: {file}")

/-- Read and parse a Strata program file via the DDM API: `parseStrataProgram`
    on the file's contents. -/
def readStrataProgram (fm : StrataDDM.DialectFileMap) (file : String)
    : IO (StrataDDM.Program × Lean.Parser.InputContext) := do
  parseStrataProgram fm file (← StrataDDM.Util.readInputSource file)

/-- `parseStrataProgram` on the text `text` of `file`, already read, hinting at heap
    spellings on parse failure. The heap spellings are grammar tokens in every mode. With
    `heapApi` off, a parse error naming one gets a hint; the text may well declare the name —
    the parse fails on the token itself — so the hint suggests quoting it. When the hint does
    not fire, the original exception passes through untouched. -/
def parseStrataProgramHinted (fm : StrataDDM.DialectFileMap) (file text : String)
    (heapApi : Bool) : IO (StrataDDM.Program × Lean.Parser.InputContext) := do
  try parseStrataProgram fm file text
  catch e =>
    if heapApi then throw e else
    let base := Strata.Message.fromString (toString e)
    let hinted := Core.Heap.Hosting.withHostedHint { decls := [] } base (parsing := true)
    if toString hinted.message == toString base.message then throw e
    else throw (IO.userError (toString hinted.message))

/-- `readStrataProgram` with the hint of `parseStrataProgramHinted`. Only the parse is
    hinted: a failure to read the file is never hinted. -/
private def readStrataProgramHinted (fm : StrataDDM.DialectFileMap) (file : String)
    (heapApi : Bool) : IO (StrataDDM.Program × Lean.Parser.InputContext) := do
  parseStrataProgramHinted fm file (← StrataDDM.Util.readInputSource file) heapApi

/-! Canonical phase names (`AbstractedPhase.name`) for the passes supported
    by the `transform` command. The CLI's help text and pass dispatch use
    these instead of string literals, so they cannot drift from the
    registry in `Strata.Languages.Core`. -/

private def inlineProceduresPass : String := Strata.Core.passInlineAll.phase.name
private def insertLoopInvariantAssertsPass : String := Strata.Core.passInsertLoopInvariantAsserts.phase.name
private def loopElimPass : String := Strata.Core.passLoopElim.phase.name
private def callElimPass : String := Strata.Core.passCallElim.phase.name
private def cfgLoopElimPass : String := Strata.Core.passCFGLoopElim.phase.name
private def filterProceduresPass : String := (Strata.Core.passFilterProcedures []).phase.name
private def removeIrrelevantAxiomsPass : String := (Strata.Core.passRemoveIrrelevantAxioms []).phase.name

private def validPasses : String := String.intercalate ", " [
  inlineProceduresPass, insertLoopInvariantAssertsPass, loopElimPass,
  callElimPass, cfgLoopElimPass, filterProceduresPass, removeIrrelevantAxiomsPass]

/-- A single transform pass together with the `--procedures`/`--functions`
    that were specified immediately after it on the command line. -/
private structure PassConfig where
  name : String
  procedures : List String := []
  functions : List String := []
deriving Inhabited

/-- The pipeline `verify` runs (`none` = the default order) together with any notes to print
    before verification.

    A resolver sets `notes` to report a difference between the pipeline it returned and the one
    the caller asked for, such as the checks added for what a registered pipeline assumes of its
    input. -/
structure PipelineChoice where
  pipeline : Option (Core.ValidatedPipeline Core.ProgramFactSet.empty) := none
  notes : List String := []

/-- The refusal of `--vcgen` passed together with `flag` (`--phases`, or a resolver's own flag
    such as `--pipeline`): each run chooses its Core pipeline in exactly one way, and both flags
    choose it. -/
def vcgenConflict (flag : String) : String :=
  s!"--vcgen and {flag} both choose the Core pipeline of the run: pass one. --vcgen selects the \
    default order of a VC generator; {flag} names the pipeline itself."

/-- `vcgenConflict flag` when the flags hold both `--vcgen` and the flag named `name`. -/
def vcgenConflictOf (pflags : ParsedFlags) (name : String) : Option String :=
  if (pflags.getString "vcgen").isSome && (pflags.getString name).isSome then
    some (vcgenConflict s!"--{name}")
  else none

/-- A binary's answer to which pipeline `verify` runs: the flags it accepts for choosing one,
    the phases it admits, and the resolution from the one to the other. The default value
    accepts `--phases`, which `--vcgen` may not accompany (`vcgenConflict`), and admits every
    phase Core defines. A binary keeping a registry of
    pipelines supplies a value that refuses a list it does not know and carries flags of its
    own, such as `--pipeline`. -/
structure PipelineResolver where
  /-- Extra `verify` flags this resolver accepts, added to the command's flag list so they
      appear in `--help` and parse like the built-in ones. -/
  extraFlags : List Flag := []
  /-- The pipeline to run, with whatever the run has to report about it, or a message to exit
      with. -/
  resolve : ParsedFlags → Core.VerifyOptions → Except String PipelineChoice :=
    fun pflags options =>
      match pflags.getString "phases" with
      | none => .ok {}
      | some names => do
        if let some msg := vcgenConflictOf pflags "phases" then throw msg
        let phases ← Strata.Core.resolvePhases (Strata.Core.nameablePhases options)
          (names.splitToList (· == ','))
          (hint := "Use --display-phases to see the available phases.") (options := options)
        let (vp, notes) ← Strata.Core.validatePipelineRepairing phases
        pure { pipeline := some vp, notes }
  /-- Every phase this resolver accepts a name for. `--display-phases` lists these, so a
      resolver overriding `resolve` states here what it will accept, or its help text and
      what it takes would drift apart. -/
  nameable : List Core.PipelinePhase := Strata.Core.nameablePhases
  /-- What this binary calls the flags that select and explain phases. -/
  flagNames : Core.PhaseFlagNames :=
    { select := "--phases", displayContracts := "--display-phase-contracts" }
  /-- Catalog to display when the hosted heap API is enabled: the stock catalog with the
      flag on, pinned at the default options — it feeds the `--display-phases` catalog
      only, while `resolve` accepts names against the run's actual options, so in a
      non-default `--vcgen` mode the display can differ from what `--phases` accepts.
      A resolver that replaces `nameable` with a vocabulary of its own should replace
      this catalog too, or its help text under `--heap-api` and what it takes would
      drift apart. -/
  nameableWithHeap : List Core.PipelinePhase :=
    Strata.Core.nameablePhases { Core.VerifyOptions.default with heapApi := true }

/-- The text `--display-phases` prints under `options`: the default order of `options`, then the
    phases the resolver accepts a name for that are not in it, by name, so the text cannot
    advertise less than `--phases` takes. -/
def displayPhasesFor (resolver : PipelineResolver) (options : Core.VerifyOptions) : String :=
  let dflt := Strata.Core.corePipelinePhases options
  let available := if options.heapApi then resolver.nameableWithHeap else resolver.nameable
  let extras := available.filter fun p =>
    !dflt.any fun d => Strata.Core.phaseName d == Strata.Core.phaseName p
  Strata.Core.displayPhasesText resolver.flagNames dflt (extras := extras)

/-- Walk the ordered flag entries and bind each `--procedures`/`--functions`
    to the most recent `--pass`. -/
private def buildPassConfigs (entries : Array (String × Option String))
    : IO (Array PassConfig) := do
  let mut configs : Array PassConfig := #[]
  for (flag, value) in entries do
    match flag with
    | "pass" => configs := configs.push { name := value.getD "" }
    | "procedures" =>
      let some cur := configs.back? | exitFailure "--procedures must appear after a --pass"
      let procs := (value.getD "").splitToList (· == ',')
      configs := configs.pop.push { cur with procedures := cur.procedures ++ procs }
    | "functions" =>
      let some cur := configs.back? | exitFailure "--functions must appear after a --pass"
      let fns := (value.getD "").splitToList (· == ',')
      configs := configs.pop.push { cur with functions := cur.functions ++ fns }
    | _ => pure ()
  return configs

/-- Translate a Strata Core program to CProver GOTO JSON: writes
    `<name>.symtab.json` and `<name>.goto.json`, which `symtab2gb` turns into a
    GOTO binary for CBMC. -/
def coreToGotoCommand (dialects : LoadedDialects) : Command where
  name := "coreToGoto"
  args := [ "file" ]
  flags := [
    includeFlag,
    { name := "output-dir", help := "Directory for the output files (default: the current directory).",
      takesArg := .arg "dir" },
    { name := "program-name",
      help := "Program name for the GOTO output and the output file names \
               (default: the input file name without `.core.st`).",
      takesArg := .arg "name" }]
  help := "Translate a Strata Core program (.core.st) to CProver GOTO JSON files."
  callback := fun v pflags => do
    let file := v[0]
    unless file.endsWith ".core.st" do
      exitCmdFailure "coreToGoto" s!"Expected a .core.st file, got {file}."
    let programName := (pflags.getString "program-name").getD
      (deriveBaseName [".core.st", ".st"] file)
    if programName.any "/" || programName.any ".." then
      exitCmdFailure "coreToGoto" "--program-name must be a simple file name without path separators."
    let dir := System.FilePath.mk ((pflags.getString "output-dir").getD ".")
    IO.FS.createDirAll dir
    let fm ← pflags.buildDialectFileMap dialects
    let (pgm, _) ← readStrataProgram fm file
    let symTabFile := dir / s!"{programName}.symtab.json"
    let gotoFile := dir / s!"{programName}.goto.json"
    try
      match ← CoreToGOTO.writeToGotoJsonResult (programName := programName)
          (symTabFileName := symTabFile.toString) (gotoFileName := gotoFile.toString) pgm with
      | .ok () => pure ()
      | .error (.inputError message) =>
        exitFailure s!"coreToGoto: {message}"
      | .error (.knownLimitation message) =>
        exitKnownLimitation s!"coreToGoto: {message}"
      | .error (.internalError message) =>
        exitInternalError s!"coreToGoto: {message}"
    catch e =>
      exitFailure s!"coreToGoto: {e}"
    IO.println s!"Written {symTabFile} and {gotoFile}"

def transformCommand (dialects : LoadedDialects) : Command where
  name := "transform"
  args := [ "file" ]
  flags := [
    includeFlag,
    { name := "heap-api", help := "Enable the Core heap API (default: off), as in `verify`.",
      takesArg := .arg "on|off" },
    { name := "migrate-decl-order",
      help := "Before the passes, migrate a program written when calls to later procedures \
        were accepted, as in `verify`, writing a warning for each procedure whose verdicts may \
        change." },
    { name := "split-func-blocks",
      help := "Before the passes, split each rec function block into the strongly connected \
        components of the references between its members, as in `verify`." },
    { name := "pass",
      help := s!"Transform pass to apply (repeatable, applied left to right). \
               Valid passes: {validPasses}. \
               --procedures and --functions after a --pass apply to that pass.",
      takesArg := .repeat "name" },
    { name := "procedures",
      help := s!"Comma-separated procedure names for the preceding --pass. \
               For {filterProceduresPass}: procedures to keep. \
               For {inlineProceduresPass}: procedures to inline.",
      takesArg := .repeat "procs" },
    { name := "functions",
      help := s!"Comma-separated function names for the preceding --pass (used by {removeIrrelevantAxiomsPass}).",
      takesArg := .repeat "funcs" }]
  help := "Apply one or more transforms to a Core program and print the result."
  callback := fun v pflags => do
    let file := v[0]
    let passConfigs ← buildPassConfigs pflags.entries
    if passConfigs.isEmpty then
      exitFailure s!"No --pass specified. Valid passes: {validPasses}."
    let fm ← pflags.buildDialectFileMap dialects
    let heapApi ← parseHeapApiFlag pflags false
    -- Read and parse the Core program
    let (pgm, ictx) ← readStrataProgramHinted fm file heapApi
    let options := { Core.VerifyOptions.default with
      migrateDeclOrder := pflags.getBool "migrate-decl-order"
      splitFuncBlocks := pflags.getBool "split-func-blocks" }
    match Strata.strataProgramToCore pgm ictx (heapApi := heapApi) (options := options) with
    | .error msg =>
      exitFailure msg
    | .ok initProgram =>
      -- `strataProgramToCore` splits and migrates a heap source before elaborating it.
      let initProgram := if heapApi then initProgram
        else initProgram.migrateDeclOrder options ictx.fileMap
      -- Validate and convert pass configs to TransformPass values, after type checking
      -- (`transformPrefix`).
      let mut passes : List Core.PipelinePhase := Strata.Core.transformPrefix
      for pc in passConfigs do
        if pc.name == inlineProceduresPass then
          if pc.procedures.isEmpty then
            passes := passes ++ [Strata.Core.passInlineAll]
          else
            passes := passes ++ [Strata.Core.passInlineMatching pc.procedures]
        else if pc.name == insertLoopInvariantAssertsPass then
          passes := passes ++ [Strata.Core.passInsertLoopInvariantAsserts]
        else if pc.name == loopElimPass then
          passes := passes ++ [Strata.Core.passLoopElim]
        else if pc.name == callElimPass then
          passes := passes ++ [Strata.Core.passCallElim]
        else if pc.name == cfgLoopElimPass then
          passes := passes ++ [Strata.Core.passCFGLoopElim]
        else if pc.name == filterProceduresPass then
          if pc.procedures.isEmpty then
            exitFailure s!"{filterProceduresPass} requires --procedures"
          passes := passes ++ [Strata.Core.passFilterProcedures pc.procedures]
        else if pc.name == removeIrrelevantAxiomsPass then
          if pc.functions.isEmpty then
            exitFailure s!"{removeIrrelevantAxiomsPass} requires --functions"
          passes := passes ++ [Strata.Core.passRemoveIrrelevantAxioms pc.functions]
        else
          exitFailure s!"Unknown pass '{pc.name}'. Valid passes: {validPasses}."
      -- Run all passes in a single CoreTransformM chain so fresh variable
      -- counters accumulate and cached analyses are reused across passes.
      match ← (Strata.Core.runTransforms initProgram passes).toBaseIO with
      | .ok (program, state) =>
        for w in state.warnings do IO.eprintln s!"[warning] {w.message}"
        IO.print (Core.formatProgram program)
      | .error e => exitFailure s!"Transform failed: {e}"

/-- `strata migrateDeclOrder`: the text of a Core program migrated as by
    `--migrate-decl-order` (`Core.migrateDeclOrderFile`), with its comments and layout, on
    standard output or in the `--output` file, and the migration's warnings on standard error.
    The source ranges of the parse are offsets into the file as read, so the output and the
    warnings' positions are computed on the text without normalized line endings. -/
def migrateDeclOrderCommand (dialects : LoadedDialects) : Command where
  name := "migrateDeclOrder"
  args := [ "file" ]
  flags := [
    includeFlag,
    { name := "heap-api", help := "Read the program as `verify --heap-api on` does (default: off).",
      takesArg := .arg "on|off" },
    { name := "output",
      help := "Write the migrated program to this file (default: standard output).",
      takesArg := .arg "file" }]
  help := "Migrate a Core program written when calls to later procedures were accepted, as \
    `--migrate-decl-order` does, and print its text with its comments and layout. The \
    migration's warnings go to standard error."
  callback := fun v pflags => do
    let file := v[0]
    let fm ← pflags.buildDialectFileMap dialects
    let heapApi ← parseHeapApiFlag pflags false
    let text ← StrataDDM.Util.readInputSource file
    let (pgm, ictx) ← parseStrataProgramHinted fm file text heapApi
    let reparse (t : String) : IO StrataDDM.Program := do
      return (← parseStrataProgram fm file t).1
    match ← Core.migrateDeclOrderFile reparse pgm text ictx.fileName heapApi with
    | .error msg => exitFailure s!"migrateDeclOrder: {msg}"
    | .ok (out, warnings) =>
      for w in warnings do IO.eprintln w
      match pflags.getString "output" with
      | some path => IO.FS.writeFile path out
      | none => IO.print out

/-- A rejected `--phases` list gets a pointer to the contract table, which is where the
    reason lives: the table shows, per phase, which requirement went unmet. An unknown phase
    name is a different problem and already carries its own hint, so it is left alone, as is
    `--phases` refused for coming with `--vcgen`; a command that offers no contracts flag adds
    nothing. -/
private def withContractsHint (resolver : PipelineResolver) (pflags : ParsedFlags)
    (msg : String) : String :=
  let flag := resolver.flagNames.displayContracts
  if (pflags.getString "phases").isSome && !flag.isEmpty
      && !msg.startsWith "Unknown phase name" && (vcgenConflictOf pflags "phases").isNone then
    msg ++ s!"\n\nTo see where each phase's requirements are met across this order, run {flag}."
  else msg

/-- What `verify --phases` with no input file reports for the flags `pflags` and the options
    `opts` they parse to: the lines it prints when the order composes and the options apply to
    it; otherwise the refusal a run of the same flags on an input file gives, from
    `resolver.resolve` or from `vcgenFlagIssues`. -/
def phasesReport (resolver : PipelineResolver) (pflags : ParsedFlags)
    (opts : Core.VerifyOptions) : Except String (List String) := do
  let choice ← (resolver.resolve pflags opts).mapError (withContractsHint resolver pflags)
  let issues := vcgenFlagIssues opts (choice.pipeline.map (·.phases))
  unless issues.isEmpty do throw (String.intercalate "\n" issues)
  let verdict := match choice.pipeline with
    | none => "This is the default order."
    | some vp => s!"This order composes: {", ".intercalate (vp.phases.map Strata.Core.phaseName)}"
  return choice.notes ++ [verdict]

/-- The last line `verify` prints for the results of a run, and the code it exits with
    (`none` for 0). A result counts as passed when `Core.VCResult.passes` holds. The code is
    given by the first of these cases that holds:
    1. every result passes, even when a check of a passing result returned an SMT error (such as
       the validity check of a satisfied cover): 0;
    2. some check hit an encoding failure, a solver crash or an SMT error, or the back end
       returned no result for some check while the run did not stop
       (`VCResult.isMissingResult`): `internalError`;
    3. some checked result neither passed nor timed out, such as an assertion that can be false,
       a cover that is not satisfied or not shown reached, or, in a bug-finding mode, an
       unreachable assertion, even when it is the only finding: `failuresFound`;
    4. the run stopped at its first error and left some goals not checked, whatever the goal it
       stopped at reads at the end (a pass or a timeout included): `failuresFound`;
    5. every result passed or timed out: 0.
    The summary counts the goals not checked on their own, not as failures, and says so when the
    run stopped and no checked goal failed. With `checkOnly`, the run solved nothing. -/
def verifySummary (vcResults : Array Core.VCResult) (checkOnly : Bool) :
    String × Option UInt8 :=
  if vcResults.all Core.VCResult.passes then
    (if checkOnly then "Skipping verification." else Core.passedSummaryLine vcResults,
      none)
  else
    let provedGoalCount := (vcResults.filter Core.VCResult.passes).size
    let notCheckedCount := (vcResults.filter Core.VCResult.isNotChecked).size
    let failedGoalCount := (vcResults.filter (!·.passes)).size - notCheckedCount
    let hasImplError := vcResults.any fun r =>
      r.isImplementationError || r.hasSMTError || r.isMissingResult
    let hasFailure := vcResults.any fun r =>
      !r.passes && !r.isTimeout && !r.isImplementationError && !r.hasSMTError &&
        !r.isNotChecked
    let stopped := vcResults.any fun r => r.isNotChecked && !r.isMissingResult
    let notChecked := if notCheckedCount == 0 then ""
      else if stopped && failedGoalCount == 0 && !hasImplError then
        s!", {notCheckedCount} not checked (no checked goal failed)"
      else s!", {notCheckedCount} not checked"
    (s!"Finished with {provedGoalCount} goals passed, {failedGoalCount} failed{notChecked}.",
      if hasImplError then some ExitCode.internalError
      else if hasFailure || stopped then some ExitCode.failuresFound
      else none)

/-- The exit code of a `verify` run with results `rs` (`verifySummary`), or `none` for success. -/
def verifyExitCode (rs : Array Core.VCResult) : Option UInt8 :=
  (verifySummary rs (checkOnly := false)).2

/-- The `verify` command. `backendOf` gives the discharge and the sessions of the solver
    backend an invocation selects, both `none` to use Core's own discharge and local solver
    processes; the discharge uses Core's own default when both are `none`. -/
def verifyCommand (dialects : LoadedDialects)
    (extraFlags : List Flag := [])
    (checkOptions : Core.VerifyOptions → ParsedFlags → List String := fun _ _ => [])
    (resolver : PipelineResolver := {})
    (backendOf : ParsedFlags → Core.VerifyOptions →
      Option Core.MkDischargeFn × Option Core.IncrementalSolve.SessionFactory) :
    Command where
  name := "verify"
  args := [ "file" ]
  flags := includeFlag :: verifyOptionsFlags ++ extraFlags ++ resolver.extraFlags ++ [
    { name := "heap-api", help := "Enable the Core heap API (default: off). \
        Reserves the heap vocabulary (Heap, Ref, Field, Locs, Heap.read, ...) for \
        the API and installs its concrete definitions, under every --vcgen mode. \
        The heap's generated tables are Core Maps: --use-array-theory gives them \
        (and the program's own Maps) the extensional array encoding, which decisive \
        heap counterexamples and the per-field frames need; without it those \
        verdicts degrade to unknown. \
        The per-field layout (--phases ...,perFieldModel,...) is experimental: its \
        lowering is unproved, and a counterexample on an obligation it touches is \
        never confirmed, so such failures are reported unknown.",
      takesArg := .arg "on|off" },
    { name := "phases", help := "Run these phases, in this order (comma-separated). \
        symExec:MODE sets the merge mode of symbolic execution, as --vcgen symexec:MODE does; \
        commonSubexprElim:minTreeSize=N runs that phase only on a program with an expression \
        whose tree has more than N nodes. Without a file, report whether they compose.", takesArg := .arg "names" },
    { name := "display-phases", help := "Print the phases available and the default order." },
    { name := "display-phase-contracts",
      help := "Print what each phase requires, delivers and preserves." },
    { name := "check", help := "Process up until SMT generation, but don't solve." },
    { name := "type-check", help := "Exit after semantic dialect's type inference/checking." },
    { name := "parse-only", help := "Exit after DDM parsing and type checking." },
    { name := "output-format", help := "Output format (only 'sarif' supported).", takesArg := .arg "format" },
    { name := "procedures", help := "Verify only the specified procedures (comma-separated).", takesArg := .arg "procs" }]
  help := "Verify a Strata program file (.core.st)."
  -- Both answer without a file to verify: one lists the phases, the other checks an order.
  reportFlags :=
    [("display-phases", fun pflags => do
        -- The default order of the options in effect, so the text follows `--vcgen`.
        let options ← parseVerifyOptions pflags { VerifyOptions.default with verbose := .quiet }
        IO.println (displayPhasesFor resolver options)),
     -- Tables the order asked for, so `#` marks a requirement that order leaves unmet; with no
     -- `--phases` it tables the default order, which is the one a caller is comparing against.
     ("display-phase-contracts", fun pflags => do
        if let some msg := vcgenConflictOf pflags "phases" then exitUserError msg
        let options ← parseVerifyOptions pflags { VerifyOptions.default with verbose := .quiet }
        let phases ← match pflags.getString "phases" with
          | none => pure (Strata.Core.corePipelinePhases options)
          | some names =>
            match Strata.Core.resolvePhases (Strata.Core.nameablePhases options)
                    (names.splitToList (· == ','))
                    (hint := "Use --display-phases to see the available phases.")
                    (options := options) with
            | .ok phases => pure phases
            | .error msg => exitUserError msg
        IO.println (Strata.Core.displayPhaseContractsText phases)),
     ("phases", fun pflags => do
        -- The same options the run would use, since a resolver may compare a list against
        -- the default order for the options in effect: reporting under different ones could
        -- accept a list the run then refuses.
        let opts ← parseVerifyOptions pflags { VerifyOptions.default with verbose := .quiet }
        match phasesReport resolver pflags opts with
        | .ok lines => lines.forM IO.println
        | .error msg => exitUserError msg)]
  callback := fun v pflags => do
    let file := v[0]
    let proceduresToVerify := pflags.getString "procedures" |>.map (·.splitToList (· == ','))
    let opts ← parseVerifyOptions pflags { VerifyOptions.default with verbose := .quiet }
      (inputFile := some file)
    let opts := { opts with
      checkOnly := pflags.getBool "check",
      typeCheckOnly := pflags.getBool "type-check",
      parseOnly := pflags.getBool "parse-only",
      proceduresToVerify := proceduresToVerify,
      outputSarif := opts.outputSarif || pflags.getString "output-format" == some "sarif" }
    let optionIssues := checkOptions opts pflags
    unless optionIssues.isEmpty do
      exitUserError (String.intercalate "\n" optionIssues)
    let (ownDischarge, mkSession) := backendOf pflags opts
    let choice ← match resolver.resolve pflags opts with
      | .ok c => pure c
      | .error msg => exitUserError (withContractsHint resolver pflags msg)
    let pipeline := choice.pipeline
    -- Checked against the pipeline that runs, since a resolver may return one that runs
    -- symbolic evaluation, and so reads the path cap, whatever `--vcgen` says.
    checkVCGenFlags opts (pipeline.map (·.phases))
    -- `--procedures` narrows verification by splicing `filterProcedures`, which only the
    -- default pipeline does. A caller-supplied pipeline is run exactly as given, so the
    -- filter would be silently dropped and the run would report procedures the caller did
    -- not ask about. Refuse the combination rather than mislead.
    if pipeline.isSome && proceduresToVerify.isSome then
      exitUserError <|
        s!"--procedures cannot be combined with {resolver.flagNames.select} or a named "
          ++ "pipeline: the supplied pipeline is run exactly as given, so the procedure "
          ++ "filter would be silently dropped. Omit --procedures, or run the default "
          ++ "pipeline, which applies it."
    -- Print notes only after the checks above, so a rejected run prints nothing.
    choice.notes.forM IO.println
    let fm ← pflags.buildDialectFileMap dialects
    let mode := if opts.profile then Strata.Pipeline.OutputMode.profile else .quiet
    let pctx ← Strata.Pipeline.PipelineContext.create (outputMode := mode)
    let (pgm, inputCtx) ← pctx.withPhase "parse" do
      readStrataProgramHinted fm file opts.heapApi
    println! s!"Successfully parsed."
      if opts.parseOnly then return
      if opts.typeCheckOnly then
        let ans := typeCheck inputCtx pgm opts
        match ans with
        | .error e =>
          println! f!"{e.formatRange (some inputCtx.fileMap) true} {e.message}"
          IO.Process.exit ExitCode.userError
        | .ok _ =>
          println! f!"Program typechecked."
          return
      -- A Lean environment the Lean modes cannot load (no `LEAN_PATH`, no toolchain, an
      -- executable that cannot run the interpreter, `.olean` files not built with this binary) is
      -- a user error. `loadEnv` caches the environment for the verification.
      if opts.vcgen.isLean then
        try discard Strata.LeanVCGen.loadEnv catch e => exitUserError s!"{e}"
      -- Full verification
      let vcResults ← try
        if pgm.dialect == "Boole" then
          throw <| IO.Error.userError "Boole dialect support requires the StrataBoole package"
        else
          Strata.Core.verify pgm inputCtx opts
            (pipeline := pipeline) (mkDischarge := ownDischarge) (pipelineCtx := pctx)
            (mkSession := mkSession)
      catch e =>
        println! f!"{e}"
        IO.Process.exit ExitCode.internalError
      if opts.outputSarif then
        let uri := Strata.Uri.file file
        let files := Map.empty.insert uri inputCtx.fileMap
        Core.Sarif.writeSarifOutput opts.checkMode files vcResults (file ++ ".sarif")
      for vcResult in vcResults do
        let posStr := Imperative.MetaData.formatFileRangeD vcResult.obligation.metadata (some inputCtx.fileMap)
        -- `formatOutcome` omits the counterexample model, so render it here,
        -- inline on the obligation line to keep one line per obligation for
        -- tools that parse this output.
        let modelFmt :=
          if vcResult.verbose >= .models && !vcResult.lexprModel.isEmpty then
            f!" {vcResult.modelHeading} {Std.format vcResult.lexprModel}"
          else f!""
        println! f!"{posStr} [{vcResult.obligation.label}]: \
                      {vcResult.formatOutcome}{modelFmt}"
      let (summary, exitCode?) := verifySummary vcResults opts.checkOnly
      println! summary
      if let some code := exitCode? then IO.Process.exit code

/-- A named solver backend: the `--solver` value it answers to and the discharge
    factory that handles verification queries for that solver. -/
structure SolverBackend where
  name : String
  /-- Extra `verify` flags this backend accepts. They are added to the command's flag
      list, so they appear in `--help` and parse like the built-in flags. -/
  extraFlags : List Flag := []
  /-- Returns one message per option this backend cannot apply in the given invocation
      (empty means every option is fine). -/
  checkOptions : Core.VerifyOptions → ParsedFlags → List String := fun _ _ => []
  /-- Builds the discharge factory for one invocation from its flags and the options of the
      run. A back end that keeps state across obligations, such as a connection they share,
      reads the run's worker count from these options. The options given to each discharge
      call are not enough: their `parallelWorkers` only counts the workers of that call, and
      other calls may run at the same time. -/
  mkDischarge : ParsedFlags → Core.VerifyOptions → Core.MkDischargeFn
  /-- The solvers `--incremental` walks the obligation tree with. Without them, or when this
      answers `none` for an invocation, every obligation goes through `mkDischarge`, as
      without `--incremental`. -/
  mkSession : Option (ParsedFlags → Option Core.IncrementalSolve.SessionFactory) := none

/-- The discharge and the sessions of the backend `--solver` selects, both `none` when no
    backend answers to it, which leaves Core its own discharge and local solver processes. -/
private def dispatchBackend (backends : List SolverBackend) (pflags : ParsedFlags)
    (options : Core.VerifyOptions) :
    Option Core.MkDischargeFn × Option Core.IncrementalSolve.SessionFactory :=
  match backends.find? (·.name == options.solver) with
  | none => (none, none)
  | some b => (some (b.mkDischarge pflags options), b.mkSession.bind (· pflags))

/-- Build one discharge factory for a run with options `runOptions` that picks a backend by
    the `--solver` value, falling back to the default process solver when none matches. -/
private def dispatchDischarge (backends : List SolverBackend) (pflags : ParsedFlags)
    (runOptions : Core.VerifyOptions) : Core.MkDischargeFn :=
  fun options counter tempDir vars md label termCache captured ctx =>
    match backends.find? (·.name == options.solver) with
    | some b =>
      b.mkDischarge pflags runOptions options counter tempDir vars md label termCache captured ctx
    | none   => Core.mkDischargeFn options counter tempDir vars md label termCache captured ctx

/-- A backend's `extraFlags` apply only when that backend is selected. Returns a
    message for each such flag that is set under a different `--solver`. -/
private def foreignBackendFlagIssues (backends : List SolverBackend) (solver : String)
    (pflags : ParsedFlags) : List String :=
  backends.flatMap fun b =>
    if b.name == solver then []
    else b.extraFlags.filterMap fun f =>
      if pflags.getBool f.name then some s!"--{f.name} only applies to --solver {b.name}" else none

def baseDialects : LoadedDialects :=
  StrataDDM.Elab.LoadedDialects.builtin
    |>.addDialect! Strata.Core
    |>.addDialect! Strata.smtReservedKeywordsDialect
    |>.addDialect! Strata.SMTCore
    |>.addDialect! Strata.SMT
    |>.addDialect! Strata.SMTResponse

structure CliFrontend where
  dialects : List StrataDDM.Dialect
  /-- The front end's commands, given the discharge factory for a run, which a command applies
      to the options it parsed for that run. -/
  group : (Core.VerifyOptions → Core.MkDischargeFn) → CommandGroup

/-- Build the command groups, wiring the solver-aware commands to dispatch over
    the given backends. -/
def buildCommandGroups (backends : List SolverBackend := [])
    (resolver : PipelineResolver := {}) (frontends : List CliFrontend := []) : List CommandGroup :=
  let dialects := frontends.foldl (init := baseDialects) fun ld f => f.dialects.foldl (·.addDialect! ·) ld
  let extraFlags := backends.flatMap (·.extraFlags)
  let mkDischargeOf := dispatchDischarge backends
  let checkOptions := fun (opts : Core.VerifyOptions) (pflags : ParsedFlags) =>
    foreignBackendFlagIssues backends opts.solver pflags ++
      ((backends.find? (·.name == opts.solver)).map (·.checkOptions opts pflags) |>.getD [])
  -- Commands that don't parse backend-specific flags use the empty-flag dispatch.
  let mkDischarge := mkDischargeOf {}
  [ { name := "Core"
      commands := [verifyCommand dialects extraFlags checkOptions resolver
                     (dispatchBackend backends),
                   transformCommand dialects, migrateDeclOrderCommand dialects,
                   coreToGotoCommand dialects, checkCommand dialects,
                   toIonCommand dialects,
                   printCommand dialects, diffCommand dialects]
      commonFlags := [includeFlag] } ] ++
  frontends.map (·.group mkDischarge)

/-- The commands as a flat list. It threads the resolver through to `buildCommandGroups`, so
    the `verify` command keeps its pipeline flags; a binary that builds its commands from this
    list would otherwise have an ungated `--phases`. -/
def buildCommandList (backends : List SolverBackend := [])
    (resolver : PipelineResolver := {}) (frontends : List CliFrontend := []) : List Command :=
  (buildCommandGroups backends resolver frontends).foldl (init := []) fun acc g => acc ++ g.commands

def buildCommandMap (backends : List SolverBackend := [])
    (resolver : PipelineResolver := {}) (frontends : List CliFrontend := []) :
    Std.HashMap String Command :=
  (buildCommandList backends resolver frontends).foldl (init := {}) fun m c => m.insert c.name c

private def expectedCommandNames : List String :=
  ["check", "coreToGoto", "diff", "migrateDeclOrder", "print", "toIon", "transform", "verify"]

private def commandNames (backends : List SolverBackend := []) : List String :=
  (buildCommandList backends).map (·.name) |>.mergeSort (· < ·)

-- A throwaway backend (reuses the default discharge factory) so the guards below
-- can exercise a non-empty registry without needing an external solver to build.
private def incrementalBackend : SolverBackend where
  name := "incremental"
  mkDischarge := fun _pflags _runOptions options counter tempDir vars md label termCache captured
      ctx =>
    Core.mkDischargeFn { options with incremental := true }
      counter tempDir vars md label termCache captured ctx

#guard commandNames [] == expectedCommandNames
#guard (buildCommandMap []).size == (buildCommandList []).length

-- Adding a backend does not change the exposed command set.
#guard (buildCommandMap [incrementalBackend]).size == (buildCommandMap []).size
#guard commandNames [incrementalBackend] == expectedCommandNames

-- A test-only backend with one extra flag, to exercise `foreignBackendFlagIssues`.
private def flagTestBackend : SolverBackend where
  name := "tb"
  extraFlags := [{ name := "tb-opt", help := "", takesArg := .arg "v" }]
  mkDischarge := fun _ _ => Core.mkDischargeFn

-- A backend flag set under a different `--solver` is rejected; under its own backend, allowed.
#guard foreignBackendFlagIssues [flagTestBackend] "other" (({} : ParsedFlags).insert "tb-opt" (some "x"))
  == ["--tb-opt only applies to --solver tb"]
#guard foreignBackendFlagIssues [flagTestBackend] "tb" (({} : ParsedFlags).insert "tb-opt" (some "x")) == []

/-- A test-only backend whose discharge reports, as its failure, the worker count of the run
    options it was built with. -/
private def runOptionsProbe : SolverBackend where
  name := "probe"
  mkDischarge := fun _ runOptions _ _ _ _ _ _ _ _ _ => fun _ _ _ _ _ _ _ =>
    pure (.error (.crash s!"{runOptions.parallelWorkers}"))

/-- The worker count `discharge` reports for one obligation sent with options of its own that
    say one worker, as a goal the `--incremental` walk sends alone is. -/
private def reportedRunWorkers (discharge : Core.MkDischargeFn) (callOptions : VerifyOptions) :
    IO String := do
  let ctx ← Strata.Pipeline.PipelineContext.create
  match ← discharge { callOptions with parallelWorkers := 1 } (← IO.mkRef 0) "." [] default ""
      none none ctx [] (Strata.SMT.Term.bool true) default false false [] [] with
  | .error (.crash m) => pure m
  | _ => pure "no report"

-- A backend is built with the run's options, parsed from the flags: both the `verify` command's
-- dispatch and the factory the front-end commands apply to the options they parse hand it the
-- `--parallel` count, not the count of the call that discharges one obligation.

/-- info: verify: 4; front end: 4 -/
#guard_msgs in
#eval show IO Unit from do
  let pflags : ParsedFlags :=
    (({} : ParsedFlags).insert "parallel" (some "4")).insert "solver" (some "probe")
  let opts ← parseVerifyOptions pflags
  let verify ← match (dispatchBackend [runOptionsProbe] pflags opts).1 with
    | some discharge => reportedRunWorkers discharge opts
    | none => pure "no backend"
  let frontEnd ← reportedRunWorkers (dispatchDischarge [runOptionsProbe] pflags opts) opts
  IO.println s!"verify: {verify}; front end: {frontEnd}"

-- A test-only resolver carrying a flag of its own, which is the shape a binary with a
-- registry of pipelines has.
private def flagTestResolver : PipelineResolver where
  extraFlags := [{ name := "pipeline", help := "", takesArg := .arg "name" }]

-- A public ordinary catalog gives callers the same phases that stock Core resolves.
example : ({} : PipelineResolver).nameable = Strata.Core.nameablePhases := rfl
#guard !(displayPhasesFor {} VerifyOptions.default).contains
  (Strata.Core.phaseName Strata.Core.passPerFieldModel)
#guard (displayPhasesFor {}
    { VerifyOptions.default with heapApi := true }).contains
  (Strata.Core.phaseName Strata.Core.passPerFieldModel)

-- A custom resolver may use a stock heap phase's name for a phase of its own. Its list
-- replaces the stock nameable phases; under `--heap-api` the display falls back to the
-- stock heap catalog unless the resolver also replaces `nameableWithHeap`.
private def sameNameResolver : PipelineResolver where
  nameable := [Core.modelPreservingPipelinePhase "perFieldModel" fun p => pure (false, p)]

#guard (displayPhasesFor sameNameResolver VerifyOptions.default).contains "perFieldModel"
#guard (displayPhasesFor sameNameResolver
    { VerifyOptions.default with heapApi := true }).contains "perFieldModel"

-- Checks the resolver's flag reaches `verify` through both builders.
private def verifyCommandFrom (map : Std.HashMap String Command) : Option Command := map["verify"]?

private def offersPipelineFlag (cmd : Command) : Bool := cmd.flags.any (·.name == "pipeline")

#guard ((buildCommandList [] flagTestResolver).find? (·.name == "verify")).map offersPipelineFlag
  == some true
#guard (verifyCommandFrom (buildCommandMap [] flagTestResolver)).map offersPipelineFlag
  == some true
#guard ((verifyCommandFrom (buildCommandMap [])).map offersPipelineFlag) == some false

def commandGroups : List CommandGroup := buildCommandGroups []
def commandList : List Command := buildCommandList []
def commandMap : Std.HashMap String Command := buildCommandMap []

end Strata.Cli

end -- public section
