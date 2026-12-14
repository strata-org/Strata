/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.Cli
public import StrataCortex.Implementation.Pipeline
public import StrataCortex.Implementation.Interpret

namespace Cortex.Cli

open Strata Strata.Cli

public section

def normalizeEntryName (s : String) : String :=
  ((s.replace "?static?" "?").replace "#" "_").replace "?" "_"

def resolveEntryByName (prog : Laurel.LaurelProgram) (entry : String) : Except String Laurel.Procedure :=
  match prog.staticProcedures.find? (·.name.text == entry) with
  | some p => .ok p
  | none =>
    let target := normalizeEntryName entry
    match prog.staticProcedures.filter (normalizeEntryName ·.name.text == target) with
    | [p] => .ok p
    | [] => .error s!"entry procedure '{entry}' not found"
    | ps => .error s!"entry procedure '{entry}' is ambiguous: {ps.map (·.name.text)}"

/-- `program` with a new entry procedure that calls the `--entry` target, and the target's name.
    A target without a body is rejected: a call to it returns default results, so the run
    would report nothing. -/
def selectLaurelEntry (program : Laurel.LaurelProgram) (entry : String)
    : Except String (Laurel.LaurelProgram × String) := do
  let name := (← resolveEntryByName program entry).name.text
  -- The harness calls the procedure of this name that takes no inputs.
  let callee? := program.staticProcedures.find? fun p => p.name.text == name && p.inputs.isEmpty
  if callee?.any (·.body.implementation.isNone) then
    throw s!"entry procedure '{name}' has no body"
  return (← Laurel.withEntryHarness program name, name)

def interpretFlags : List Flag :=
  [{ name := "fuel", help := "Maximum execution steps.", takesArg := .arg "n" },
   { name := "entry", help := "Override the entry point to execute, by the name of a static procedure.",
     takesArg := .arg "proc" },
   { name := "keep-all-files", help := "Store intermediate programs in <dir>.", takesArg := .arg "dir" },
   { name := "interpreter", help := "Only `cortex`, the default, is supported: the Cortex interpreter runs the program.",
     takesArg := .arg "cortex" }]

def wireInterpretFlags : List Flag :=
  [{ name := "fuel", help := "Maximum execution steps per entry procedure.", takesArg := .arg "n" },
   { name := "entry", help := "Run this parameterless procedure instead of the marked entries.",
     takesArg := .arg "proc" },
   { name := "interpreter", help := "Only `cortex` is supported: the Cortex interpreter runs the program.",
     takesArg := .arg "cortex" }]

/-- How a Cortex run exits, by Strata's convention (`ExitCode`): 0 when it passed, `failuresFound` when a check failed,
`knownLimitation` when a stop ended it, with no verdict, and `internalError` on an interpreter error. -/
def runExitCode (outcome : InterpretOutcome) : UInt8 :=
  match outcome.outcome with
  | .error => ExitCode.internalError
  | .failed => ExitCode.failuresFound
  | .stopped => ExitCode.knownLimitation
  | .passed => 0

def exitHelp : String :=
  "Exits 0 when every entry passes, 2 when a check fails, 4 when a stop ends a run, with no verdict, where the program \
   has no model or at one of the interpreter's bounds, and 3 on an interpreter error."

def printDiagnostics (diagnostics : Array Message) : IO Unit := do
  IO.println s!"==== DIAGNOSTICS ===="
  for diag in diagnostics do
    IO.println s!"{Std.format diag.fileRange.file}:{diag.fileRange.range.start}-{diag.fileRange.range.stop}: {diag.message}"

def parseInterpretFlags (pflags : ParsedFlags) : IO (Laurel.LaurelVerifyOptions × Nat) := do
  match pflags.getString "interpreter" with
  | none | some "cortex" => pure ()
  | some other => exitFailure s!"Invalid interpreter: '{other}' (Cortex supports only 'cortex')"
  let options ← parseLaurelVerifyOptions pflags
  let fuel ← match pflags.getString "fuel" with
    | some s => match s.toNat? with
      | .some 0 => exitFailure s!"Invalid fuel: '0' (must be > 0)"
      | .some n => pure n
      | .none => exitFailure s!"Invalid fuel: '{s}'"
    | none => pure 10000
  return (options, fuel)

def runInterpret (ionBytes : ByteArray) (pflags : ParsedFlags) : IO Unit := do
  let (options, fuel) ← parseInterpretFlags pflags
  let combinedProgram ← Strata.readLaurelIonProgram ionBytes
  let (combinedProgram, targetName?) ← match pflags.getString "entry" with
    | none => pure (combinedProgram, none)
    | some name =>
      match selectLaurelEntry combinedProgram name with
      | .ok (program, target) => pure (program, some target)
      | .error msg => exitFailure msg
  let outcome ← match Cortex.interpretEntries combinedProgram fuel options.translateOptions with
    | .ok outcome => pure outcome
    | .error msg => exitFailure msg
  printDiagnostics outcome.diagnostics
  for (procName, reason) in outcome.errors do
    IO.eprintln s!"'{targetName?.getD procName}': {reason}"
  let code := runExitCode outcome
  unless code == 0 do
    IO.Process.exit code

def readWireProgram (bytes : ByteArray) : IO Wire.Program :=
  match Wire.readProgram bytes with
  | .ok p => pure p
  | .error e => exitFailure e

def selectWireEntry (program : Wire.Program) (entry : String) : Except String Wire.Program :=
  match program.procedures.filter (·.name == entry) with
  | [p] =>
    if !p.inputs.isEmpty then .error s!"entry procedure '{entry}' takes arguments"
    else if p.body.isNone then .error s!"entry procedure '{entry}' has no body"
    else
      let taken : Std.HashSet String := Std.HashSet.ofList <|
        program.procedures.map (·.name) ++ program.globals.map (·.name) ++
        program.composites.map (·.name) ++ program.constrained.map (·.name)
      let src := p.source
      let harnessName := Strata.Name.findUnique s!"{entry}?entry" 1 taken
      let copy? : Option Wire.Procedure := if p.requires.isEmpty then none else
        some { p with name := Strata.Name.findUnique s!"{entry}?entered" 1 (taken.insert harnessName),
                      requires := [], entry := false }
      let callee := (copy?.map (·.name)).getD entry
      let harness : Wire.Procedure :=
        { name := harnessName
          inputs := [], outputs := [], throws := p.throws, requires := [], entry := true, source := src
          body := some { entry := "entry", handlers := [], blocks := [
            { label := "entry"
              cmds := p.outputs.map (fun o => .init o.name o.ty none src) ++
                [.call (p.outputs.map (·.name)) callee [] src]
              transfer := .finish src }] } }
      .ok { program with procedures :=
        program.procedures.map ({ · with entry := false }) ++ copy?.toList ++ [harness] }
  | [] => .error s!"entry procedure '{entry}' not found"
  | _ => .error s!"entry procedure '{entry}' is ambiguous"

def runWireInterpret (ionBytes : ByteArray) (pflags : ParsedFlags) : IO Unit := do
  match pflags.getString "interpreter" with
  | none | some "cortex" => pure ()
  | some other => exitFailure s!"Invalid interpreter: '{other}' (a Cortex program runs only on 'cortex')"
  let fuel ← match pflags.getString "fuel" with
    | some s => match s.toNat? with
      | .some 0 => exitFailure s!"Invalid fuel: '0' (must be > 0)"
      | .some n => pure n
      | .none => exitFailure s!"Invalid fuel: '{s}'"
    | none => pure 10000
  let program ← readWireProgram ionBytes
  let program ← match pflags.getString "entry" with
    | none => pure program
    | some name => match selectWireEntry program name with
      | .ok p => pure p
      | .error msg => exitFailure msg
  unless program.procedures.any (·.entry) do
    exitFailure "no entry point found: mark a procedure as an entry, or pass --entry <proc>"
  let outcome ← match Cortex.interpretWire program fuel with
    | .ok outcome => pure outcome
    | .error msg => exitFailure msg
  printDiagnostics outcome.diagnostics
  for (procName, reason) in outcome.errors do
    IO.eprintln s!"'{(pflags.getString "entry").getD procName}': {reason}"
  let code := runExitCode outcome
  unless code == 0 do
    IO.Process.exit code

def cortexInterpretBinaryCommand : Command where
  name := "cortexInterpretBinary"
  args := []
  flags := interpretFlags
  help := "Concretely interpret a Laurel Ion program read from stdin on the Cortex interpreter \
           (Laurel → Cortex → execute) and print diagnostics. " ++ exitHelp
  callback := fun _ pflags => do
    let ionBytes ← (← IO.getStdin).readBinToEnd
    runInterpret ionBytes pflags

/-- The `--heap-encoding` flag of `cortexToCore`: `mono` (the default) or `per-field`. -/
def heapEncodingFlag : Flag :=
  { name := "heap-encoding",
    help := "How the heap is lowered to Core: `mono` (the default: one map of boxed values) or \
             `per-field` (one typed map per field).",
    takesArg := .arg "encoding" }

def parseHeapRoute (pflags : ParsedFlags) : IO HeapRoute :=
  match pflags.getString "heap-encoding" with
  | none | some "mono" => pure .monolithic
  | some "per-field" => pure .perField
  | some other => exitFailure s!"unknown heap encoding '{other}': expected `mono` or `per-field`"

def cortexToCoreCommand : Command where
  name := "cortexToCore"
  args := [ "file" ]
  flags := [heapEncodingFlag]
  help := "Translate a Laurel source file to Core through the Cortex pipeline, print it and \
           type-check it. Procedure bodies are Core CFG bodies. Exit with an error on a type error."
  callback := fun v pflags => do
    let route ← parseHeapRoute pflags
    let laurelProgram ← Strata.readLaurelTextFile v[0]
    let (coreProgramOption, errors) := Cortex.translate {} laurelProgram (route := route)
    if !errors.isEmpty then
      IO.println s!"Core translation errors: {errors.map (·.message)}"
    match coreProgramOption with
    | none => return
    | some coreProgram =>
      IO.println (prettyPrintCore coreProgram)
      let checked := if route matches .heapApi then
          (Cortex.typeCheckHeapApi coreProgram).map (fun _ => ())
        else ((_root_.Core.typeCheck .quiet coreProgram).map fun _ => ()).mapError toString
      match checked with
      | .ok _ => IO.println "Core type checking succeeded."
      | .error e => exitFailure s!"Core type checking failed: {e}"

def cortexToCoreBinaryCommand : Command where
  name := "cortexToCoreBinary"
  args := []
  flags := interpretFlags
  help := "Translate a Laurel Ion program read from stdin to Core through the Cortex pipeline as \
           the Cortex interpreter does (restricted to what the --entry procedure reaches), print it and type-check it."
  callback := fun _ pflags => do
    let ionBytes ← (← IO.getStdin).readBinToEnd
    let (options, _) ← parseInterpretFlags pflags
    let combinedProgram ← Strata.readLaurelIonProgram ionBytes
    let combinedProgram ← match pflags.getString "entry" with
      | none => pure combinedProgram
      | some name =>
        match selectLaurelEntry combinedProgram name with
        | .ok (program, _) => pure program
        | .error msg => exitFailure msg
    let m ← match Cortex.laurelToCortexForCore combinedProgram options.translateOptions with
      | .ok (m, ws) => do
        for w in ws do IO.eprintln s!"warning: {w}"
        pure m
      | .error msg => exitFailure msg
    match toCoreProgram m with
    | .error e => exitFailure s!"Cortex lowering failed: {e}"
    | .ok coreProgram =>
      IO.println (prettyPrintCore coreProgram)
      match _root_.Core.typeCheck .quiet coreProgram with
      | .ok _ => IO.println "Core type checking succeeded."
      | .error e => exitFailure s!"Core type checking failed: {e}"

def cortexVerifyBinaryCommand : Command where
  name := "cortexVerifyBinary"
  args := []
  flags := interpretFlags ++ verifyOptionsFlags.filter (·.name == "solver")
  help := "Translate a Laurel Ion program read from stdin to Core through the Cortex pipeline, as \
           cortexToCoreBinary does, verify it with Core's path explorer (`--vcgen symexec`), which \
           cuts each loop at its header using the loop's invariants, and print the outcome of each goal under \
           `VCs:` and then the diagnostics."
  callback := fun _ pflags => do
    let ionBytes ← (← IO.getStdin).readBinToEnd
    let (options, _) ← parseInterpretFlags pflags
    let combinedProgram ← Strata.readLaurelIonProgram ionBytes
    let combinedProgram ← match pflags.getString "entry" with
      | none => pure combinedProgram
      | some name =>
        match selectLaurelEntry combinedProgram name with
        | .ok (program, _) => pure program
        | .error msg => exitFailure msg
    let m ← match Cortex.laurelToCortexForCore combinedProgram options.translateOptions (reachableOnly := false) with
      | .ok (m, ws) => do
        for w in ws do IO.eprintln s!"warning: {w}"
        pure m
      | .error msg => exitFailure msg
    let coreProgram ← match toCoreProgram m with
      | .error e => exitFailure s!"Cortex lowering failed: {e}"
      | .ok c => pure c
    let verifyOptions : _root_.Core.VerifyOptions :=
      { options.verifyOptions with vcgen := .symexec .default }
    let results ← IO.FS.withTempDir fun dir => do
      match ← (_root_.Core.verify coreProgram dir verifyOptions).toBaseIO with
      | .ok r => pure r
      | .error e => exitFailure s!"Core verification failed: {e}"
    IO.println "VCs:"
    for r in results do
      IO.println s!"{Imperative.MetaData.formatFileRangeD r.obligation.metadata none} [{r.obligation.label}]: {r.formatOutcome}"
    let phases := Core.coreAbstractedPhases (options := verifyOptions)
    printDiagnostics (results.mergeSameDisplay.toList.flatMap (toMessages · phases)).toArray

def cortexWireInterpretBinaryCommand : Command where
  name := "cortexWireInterpretBinary"
  args := []
  flags := wireInterpretFlags
  help := "Concretely interpret a Cortex program in the Cortex wire format, read as Ion from stdin, \
           on the Cortex interpreter, and print diagnostics. " ++ exitHelp
  callback := fun _ pflags => do
    runWireInterpret (← (← IO.getStdin).readBinToEnd) pflags

def cortexWireVerifyBinaryCommand : Command where
  name := "cortexWireVerifyBinary"
  args := []
  flags := heapEncodingFlag :: verifyOptionsFlags
  help := "Verify a Cortex program in the Cortex wire format, read as Ion from stdin: lower it to \
           Core and verify it with Core's path explorer (`--vcgen symexec`, or `--vcgen symexec:MODE` \
           for one of its modes), which cuts each loop at its header using the loop's invariants. \
           Each procedure with a body is verified on its own, and a call is known by the callee's \
           contract. Print the outcome of each goal under `VCs:` and then the diagnostics."
  callback := fun _ pflags => do
    let program ← readWireProgram (← (← IO.getStdin).readBinToEnd)
    let route ← parseHeapRoute pflags
    let options ← parseVerifyOptions pflags
    let results ← match ← Cortex.verifyWireProgram program options route with
      | .ok r => pure r
      | .error e => exitFailure e
    IO.println "VCs:"
    for r in results do
      IO.println s!"{Imperative.MetaData.formatFileRangeD r.obligation.metadata none} [{r.obligation.label}]: {r.formatOutcome}"
    let phases := Core.coreAbstractedPhases (options := Cortex.wireRouteVerifyOptions route options)
    printDiagnostics (results.mergeSameDisplay.toList.flatMap (toMessages · phases)).toArray

def cortexWireCheckBinaryCommand : Command where
  name := "cortexWireCheckBinary"
  args := []
  help := "Check a Cortex program in the Cortex wire format, read as Ion from stdin, without \
           running it: translate it to Core and type-check it. Exit with an error naming the \
           step that rejected it."
  callback := fun _ _ => do
    let program ← readWireProgram (← (← IO.getStdin).readBinToEnd)
    match Cortex.checkWire program with
    | .ok () => IO.println "Core type checking succeeded."
    | .error e => exitFailure e

def cortexWireTypeCheckBinaryCommand : Command where
  name := "cortexWireTypeCheckBinary"
  args := []
  help := "Check a Cortex program in the Cortex wire format, read as Ion from stdin, without \
           running it or translating it to Core: clean it up and check it as the Cortex \
           interpreter does (`checkProgram`: no function over a reference type, writes within \
           `modifies`, no entry procedure called, a marked `throws` only on a procedure with a \
           body, and type checking). Exit with an error naming the \
           step that rejected it."
  callback := fun _ _ => do
    let program ← readWireProgram (← (← IO.getStdin).readBinToEnd)
    match Cortex.typeCheckWire program with
    | .ok () => IO.println "Cortex type checking succeeded."
    | .error e => exitFailure e

def cortexFrontend : CliFrontend where
  dialects := []
  group := fun _ =>
    { name := "Cortex"
      commands := [cortexInterpretBinaryCommand, cortexToCoreCommand, cortexToCoreBinaryCommand, cortexVerifyBinaryCommand,
                   cortexWireInterpretBinaryCommand, cortexWireVerifyBinaryCommand, cortexWireCheckBinaryCommand,
                   cortexWireTypeCheckBinaryCommand] }

end

end Cortex.Cli
