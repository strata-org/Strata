/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Backends.CBMC.GOTO.CoreToGOTOPipeline
import Strata.Languages.Core.Verifier
import StrataTest.Util.OutsideAlphabet
import StrataDDM.Util.IO
import Strata.Cli.Framework

/-! # EmitCoreGoto

Translates Strata Core files through `Strata.inlineCoreToGotoFiles`, the
route `laurelToCBMC` uses after translating Laurel to Core, and writes
`<outDir>/<name>.symtab.json` and `<outDir>/<name>.goto.json` for each
`<name>.core.st`. `test_string_ops_e2e.sh` runs it with

    lake env lean --run StrataTest/Backends/CBMC/strings/EmitCoreGoto.lean <outDir> <file.core.st>...

A file that fails to translate gets `<outDir>/<name>.error` with the error
instead. The exit code is 0 unless a file cannot be read or parsed.
-/

open Strata
open StrataDDM.Elab (LoadedDialects)

def main (args : List String) : IO UInt32 := do
  let outDir :: files := args
    | IO.eprintln "Usage: EmitCoreGoto <outDir> <file.core.st>..."; return 1
  IO.FS.createDirAll outDir
  let mut rc : UInt32 := 0
  for file in files do
    let name := Strata.Cli.deriveBaseName [".core.st"] file
    let text ← StrataDDM.Util.readInputSource file
    let inputCtx := Lean.Parser.mkInputContext text (StrataDDM.Util.displayName file)
    let dctx := LoadedDialects.builtin.addDialect! Core
    let leanEnv ← Lean.mkEmptyEnvironment 0
    match StrataDDM.Elab.elabProgram dctx leanEnv inputCtx with
    | .error errors =>
      for e in errors do IO.eprintln s!"{file}: {← e.toString}"
      rc := 1
    | .ok pgm =>
      let (program, errors) := Core.getProgram pgm inputCtx
      if !errors.isEmpty then
        IO.eprintln s!"{file}: {errors}"
        rc := 1
      else
        -- Core source cannot spell a code point outside SMT-LIB's alphabet.
        -- This fixture models one produced by another front end after parsing.
        let program := if name == "axiom_outside_unreached" then
          Core.Tests.withOutsideAlphabet program
        else program
        let emitted ← (inlineCoreToGotoFiles program s!"{outDir}/{name}"
          (sourceText := some text)).toBaseIO
        match emitted with
        | .ok () => pure ()
        | .error e => IO.FS.writeFile s!"{outDir}/{name}.error" e
  return rc
