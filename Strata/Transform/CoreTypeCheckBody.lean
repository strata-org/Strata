/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Options
public import Strata.Languages.Core.ProgramType
public import Strata.Transform.CloseLemmaTypeVars

/-! # Type checking a Core program

`Core.typeCheck` type-checks a Core program against a factory, annotating its expressions. It
lives below the program facts, so that a fact stated on type checking's output can call it;
`CoreTypeCheck` holds the pipeline phase that runs it.

Key definitions: `Core.typeCheck`. -/

namespace Core
open Imperative Lambda
open Strata

public section

/-- Type check `program` against `factory` (`none`: the built-in functions) extended by
    `moreFns`. A supplied factory is checked first; the built-in one is not. Each function of
    `moreFns` is then checked against the factory and the functions before it. The type names in
    scope are collected once into a set, which grows with the signatures of the added
    functions. -/
def typeCheck (options : VerifyOptions) (program : Program)
    (factory : Option (Lambda.Factory CoreLParams) := none)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) :
    Except Message Program := do
  let T := Lambda.TEnv.default
  let C := { initTyContext with functions := factory.getD Core.Factory }
  let S := (scopeTyNameThunk C T).get
  let checked := match factory with
    | some _ => Factory.typeCheckIn (Thunk.pure S) C T
    | none => .ok T
  match checked with
  | .error k =>
    -- TODO: Message for functions defined in Factory?
    throw (Message.fromFormat k)
  | .ok T =>
    let (C, S) ← Factory.checkThenAddIn S C T moreFns.toArray
    let (program, _) ← Program.typeCheckIn S C T program
    if options.verbose >= .normal then dbg_trace f!"[Strata.Core] Type checking succeeded.\n"
    return program

/-- The line that reports the migration warning `w`: `warning: `, then `w` with its source
    position, read in `fileMap` when given (`Message.format`). -/
def migrationWarningLine (fileMap : Option Lean.FileMap) (w : Message) : String :=
  s!"warning: {w.format fileMap}"

/-- `program` with its recursive function blocks split (`Program.splitFuncBlocks`) when
    `options.splitFuncBlocks` is set (`--split-func-blocks`), `program` itself otherwise. -/
def Program.splitFuncBlocksIf (program : Program) (options : VerifyOptions) : Program :=
  if options.splitFuncBlocks then program.splitFuncBlocks else program

/-- `program` migrated by `Program.blockForwardCalls` when `options.migrateDeclOrder` is
    set (`--migrate-decl-order`), each warning of the migration written to the log of
    `Core.typeCheck` with its source position (`migrationWarningLine`), at every verbosity:
    a warning is the only sign that a verdict may have changed, so `.quiet` does not silence
    it. `program` itself otherwise. The migration runs before `Core.typeCheck`, not inside it:
    it does not preserve verdicts, and the theorems about `Core.typeCheck` relate its output to
    the program it is given. Under `options.splitFuncBlocks` (`--split-func-blocks`), the
    recursive function blocks of `program` are split first (`Program.splitFuncBlocksIf`). -/
def Program.migrateDeclOrder (options : VerifyOptions) (program : Program)
    (fileMap : Option Lean.FileMap := none) : Program :=
  let program := program.splitFuncBlocksIf options
  if !options.migrateDeclOrder then program else
  let (migrated, warnings) := program.blockForwardCalls
  warnings.foldl (fun p w => dbg_trace migrationWarningLine fileMap w; p) migrated

end -- public section
end Core
