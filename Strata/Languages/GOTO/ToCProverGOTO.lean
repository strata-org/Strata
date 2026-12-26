/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.Stmt
public import Strata.Languages.GOTO.Instruction
public import Strata.DL.Imperative.Stmt

open Std (ToFormat Format format)

-------------------------------------------------------------------------------

/-! # Transform constructs in Imperative to CProverGOTO's Programs

## Known limitations

The following Imperative constructs are not yet fully translated to GOTO:

### Commands (`Cmd`)
- (none — all commands are now handled)

### Statements (`Stmt`)
- **function-typed local variables**: An `init` whose value is a `Lambda`
  abstraction — as produced when internal `function` syntax is lowered —
  returns an error; GOTO has no first-class functions. Translating the
  abstraction value (`.abs`) or its arrow type fails.
- **`loop` invariant/measure**: Loop invariants are emitted as
  `#spec_loop_invariant` and decreases clauses as `#spec_decreases`
  named sub-expressions on the backward-edge GOTO instruction's guard,
  recognized by CBMC's DFCC with `--apply-loop-contracts`.

### Core-level (`CmdExt`, handled in `StrataMain.lean`)
- **`call`**: Returns an error; the pipeline requires procedure calls to be
  inlined before GOTO translation. Direct translation to FUNCTION_CALL
  instructions would be more scalable.
-/

namespace Imperative

open CProverGOTO

public section

class ToGoto (P : PureExpr) where
  -- NOTE: `lookupType` and `updateType` correspond to the functions `lookup`
  -- and `update` in the `Imperative.TypeContext` class.
  lookupType : P.TyEnv → P.Ident → Except Format CProverGOTO.Ty
  updateType : P.TyEnv → P.Ident → P.Ty → P.TyEnv
  identToString : P.Ident → String
  toGotoType : P.Ty → Except Format CProverGOTO.Ty
  toGotoExpr : P.Expr → Except Format CProverGOTO.Expr

structure GotoTransform (TypeEnv : Type) where
  instructions : Array CProverGOTO.Instruction
  nextLoc : Nat
  T : TypeEnv
  sourceText : Option String := none
  /-- Pending exit GOTOs: (instruction array index, target label). -/
  pendingExits : List (Nat × Option String) := []
  /-- The translated `cover` commands, each as `<source position>: cover <name>`
      (see `sourcePosPrefix`), in program order. -/
  covers : List String := []

/-- Extract a CProverGOTO.SourceLocation from Imperative metadata.
    Reconstructs line/column from byte offsets using the source text. -/
def metadataToSourceLoc {P : PureExpr} [BEq P.Ident]
    (md : MetaData P) (functionName : String) (sourceText : Option String)
    (comment : String := "") : SourceLocation :=
  match Imperative.getFileRange md with
  | some fr =>
    let file := match fr.file with | .file path => path
    let (line, column) := match sourceText with
      | some src =>
        let target := fr.range.start.byteIdx
        let (ln, lineStart, _) := src.foldl (init := (1, 0, 0)) fun (ln, lineStart, i) c =>
          if i >= target then (ln, lineStart, i)
          else if c == '\n' then (ln + 1, i + 1, i + 1)
          else (ln, lineStart, i + 1)
        (ln, target - lineStart)
      | none =>
        (fr.range.start.byteIdx, 0)
    { file, line, column, function := functionName, workingDir := "", comment }
  | none =>
    { SourceLocation.nil with function := functionName, comment }

/-- `file(line, column): ` for the source position recorded in `md`, the
metadata of a statement, using `sourceText` for line and column (the byte range
without it), or `""` when `md` records none. -/
def sourcePosPrefix {P : PureExpr} [BEq P.Ident] (md : MetaData P)
    (sourceText : Option String) : String :=
  match getFileRange md with
  | some fr =>
    if fr.range.isNone then "" else
    s!"{fr.format (sourceText.map Lean.FileMap.ofString) (includeEnd? := false)}: "
  | none => ""

/-- Prefix the error of a failed translation with the source position recorded
in `md`, the metadata of the statement being translated. -/
def withSourcePos {P : PureExpr} [BEq P.Ident] {α : Type}
    (md : MetaData P) (sourceText : Option String) (r : Except Format α) :
    Except Format α :=
  r.mapError fun msg => f!"{sourcePosPrefix md sourceText}{msg}"

/-- The Core string operators that the GOTO translation emits as uninterpreted
functions under their Core names: CBMC 6.11 has no SMT-LIB built-in for them.
An uninterpreted application can take any value, so an assertion over one can
fail spuriously, and a `cover` whose condition or reachability depends on one
could report a witness that the real operation never produces. -/
def cbmcUninterpretedStringOps : List String :=
  ["Str.Lt", "Str.Le", "Str.ToCode", "Str.FromCode", "Str.FromInt", "Str.ToInt"]

-------------------------------------------------------------------------------

/-! ## Imperative's Commands to CProverGOTO's Instructions -/

/--
Convert an `Imperative` command to one or more `CProverGOTO.Instruction`s.

Source location information is extracted from the metadata field of each
Imperative command and used to populate the `CProverGOTO.Instruction`'s
`sourceLoc` field.
-/
def Cmd.toGotoInstructions {P} [G: ToGoto P] [BEq P.Ident]
    (T : P.TyEnv) (functionName : String) (c : Cmd P) (trans : GotoTransform P.TyEnv) :
    Except Format (GotoTransform P.TyEnv) := do
  match c with
  | .init v ty e md =>
    -- The `init` command declares a new variable `v` and optionally assigns
    -- expression `e` to it. It yields a DECL and (if e is some) an ASSIGN.
    let T := G.updateType T v ty
    let gty ← G.toGotoType ty
    let v_expr := Expr.symbol (G.identToString v) gty
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText
    let decl_inst :=
      { type := .DECL, locationNum := trans.nextLoc,
        sourceLoc := srcLoc,
        code := Code.decl v_expr }
    match e with
    | .det expr =>
      let e_expr ← withSourcePos md trans.sourceText (G.toGotoExpr expr)
      let assign_inst :=
        { type := .ASSIGN, locationNum := (trans.nextLoc + 1),
          sourceLoc := srcLoc,
          code := Code.assign v_expr e_expr }
      return { trans with
                instructions := trans.instructions.append #[decl_inst, assign_inst],
                nextLoc := trans.nextLoc + 2,
                T := T }
    | .nondet =>
      -- DECL alone leaves `v` unbound; add a nondet ASSIGN (as `.set v .nondet`
      -- does) so CBMC doesn't flag reads of `v` as uninitialised.
      let e_expr :=
        { id := .side_effect .Nondet,
          sourceLoc := srcLoc,
          type := gty,
        }
      let assign_inst :=
        { type := .ASSIGN, locationNum := (trans.nextLoc + 1),
          sourceLoc := srcLoc,
          code := Code.assign v_expr e_expr }
      return { trans with
                instructions := trans.instructions.append #[decl_inst, assign_inst],
                nextLoc := trans.nextLoc + 2,
                T := T }
  | .set loc (.det e) md =>
    let some v := P.toIdent? loc | throw f!"Cannot translate an assignment to a location that is not a variable."
    let gty ← G.lookupType T v
    let v_expr := Expr.symbol (G.identToString v) gty
    let e_expr ← withSourcePos md trans.sourceText (G.toGotoExpr e)
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText
    let assign_inst :=
      { type := .ASSIGN, locationNum := trans.nextLoc,
        sourceLoc := srcLoc,
        code := Code.assign v_expr e_expr }
    return { trans with
             instructions := trans.instructions.push assign_inst,
             nextLoc := trans.nextLoc + 1,
             T := T }
  | .assert name b md | .check name b md =>
    let expr ← withSourcePos md trans.sourceText (G.toGotoExpr b)
    let comment := md.getPropertySummary.getD name
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText (comment := comment)
    let assert_inst :=
    { type := .ASSERT, locationNum := trans.nextLoc,
      sourceLoc := srcLoc
      guard := expr }
    return { trans with
              instructions := trans.instructions.push assert_inst,
              nextLoc := trans.nextLoc + 1,
              T := T }
  | .assume name b md =>
    let expr ← withSourcePos md trans.sourceText (G.toGotoExpr b)
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText (comment := name)
    let assume_inst :=
    { type := .ASSUME, locationNum := trans.nextLoc,
      sourceLoc := srcLoc
      guard := expr }
    return { trans with
              instructions := trans.instructions.push assume_inst,
              nextLoc := trans.nextLoc + 1,
              T := T }
  | .set loc .nondet md =>
    let some v := P.toIdent? loc | throw f!"Cannot translate an assignment to a location that is not a variable."
    let gty ← G.lookupType T v
    let v_expr := Expr.symbol (G.identToString v) gty
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText
    let e_expr :=
      { id := .side_effect .Nondet,
        sourceLoc := srcLoc,
        type := gty,
      }
    let assign_inst :=
      { type := .ASSIGN, locationNum := trans.nextLoc,
        sourceLoc := srcLoc,
        code := Code.assign v_expr e_expr }
    return { trans with
              instructions := trans.instructions.push assign_inst,
              nextLoc := trans.nextLoc + 1,
              T := T }
  | .cover name b md =>
    let expr ← withSourcePos md trans.sourceText (G.toGotoExpr b)
    let comment := md.getPropertySummary.getD s!"cover {name}"
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText (comment := comment)
    -- Encode `cover b` as `ASSERT(¬b)`: a counterexample witnesses a path where
    -- `b` holds. Asserting `b` directly would invert the cover verdict.
    let assert_inst :=
    { type := .ASSERT, locationNum := trans.nextLoc,
      sourceLoc := srcLoc
      guard := Expr.not expr }
    return { trans with
              instructions := trans.instructions.push assert_inst,
              nextLoc := trans.nextLoc + 1,
              T := T,
              covers := trans.covers ++ [s!"{sourcePosPrefix md trans.sourceText}cover {name}"] }

def Cmds.toGotoTransform {P} [G: ToGoto P] [BEq P.Ident]
    (T : P.TyEnv) (functionName : String) (cs : Cmds P) (loc : Nat := 0)
    (sourceText : Option String := none) :
    Except Format (GotoTransform P.TyEnv) := do
  let rec go (trans : GotoTransform P.TyEnv) (cs' : List (Cmd P)) :
      Except Format (GotoTransform P.TyEnv) :=
    match cs' with
    | [] => .ok trans
    | c :: rest => do
      let new_trans ← Cmd.toGotoInstructions trans.T functionName c trans
      go new_trans rest
  go { instructions := #[], nextLoc := loc, T := T, sourceText := sourceText } cs

-------------------------------------------------------------------------------

/-! ## Imperative's Statements to CProverGOTO's Instructions -/

/-! ### Instruction emission helpers

These small helpers factor out the repetitive pattern of creating a GOTO
instruction, pushing it onto the transform, and advancing `nextLoc`.
They are used by the `.ite` and `.loop` cases of `Stmt.toGotoInstructions`.
-/

/-- Emit a GOTO instruction with the given guard and optional target.
    Returns the updated transform and the array index of the emitted instruction. -/
def emitGoto {T : Type} (srcLoc : SourceLocation)
    (target : Option Target) (trans : GotoTransform T)
    (guard : Expr := Expr.true) : GotoTransform T × Nat :=
  let idx := trans.instructions.size
  let inst : Instruction :=
    { type := .GOTO, locationNum := trans.nextLoc, sourceLoc := srcLoc,
      guard := guard, target := target }
  ({ trans with instructions := trans.instructions.push inst,
                nextLoc := trans.nextLoc + 1 }, idx)

/-- Emit a conditional GOTO whose target is not yet known (will be patched). -/
def emitCondGoto {T : Type} (guard : Expr) (srcLoc : SourceLocation)
    (trans : GotoTransform T) : GotoTransform T × Nat :=
  emitGoto srcLoc .none trans (guard := guard)

/-- Emit an unconditional GOTO whose target is not yet known (will be patched). -/
def emitUncondGoto {T : Type} (srcLoc : SourceLocation)
    (trans : GotoTransform T) : GotoTransform T × Nat :=
  emitGoto srcLoc .none trans

/-- Emit a LOCATION instruction with the given label. -/
def emitLabel {T : Type} (label : String) (srcLoc : SourceLocation)
    (trans : GotoTransform T) : GotoTransform T :=
  let inst : Instruction :=
    { type := .LOCATION, locationNum := trans.nextLoc, sourceLoc := srcLoc,
      labels := [label], code := Code.skip }
  { trans with instructions := trans.instructions.push inst,
               nextLoc := trans.nextLoc + 1 }

/-- Emit `lhs := callee(args)` as a `FUNCTION_CALL`; `lhs` is `Expr.nil` when
    the result is not assigned. -/
def emitFunctionCall {T : Type} (lhs callee : Expr) (args : List Expr)
    (srcLoc : SourceLocation) (trans : GotoTransform T) : GotoTransform T :=
  let inst : Instruction :=
    { type := .FUNCTION_CALL, locationNum := trans.nextLoc, sourceLoc := srcLoc,
      code := Code.functionCall lhs callee args }
  { trans with instructions := trans.instructions.push inst,
               nextLoc := trans.nextLoc + 1 }

/-- Patch the targets of previously-emitted GOTO instructions.
    Each pair `(idx, targetLoc)` sets the target of the instruction at array
    index `idx` to location number `targetLoc`. -/
def patchGotoTargets {T : Type} (trans : GotoTransform T)
    (patches : List (Nat × Nat)) : GotoTransform T :=
  let insts := patches.foldl (fun acc (idx, tgt) =>
    acc.set! idx { acc[idx]! with target := .some tgt }) trans.instructions
  { trans with instructions := insts }

/-
Mutual recursion between Stmt.toGotoInstructions and Block.toGotoInstructions:
Statements can contain blocks (e.g., in .ite and .loop), and blocks contain statements.
This mutual dependency requires both functions to be defined in a mutual block.
-/
mutual

/--
Convert an `Imperative.Stmt` to one or more `CProverGOTO.Instruction`s.

This function handles all statement types including control flow constructs like
blocks, conditionals, and loops.
-/
def Stmt.toGotoInstructions {P} [G: ToGoto P] [BEq P.Ident]
    (_T : P.TyEnv) (functionName : String) (s : Stmt P (Cmd P)) (trans : GotoTransform P.TyEnv) :
    Except Format (GotoTransform P.TyEnv) := do
  match s with
  | .cmd c =>
    -- Atomic command - delegate to existing Cmd transformation
    Cmd.toGotoInstructions trans.T functionName c trans

  | .block label body md =>
    -- Block with label - emit a LOCATION instruction with the label, then process body
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText
    let trans := emitLabel label srcLoc trans
    let trans ← Block.toGotoInstructions trans.T functionName body trans
    -- Patch any pending exits targeting this block's label (or unlabeled exits)
    let end_loc := trans.nextLoc
    let trans := emitLabel s!"end_block_{label}" srcLoc trans
    let (matching, remaining) := trans.pendingExits.partition fun (_, l) =>
      l == some label || l == none
    let patches := matching.map fun (idx, _) => (idx, end_loc)
    return patchGotoTargets { trans with pendingExits := remaining } patches

  | .ite cond thenb elseb md =>
    /-
    Conditional: if cond then thenb else elseb
    Structure:
      GOTO [!cond] else_label    ; jump to else branch if condition is false
      <then branch instructions>
      GOTO end_label             ; skip else branch
      LOCATION else_label        ; else branch starts here
      <else branch instructions>
      LOCATION end_label         ; after conditional
    -/
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText
    let cond_expr ← match cond with
      | .det e => withSourcePos md trans.sourceText (G.toGotoExpr e)
      | .nondet => pure { id := .side_effect .Nondet, type := .Boolean, operands := [] : Expr }
    let (trans, goto_else_idx) := emitCondGoto (Expr.not cond_expr) srcLoc trans
    let trans ← Block.toGotoInstructions trans.T functionName thenb trans
    let (trans, goto_end_idx) := emitUncondGoto srcLoc trans
    let else_loc := trans.nextLoc
    let trans := emitLabel s!"else_{else_loc}" srcLoc trans
    let trans ← Block.toGotoInstructions trans.T functionName elseb trans
    let end_loc := trans.nextLoc
    let trans := emitLabel s!"end_if_{else_loc}" srcLoc trans
    return patchGotoTargets trans [(goto_else_idx, else_loc),
                                   (goto_end_idx, end_loc)]

  | .loop guard measure invariants body md =>
    /-
    Loop: while guard do body
    Structure:
      LOCATION loop_start        ; loop entry point
      GOTO [!guard] loop_end     ; exit loop if guard false
      <body instructions>
      GOTO loop_start            ; back edge (with optional loop invariants/decreases)
      LOCATION loop_end          ; after loop
    -/
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText
    let loop_start_loc := trans.nextLoc
    let trans := emitLabel s!"loop_start_{loop_start_loc}" srcLoc trans
    let guard_expr ← match guard with
      | .det e => withSourcePos md trans.sourceText (G.toGotoExpr e)
      | .nondet => pure { id := .side_effect .Nondet, type := .Boolean, operands := [] : Expr }
    let (trans, goto_end_idx) := emitCondGoto (Expr.not guard_expr) srcLoc trans
    let trans ← Block.toGotoInstructions trans.T functionName body trans
    -- Back edge: attach loop invariants and/or decreases clause
    let hasAnnotation := !invariants.isEmpty || measure.isSome
    if hasAnnotation then
      let mut backGuard := Expr.true
      if !invariants.isEmpty then
        -- CBMC stores the individual loop-invariant clauses as the operands of
        -- the `#spec_loop_invariant` annotation (cf. the C front end). Emit that
        -- canonical form; storing a bare clause expression directly would make
        -- consumers (e.g. cprover) mis-read its sub-expressions as the clauses.
        let invExprs ← invariants.mapM (fun (_invLabel, inv) =>
          withSourcePos md trans.sourceText (G.toGotoExpr inv))
        let invAnnotation : Expr :=
          { id := .multiary .And, type := Ty.Boolean, operands := invExprs }
        backGuard := backGuard.setNamedField "#spec_loop_invariant" invAnnotation
      if let some meas := measure then
        let meas_expr ← withSourcePos md trans.sourceText (G.toGotoExpr meas)
        backGuard := backGuard.setNamedField "#spec_decreases"
          (Expr.decreasesAnnotation meas_expr)
      let back_inst : Instruction :=
        { type := .GOTO, locationNum := trans.nextLoc, target := some loop_start_loc,
          guard := backGuard, sourceLoc := srcLoc }
      let trans := { trans with
        instructions := trans.instructions.push back_inst,
        nextLoc := trans.nextLoc + 1 }
      let loop_end_loc := trans.nextLoc
      let trans := emitLabel s!"loop_end_{loop_start_loc}" srcLoc trans
      return patchGotoTargets trans [(goto_end_idx, loop_end_loc)]
    else
      let (trans, _) := emitGoto srcLoc (.some loop_start_loc) trans
      let loop_end_loc := trans.nextLoc
      let trans := emitLabel s!"loop_end_{loop_start_loc}" srcLoc trans
      return patchGotoTargets trans [(goto_end_idx, loop_end_loc)]

  | .exit label md =>
    -- Emit an unconditional GOTO whose target will be patched by the enclosing block.
    let srcLoc := metadataToSourceLoc md functionName trans.sourceText
    let (trans, idx) := emitUncondGoto srcLoc trans
    return { trans with pendingExits := (idx, label) :: trans.pendingExits }

termination_by Stmt.sizeOf s
decreasing_by all_goals simp_all <;> omega

/--
Convert a block (list of statements) to GOTO instructions.
-/
def Block.toGotoInstructions {P} [G: ToGoto P] [BEq P.Ident]
    (T : P.TyEnv) (functionName : String) (stmts : Block P (Cmd P)) (trans : GotoTransform P.TyEnv) :
    Except Format (GotoTransform P.TyEnv) := do
  match stmts with
  | [] => return trans
  | s :: rest => do
    let new_trans ← Stmt.toGotoInstructions T functionName s trans
    Block.toGotoInstructions T functionName rest new_trans
termination_by Block.sizeOf stmts
decreasing_by all_goals simp_all <;> omega
end

/--
Transform a block of statements to a GotoTransform structure.
This is the main entry point for statement transformation.
-/
def Stmts.toGotoTransform {P} [G: ToGoto P] [BEq P.Ident] (T : P.TyEnv)
    (functionName : String) (stmts : List (Stmt P (Cmd P))) (loc : Nat := 0)
    (sourceText : Option String := none) :
    Except Format (GotoTransform P.TyEnv) := do
  let trans ← Block.toGotoInstructions T functionName stmts
    { instructions := #[], nextLoc := loc, T := T, sourceText := sourceText }
  if !trans.pendingExits.isEmpty then
    let labels := trans.pendingExits.map fun (_, l) => match l with
      | some s => s!"exit {s}" | none => "exit (unlabeled)"
    .error f!"Unresolved exit statements: {labels}"
  else
    return trans

-------------------------------------------------------------------------------

end -- public section
