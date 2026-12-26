/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Backends.CBMC.GOTO.CoreToCProverGOTO
import Strata.Backends.CBMC.GOTO.HoistFnApps
import Strata.Languages.GOTO.CFGToCProverGOTO
import Strata.Transform.ProcedureInlining
import Strata.Transform.ProcBodyVerify
public import Strata.Transform.IrrelevantAxioms
public import Strata.Languages.Core.Factory
import Strata.Backends.CBMC.CollectSymbols
import Strata.Backends.CBMC.GOTO.DefaultSymbols
import Strata.Languages.Core.ProgramType
import Strata.Util.Json

/-! ## Core-to-GOTO translation pipeline

Translates Core procedures and functions into CProver GOTO contexts.

### Known limitations

#### Program-level declarations (`Core.Decl`)
- **`Decl.ax`** (axioms): Emitted as ASSUME instructions at the start of each
  procedure body. An axiom containing an operation the CBMC translation rejects
  is omitted with a warning when Core's irrelevant-axiom analysis does not reach
  it from the procedure; a procedure containing a `cover` keeps every axiom.
- **`Decl.distinct`**: Emitted as pairwise `!=` ASSUME instructions at the
  start of each procedure body.
- The retained declarations are emitted into every procedure, wherever they are
  declared. `Core.verify` instead scopes them by position (a lemma or procedure is checked only under the axioms
  and `distinct` declarations before it, as the language reference states), so a
  procedure that needs an axiom or `distinct` declared after it is not proved by
  `Core.verify` but can pass here.

#### Procedure contracts (`Core.Procedure.Spec`)
Preconditions and postconditions are emitted as `#spec_requires` and
`#spec_ensures` named sub-expressions on the code type in the symbol table.
These are recognized by `goto-instrument --apply-code-contracts` (DFCC).

The following are not yet handled:
- **`free requires`/`free ensures`**: Silently skipped (not emitted as contract
  annotations). CBMC's DFCC does not have a direct equivalent of Boogie's free specs.

#### Procedure calls
- **`CmdExt.call`**: Handled by `coreStmtsToGoto`, which emits FUNCTION_CALL
  instructions directly. The `unwrapCmdExt` path (used when no calls are present)
  returns an error on calls as a safety check.
-/

namespace Strata

public section

/-- Rewrite a `Core.CoreIdent` according to a name-substitution map. Names absent
from `rn` pass through unchanged; metadata is preserved. -/
def renameIdent (rn : Std.HashMap String String) (id : Core.CoreIdent) : Core.CoreIdent :=
  match rn[id.name]? with
  | some new => ⟨new, id.metadata⟩
  | none => id

/-- Rewrite all free variable names in a `Core.Expression.Expr` according to `rn`.
Recurses through binders and other expression forms; bound-variable indices are
unchanged. -/
partial def renameExpr
    (rn : Std.HashMap String String)
    : Core.Expression.Expr → Core.Expression.Expr
  | .read m name ty => .read m (renameIdent rn name) ty
  | .app m f e => .app m (renameExpr rn f) (renameExpr rn e)
  | .abs m name ty e => .abs m name ty (renameExpr rn e)
  | .quant m qk name ty tr e => .quant m qk name ty (renameExpr rn tr) (renameExpr rn e)
  | .ite m c t e => .ite m (renameExpr rn c) (renameExpr rn t) (renameExpr rn e)
  | .eq m e1 e2 => .eq m (renameExpr rn e1) (renameExpr rn e2)
  | e => e

/-- Apply a name-substitution map to identifiers and expressions inside an
`Imperative.Cmd` over Core expressions. -/
def renameCmd
    (rn : Std.HashMap String String)
    : Imperative.Cmd Core.Expression → Imperative.Cmd Core.Expression
  | .init name ty e md => .init (renameIdent rn name) ty (e.map (renameExpr rn)) md
  | .set name e md => .set (renameIdent rn name) (e.map (renameExpr rn)) md
  | .assert l e md => .assert l (renameExpr rn e) md
  | .check l e md => .check l (renameExpr rn e) md
  | .assume l e md => .assume l (renameExpr rn e) md
  | .cover l e md => .cover l (renameExpr rn e) md

private partial def unwrapCmdExt
    (rn : Std.HashMap String String)
    : Core.Statement → Except Std.Format
        (Imperative.Stmt Core.Expression (Imperative.Cmd Core.Expression))
  | .cmd (.cmd c) => .ok (.cmd (renameCmd rn c))
  | .cmd (.call ..) => .error f!"[unwrapCmdExt] Unexpected call; use coreStmtsToGoto instead."
  | .block l stmts md => do
    let stmts' ← stmts.mapM (unwrapCmdExt rn)
    .ok (.block l stmts' md)
  | .ite c t e md => do
    let t' ← t.mapM (unwrapCmdExt rn)
    let e' ← e.mapM (unwrapCmdExt rn)
    .ok (.ite (c.map (renameExpr rn)) t' e' md)
  | .loop g m i body md => do
    let body' ← body.mapM (unwrapCmdExt rn)
    .ok (.loop (g.map (renameExpr rn)) (m.map (renameExpr rn))
      (i.map (fun (l, e) => (l, renameExpr rn e))) body' md)
  | .exit l md => .ok (.exit l md)

/--
Check whether a Core statement list contains any call statements.
-/
private def hasCallStmt : List Core.Statement → Bool
  | [] => false
  | .cmd (.call ..) :: _ => true
  | .block _ stmts _ :: rest => hasCallStmt stmts || hasCallStmt rest
  | .ite _ t e _ :: rest => hasCallStmt t || hasCallStmt e || hasCallStmt rest
  | .loop _ _ _ body _ :: rest => hasCallStmt body || hasCallStmt rest
  | _ :: rest => hasCallStmt rest

/-- Emit the call of `procName` with `callArgs` as a `FUNCTION_CALL`, naming the
    first output as the left-hand side. -/
private def callToGoto
    (rn : Std.HashMap String String) (procName : String)
    (callArgs : List (Imperative.CallArg Core.Expression))
    (md : Imperative.MetaData Core.Expression)
    (trans : Imperative.GotoTransform Core.Expression.TyEnv)
    : Except Std.Format (Imperative.GotoTransform Core.Expression.TyEnv) := do
  let toExpr := Lambda.LExpr.toGotoExprCtx
    (TBase := ⟨Core.ExpressionMetadata, Unit⟩) []
  let located {α : Type} (md : Imperative.MetaData Core.Expression) (r : Except Std.Format α) :=
    Imperative.withSourcePos md trans.sourceText r
  let lhs := Imperative.CallArg.getLhs callArgs
  let args := Core.CallArg.getInputExprs callArgs
  let renamedLhs := lhs.map (renameIdent rn)
  let renamedArgs := args.map (renameExpr rn)
  -- Inout args arrive as typeless fvars; `toGotoExprCtx` only accepts
  -- `(some ty)`, so recover the type from the typing env.
  let typedArgs := renamedArgs.map fun e => match e with
    | .read m id none =>
      match trans.T.context.types.find? id with
      | some lty => Lambda.LExpr.read m id (some lty.toMonoTypeUnsafe)
      | none => e
    | _ => e
  let argExprs ← typedArgs.mapM (located md ∘ toExpr)
  let lhsExpr := match renamedLhs with
    | id :: _ =>
      let name := Core.CoreIdent.toPretty id
      let ty := match trans.T.context.types.find? id with
        | some lty =>
          match lty.toMonoTypeUnsafe.toGotoType with
          | .ok gty => gty
          | .error _ =>
            dbg_trace s!"warning: type conversion failed for {name}, defaulting to Integer"
            .Integer
        | none =>
          dbg_trace s!"warning: no type found for {name}, defaulting to Integer"
          .Integer
      CProverGOTO.Expr.symbol name ty
    | [] => CProverGOTO.Expr.symbol "" .Empty
  let calleeExpr := CProverGOTO.Expr.symbol procName
    (CProverGOTO.Ty.mkFunctionType (argExprs.map (·.type)) lhsExpr.type)
  pure (Imperative.emitFunctionCall lhsExpr calleeExpr argExprs .nil trans)

/--
Translate Core statements to GOTO instructions, handling calls at
any nesting level.
-/
private partial def coreStmtsToGoto
    (Env : Core.Expression.TyEnv) (pname : String)
    (rn : Std.HashMap String String)
    (stmts : List Core.Statement)
    (trans : Imperative.GotoTransform Core.Expression.TyEnv)
    : Except Std.Format (Imperative.GotoTransform Core.Expression.TyEnv) := do
  let toExpr := Lambda.LExpr.toGotoExprCtx
    (TBase := ⟨Core.ExpressionMetadata, Unit⟩) []
  let located {α : Type} (md : Imperative.MetaData Core.Expression) (r : Except Std.Format α) :=
    Imperative.withSourcePos md trans.sourceText r
  match stmts with
  | [] => return trans
  | stmt :: rest =>
    let trans ← match stmt with
      | .cmd (.call procName _ callArgs md) => callToGoto rn procName callArgs md trans
      | .block l body md =>
        if hasCallStmt body then
          let srcLoc := Imperative.metadataToSourceLoc md pname trans.sourceText
          let trans := Imperative.emitLabel l srcLoc trans
          let trans ← coreStmtsToGoto Env pname rn body trans
          let end_loc := trans.nextLoc
          let trans := Imperative.emitLabel s!"end_block_{l}" srcLoc trans
          let (matching, remaining) := trans.pendingExits.partition fun (_, lab) =>
            lab == some l || lab == none
          let patches := matching.map fun (idx, _) => (idx, end_loc)
          pure (Imperative.patchGotoTargets { trans with pendingExits := remaining } patches)
        else
          let impStmt ← unwrapCmdExt rn stmt
          Imperative.Stmt.toGotoInstructions trans.T pname impStmt trans
      | .ite cond thenb elseb md =>
        if hasCallStmt thenb || hasCallStmt elseb then
          let srcLoc := Imperative.metadataToSourceLoc md pname trans.sourceText
          let cond_expr ← match cond with
            | .det e => located md (toExpr (renameExpr rn e))
            | .nondet => pure { id := .side_effect .Nondet, type := .Boolean, operands := [] : CProverGOTO.Expr }
          let (trans, goto_else_idx) :=
            Imperative.emitCondGoto (CProverGOTO.Expr.not cond_expr) srcLoc trans
          let trans ← coreStmtsToGoto Env pname rn thenb trans
          let (trans, goto_end_idx) := Imperative.emitUncondGoto srcLoc trans
          let else_loc := trans.nextLoc
          let trans := Imperative.emitLabel s!"else_{else_loc}" srcLoc trans
          let trans ← coreStmtsToGoto Env pname rn elseb trans
          let end_loc := trans.nextLoc
          let trans := Imperative.emitLabel s!"end_if_{else_loc}" srcLoc trans
          pure (Imperative.patchGotoTargets trans
            [(goto_else_idx, else_loc), (goto_end_idx, end_loc)])
        else
          let impStmt ← unwrapCmdExt rn stmt
          Imperative.Stmt.toGotoInstructions trans.T pname impStmt trans
      | .loop guard measure invariants body md =>
        if hasCallStmt body then
          let srcLoc := Imperative.metadataToSourceLoc md pname trans.sourceText
          let loop_head := trans.nextLoc
          let trans := Imperative.emitLabel s!"loop_{loop_head}" srcLoc trans
          let guard_expr ← match guard with
            | .det e => located md (toExpr (renameExpr rn e))
            | .nondet => pure { id := .side_effect .Nondet, type := .Boolean, operands := [] : CProverGOTO.Expr }
          let (trans, goto_end_idx) :=
            Imperative.emitCondGoto (CProverGOTO.Expr.not guard_expr) srcLoc trans
          let trans ← coreStmtsToGoto Env pname rn body trans
          let mut backGuard := CProverGOTO.Expr.true
          if !invariants.isEmpty then
            -- CBMC stores the individual loop-invariant clauses as the operands
            -- of the `#spec_loop_invariant` annotation (cf. the C front end).
            let invExprs ← invariants.mapM (fun (_, inv) => located md (toExpr (renameExpr rn inv)))
            let invAnnotation : CProverGOTO.Expr :=
              { id := .multiary .And, type := CProverGOTO.Ty.Boolean,
                operands := invExprs }
            backGuard := backGuard.setNamedField "#spec_loop_invariant" invAnnotation
          match measure with
            | some meas =>
              let meas_expr ← located md (toExpr (renameExpr rn meas))
              -- CBMC treats the operands of `#spec_decreases` as a
              -- lexicographic tuple, so a scalar measure needs one wrapper.
              backGuard := backGuard.setNamedField "#spec_decreases"
                (CProverGOTO.Expr.decreasesAnnotation meas_expr)
            | none => pure ()
          let backInst : CProverGOTO.Instruction :=
            { type := .GOTO, guard := backGuard, target := some loop_head,
              locationNum := trans.nextLoc, sourceLoc := srcLoc }
          let trans := { trans with
            instructions := trans.instructions.push backInst
            nextLoc := trans.nextLoc + 1 }
          let end_loc := trans.nextLoc
          let trans := Imperative.emitLabel s!"end_loop_{loop_head}" srcLoc trans
          pure (Imperative.patchGotoTargets trans [(goto_end_idx, end_loc)])
        else
          let impStmt ← unwrapCmdExt rn stmt
          Imperative.Stmt.toGotoInstructions trans.T pname impStmt trans
      | other => do
        let impStmt ← unwrapCmdExt rn other
        Imperative.Stmt.toGotoInstructions trans.T pname impStmt trans
    coreStmtsToGoto Env pname rn rest trans

/-- `file(line, column): ` for the start of the Core expression location `loc`,
using `sourceText` for line and column (the byte range without it), or `""`
when `loc` has no range. -/
def exprSourcePos (sourceText : Option String) (loc : Core.ExpressionMetadata) : String :=
  if loc.range.isNone then "" else
  let fr : Strata.FileRange := { file := loc.uri.getD (.file ""), range := loc.range }
  s!"{fr.format (sourceText.map Lean.FileMap.ofString) (includeEnd? := false)}: "

/-- The error for the body of function `fname` when the translation rejects an
operation in it for CBMC (`Lambda.LExpr.findCbmcRejected?`), located at that
operation, or `none`. -/
def cbmcRejection? (sourceText : Option String) (fname : String)
    (body : Core.Expression.Expr) : Option Std.Format :=
  (Lambda.LExpr.findCbmcRejected? body).map fun (e, msg) =>
    f!"{exprSourcePos sourceText e.metadata}function {fname}: {msg}"

/-- Source and function context for an error translating `body`. -/
private def functionBodySourcePrefix (sourceText : Option String) (fname : String)
    (body : Core.Expression.Expr) : String :=
  s!"{exprSourcePos sourceText body.metadata}function {fname}: "

/-- The exact context and message for the first CBMC rejection in
`expression`, without a source position. -/
private def contextualCbmcRejection? (context : String)
    (expression : Core.Expression.Expr) : Option String :=
  (Lambda.LExpr.findCbmcRejected? expression).map fun (_, rejection) =>
    s!"{context}{rejection}"

/-- The CBMC rejection in `ax` with its axiom context. -/
private def contextualAxiomRejection? (ax : Core.Axiom) : Option String :=
  (Lambda.LExpr.findCbmcRejected? ax.e).map fun (_, rejection) =>
    s!"axiom {ax.name}: {rejection}"

/-- The first error `procedureToGotoCtx` reports while preparing an axiom,
without its source position. Binder checks precede expression translation. -/
private def contextualAxiomError? (ax : Core.Axiom) : Option String :=
  let context := s!"axiom {ax.name}: "
  match ax.e.findUnsupportedUniversalQuantifierBinder? with
  | some ty => some s!"{context}{Lambda.unsupportedQuantifierBinderError .all (toString (Std.format ty))}"
  | none =>
    match ax.e.findUnsupportedExistentialQuantifierBinder? with
    | some ty => some s!"{context}{Lambda.unsupportedQuantifierBinderError .exist (toString (Std.format ty))}"
    | none => contextualAxiomRejection? ax

/-- Add source and axiom context to an expression-translation error. The
classifier separately requires exact equality with the expected rejection, so
an unrelated translator failure remains internal. -/
private def contextualizeAxiomTranslationError (sourceText : Option String)
    (ax : Core.Axiom) (error : Std.Format) : Std.Format :=
  f!"{exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: {error}"

/-- The diagnostics shared by route-limitation classifiers and their
translation error sites. -/
private def procedurePolymorphicError : String :=
  "[procedureToGotoCtx] Polymorphic procedures unsupported."

private def functionPolymorphicError : String :=
  "[functionToGotoCtx] Polymorphic functions unsupported."

private def functionNoBodyError (fname : String) : String :=
  s!"[functionToGotoCtx] Function {fname} has no body."

/-- The statements of a CFG body that the search for a refused operation covers: each block's
commands, the loop invariants in its metadata and the condition of its conditional jump, the
invariants and the condition as `assume`s. -/
def cfgRejectionStatements (g : Core.DetCFG) : Core.Statements :=
  g.blocks.flatMap fun (_, b) =>
    b.cmds.map (fun c => (.cmd c : Core.Statement)) ++
      b.md.loopInvariantValues.filterMap (fun v => match v with
        | .expr e => some (Core.Statement.assume "$invariant" e b.md)
        | _ => none) ++
      (match b.transfer with
      | .condGoto c _ _ m => [Core.Statement.assume "$cond" c m]
      | _ => [])

/-- The refusal `procedureToGotoCtx` reports for `p`, whose structured body is
`body`, before renaming: the first operation that the CBMC translation rejects
in the checked preconditions, the checked postconditions and then `body`
(`CoreToGOTO.coreStatementsCbmcRejection?`), with its message on source names
and the source position of its contract clause or statement; `none` when there
is no such operation. Free contract clauses are not translated, so they are not
searched. -/
def procedureCbmcRejection? (sourceText : Option String) (p : Core.Procedure)
    (body : Core.Statements) : Option Std.Format :=
  let checks := (p.spec.preconditions.values ++ p.spec.postconditions.values).filter
    (·.attr == .Default)
  checks.findSome? (fun check =>
      (Lambda.LExpr.findCbmcRejected? check.expr).map fun (_, rejection) =>
        f!"{Imperative.sourcePosPrefix check.md sourceText}{rejection}") <|>
    CoreToGOTO.coreStatementsCbmcRejection? sourceText body

/-- Whether a failed procedure translation is one of the CBMC route's explicit
source-level or type-level rejections. -/
def procedureErrorIsCbmcKnownLimitation (p : Core.Procedure)
    (axioms : List Core.Axiom)
    (distincts : List (Core.Expression.Ident × List Core.Expression.Expr))
    (sourceText : Option String) (error : Std.Format) : Bool :=
  let message := toString error
  let routeLimitation :=
    message == procedurePolymorphicError
  let checks := p.spec.preconditions.values ++ p.spec.postconditions.values
  let prefixes := (CoreToGOTO.coreStatementGotoSourcePrefixes sourceText p.body.statements ++
    checks.map fun check => Imperative.sourcePosPrefix check.md sourceText).eraseDups
  let types := p.header.inputs.values ++ p.header.outputs.values ++
    Core.procCollect Lambda.gotoExprTypes ([·]) p
  let typeMatch := Lambda.gotoTypeErrorMatches types ("" :: prefixes) error
  let ownedMatch := match p.body with
    | .cfg g _ =>
      (procedureCbmcRejection? sourceText p (cfgRejectionStatements g)).map toString == some message
    | _ => match p.body.getStructuredOrEmpty with
      | .ok body => (procedureCbmcRejection? sourceText p body).map toString == some message
      | .error _ => false
  let axiomMatch := axioms.any fun ax =>
    (match contextualAxiomError? ax with
      | some expected => message == exprSourcePos sourceText ax.e.metadata ++ expected
      | none => false) ||
    Lambda.gotoTypeErrorMatches (Lambda.gotoExprTypes ax.e)
      [s!"{exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: "] error
  let distinctMatch := distincts.any fun (name, expressions) =>
    let context := s!"distinct {Core.CoreIdent.toPretty name}: "
    expressions.any fun expression =>
      (match contextualCbmcRejection? context expression with
        | some expected => message == exprSourcePos sourceText expression.metadata ++ expected
        | none => false) ||
      Lambda.gotoTypeErrorMatches (Lambda.gotoExprTypes expression)
        [exprSourcePos sourceText expression.metadata ++ context] error
  routeLimitation || typeMatch || ownedMatch || axiomMatch || distinctMatch

/-- Whether a failed function translation is an explicit CBMC route limitation
or the exact source-level or type-level rejection that `functionToGotoCtx`
reports. -/
def functionErrorIsCbmcKnownLimitation (f : Core.Function)
    (sourceText : Option String) (error : Std.Format) : Bool :=
  let fname := Core.CoreIdent.toPretty f.name
  let message := toString error
  let routeLimitation :=
    message == functionPolymorphicError ||
      message == functionNoBodyError fname
  let bodyTypes := f.body.toList.flatMap Lambda.gotoExprTypes
  let typePrefixes := "" :: f.body.toList.map fun body =>
    functionBodySourcePrefix sourceText fname body
  let typeMatch := Lambda.gotoTypeErrorMatches
    (f.output :: (f.inputs.values ++ bodyTypes)) typePrefixes error
  routeLimitation || typeMatch ||
    f.body.toList.any fun body =>
      (cbmcRejection? sourceText fname body).map toString == some message

/-- The unsupported universal binder in `body` when that is its only CBMC
rejection. Leaving this function body uninterpreted over-approximates its result,
which is sound for assertion checking but not for cover witnesses. -/
def cbmcSkippableUniversalBinder? (body : Core.Expression.Expr) : Option Lambda.LMonoTy :=
  body.findUnsupportedUniversalQuantifierBinder?.filter fun _ =>
    (Lambda.LExpr.findCbmcRejected? body (allowUnsupportedUniversal := true)).isNone

/-- The skippable binder when `error` is specifically the translation error for
that binder. This prevents an unrelated function-translation failure from being
hidden merely because the body also contains an unsupported universal. -/
def cbmcSkippableUniversalError? (body : Core.Expression.Expr)
    (error : Std.Format) : Option Lambda.LMonoTy :=
  cbmcSkippableUniversalBinder? body |>.filter fun ty =>
    (toString error).endsWith
      (toString (Lambda.unsupportedQuantifierBinderError .all (toString (Std.format ty))))

/-- Whether a structured statement list contains a `cover`. Core's existing
irrelevant-axiom analysis deliberately does not prune axioms for cover
obligations, because removing an assumption could create a false witness. -/
private partial def hasCover : List Core.Statement → Bool
  | [] => false
  | .cmd (.cmd (.cover ..)) :: _ => true
  | .block _ body _ :: rest => hasCover body || hasCover rest
  | .ite _ thenBody elseBody _ :: rest =>
    hasCover thenBody || hasCover elseBody || hasCover rest
  | .loop _ _ _ body _ :: rest => hasCover body || hasCover rest
  | _ :: rest => hasCover rest

/-- Names of the operators in `e` that the GOTO translation emits.
Quantifier triggers are omitted because GOTO does not serialize them. -/
private partial def gotoOpNames {T : Lambda.LExprParamsT} {L : Type} : Lambda.LExpr T L → List String
  | .op _ name _ => [name.name]
  | .const .. | .bvar .. | .read .. => []
  | .abs _ _ _ body => gotoOpNames body
  | .quant _ _ _ _ _ body => gotoOpNames body
  | .app _ fn arg => gotoOpNames fn ++ gotoOpNames arg
  | .ite _ cond thenExpr elseExpr =>
    gotoOpNames cond ++ gotoOpNames thenExpr ++ gotoOpNames elseExpr
  | .eq _ lhs rhs => gotoOpNames lhs ++ gotoOpNames rhs

/-- Function names used to query Core's irrelevant-axiom analysis for a whole
procedure. A CBMC run checks all of the procedure's properties together, so the
query uses the union of the names in its body and contracts. -/
private def procedureAxiomSeeds (p : Core.Procedure) : List String :=
  let specs := (p.spec.preconditions.values ++ p.spec.postconditions.values).map (·.expr)
  (Core.Statements.allExprs p.body.statements ++ specs).flatMap gotoOpNames |>.eraseDups

/-- The axioms to translate for `p`, and warnings for axioms omitted when
CBMC cannot encode them or Core proves they are irrelevant. For a procedure
without a `cover`, dropping any axiom is a sound over-approximation of assertion
checking. A procedure containing a `cover` keeps every axiom, matching Core
verification's cover rule. -/
def cbmcAxiomsForProcedure (program : Core.Program)
    (cache : _root_.Core.IrrelevantAxioms.Cache) (p : Core.Procedure)
    (sourceText : Option String := none) : List Core.Axiom × List String :=
  let axioms := program.decls.filterMap (·.getAxiom?)
  if hasCover p.body.statements then (axioms, []) else
  let irrelevant := Std.HashSet.ofList
    (_root_.Core.IrrelevantAxioms.getIrrelevantAxioms program cache (procedureAxiomSeeds p))
  let pname := Core.CoreIdent.toPretty p.header.name
  axioms.foldl (init := ([], [])) fun (kept, warnings) ax =>
    if let some ty := ax.e.findUnsupportedUniversalQuantifierBinder? then
      let warning := s!"warning: {exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: \
{Lambda.unsupportedQuantifierBinderError .all (toString (Std.format ty))}; omitted because dropping an assumption over-approximates assertion checking for procedure {pname}"
      (kept, warnings ++ [warning])
    else if let some ty := ax.e.findUnsupportedExistentialQuantifierBinder? then
      let warning := s!"warning: {exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: \
{Lambda.unsupportedQuantifierBinderError .exist (toString (Std.format ty))}; omitted because dropping an assumption over-approximates assertion checking for procedure {pname}"
      (kept, warnings ++ [warning])
    else
      match irrelevant.contains ax.name, Lambda.LExpr.findCbmcRejected? ax.e with
      | true, some (e, msg) =>
        let warning := s!"warning: {exprSourcePos sourceText e.metadata}axiom {ax.name}: {msg}; \
omitted because Core's irrelevant-axiom analysis does not reach it from procedure {pname}"
        (kept, warnings ++ [warning])
      | _, _ => (kept ++ [ax], warnings)

/--
Translate a Core procedure into a CProver GOTO context. Axioms and distinct
declarations are emitted as ASSUME instructions at the start of the
body. Procedure contracts (requires/ensures) are attached
as named sub-expressions on the code type.
-/
def procedureToGotoCtx
    (Env : Core.Expression.TyEnv) (p : Core.Procedure)
    (sourceText : Option String := none)
    (axioms : List Core.Axiom := [])
    (distincts :
      List (Core.Expression.Ident × List Core.Expression.Expr) := [])
    : Except Std.Format CoreToGOTO.CProverGOTO.Context := do
  -- TODO: This translation could be split into a two-stage transformation:
  -- 1. structured → cfg (via StructuredToUnstructured)
  -- 2. cfg → CProverGOTO (always operates on CFG, no pattern matching needed)
  -- An abstract procedure is exported with an empty body.
  let cfg? : Option Core.DetCFG := match p.body with
    | .cfg g _ => some g
    | _ => none
  let body ← match cfg? with
    | some _ => pure []
    | none => p.body.getStructuredOrEmpty.mapError fun s => f!"{s}"
  let procedureHasCover := hasCover p.body.statements
  let pname := Core.CoreIdent.toPretty p.header.name
  if !p.header.typeArgs.isEmpty then
    .error f!"{procedurePolymorphicError}"
  let ret_ty := CProverGOTO.Ty.Empty
  let formals := p.header.inputs.keys.map Core.CoreIdent.toPretty
  let formals_tys ← p.header.inputs.values.mapM Lambda.LMonoTy.toGotoType
  -- Report a rejected operation of the contracts or body on source names,
  -- before renaming, and before any other error those translations meet.
  let rejectionBody := match cfg? with
    | some g => cfgRejectionStatements g
    | none => body
  if let some refusal := procedureCbmcRejection? sourceText p rejectionBody then throw refusal
  let new_formals := formals.map (CProverGOTO.mkFormalSymbol pname ·)
  let formals_tys : Map String CProverGOTO.Ty := formals.zip formals_tys
  -- Inout params are in both `inputs` and `outputs`; drop them from `outputs`
  -- so their local-symbol entry can't shadow the formal binding in `rn`.
  let formalsSet : Std.HashSet String := formals.foldl (·.insert ·) ∅
  let pureOutputPairs := (p.header.outputs.keys.map Core.CoreIdent.toPretty).zip
    p.header.outputs.values |>.filter fun (n, _) => !formalsSet.contains n
  let outputs := pureOutputPairs.map (·.1)
  let outputTys := pureOutputPairs.map (·.2)
  let new_outputs := outputs.map (CProverGOTO.mkLocalSymbol pname ·)
  let locals := match cfg? with
    | some g =>
      (g.blocks.flatMap fun (_, b) => b.cmds.flatMap Core.Command.definedVars).map
        Core.CoreIdent.toPretty
    | none => (Imperative.Block.definedVars body false).map Core.CoreIdent.toPretty
  let new_locals := locals.map (CProverGOTO.mkLocalSymbol pname ·)
  -- Base-name substitutions (`x → test::1::x`, etc.).
  let basePairs := formals.zip new_formals ++ outputs.zip new_outputs ++ locals.zip new_locals
  -- Core encodes `old(x)` as a single fvar named `"old x"` (`CoreIdent.mkOld`).
  -- Mirror every base entry with its `old`-prefixed counterpart so `renameExpr`
  -- rewrites `"old x" → "old test::1::x"` before `oldAwareSymbol` strips the
  -- `"old "` prefix; otherwise the pre-state operand is emitted as the bare,
  -- unnamespaced `symbol("x")`, which is unbound in cprover's namespace.
  let oldPairs := basePairs.map fun (k, v) =>
    (Core.CoreIdent.oldStr ++ k, Core.CoreIdent.oldStr ++ v)
  let rn : Std.HashMap String String :=
    (basePairs ++ oldPairs).foldl
      (init := {}) fun m (k, v) => m.insert k v
  -- Seed the type environment with renamed input and output parameter types
  let inputEntries : Map Core.Expression.Ident Core.Expression.Ty :=
    (new_formals.zip p.header.inputs.values).map fun (n, ty) =>
      (((n : Core.CoreIdent)), .forAll [] ty)
  let outputEntries : Map Core.Expression.Ident Core.Expression.Ty :=
    (new_outputs.zip outputTys).map fun (n, ty) =>
      (((n : Core.CoreIdent)), .forAll [] ty)
  let Env' : Core.Expression.TyEnv :=
    Lambda.TEnv.addInNewestContext (T := ⟨Core.ExpressionMetadata, Unit⟩)
      Env (Strata.Util.HMap.ofList (inputEntries ++ outputEntries))
  -- Emit axioms as ASSUME instructions at the start of the body
  let mut axiomInsts : Array CProverGOTO.Instruction := #[]
  let mut axiomLoc : Nat := 0
  for ax in axioms do
    -- Dropping an unsupported axiom is a sound over-approximation for assertions,
    -- but it can create a false witness for a cover.
    if let some ty := ax.e.findUnsupportedUniversalQuantifierBinder? then
      if procedureHasCover then
        throw f!"{exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: {Lambda.unsupportedQuantifierBinderError .all (toString (Std.format ty))}"
      else continue
    if let some ty := ax.e.findUnsupportedExistentialQuantifierBinder? then
      if procedureHasCover then
        throw f!"{exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: {Lambda.unsupportedQuantifierBinderError .exist (toString (Std.format ty))}"
      else continue
    let gotoExpr ← Lambda.LExpr.toGotoExprCtx
      (TBase := ⟨Core.ExpressionMetadata, Unit⟩) [] ax.e
      |>.mapError (contextualizeAxiomTranslationError sourceText ax)
    -- Keep the GOTO-level checks as a backstop for translated expressions.
    if let some ty := gotoExpr.findUnsupportedUniversalQuantifierBinder? then
      if procedureHasCover then
        throw f!"{exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: {Lambda.unsupportedQuantifierBinderError .all (toString (Std.format ty))}"
      else continue
    if let some ty := gotoExpr.findUnsupportedExistentialQuantifierBinder? then
      if procedureHasCover then
        throw f!"{exprSourcePos sourceText ax.e.metadata}axiom {ax.name}: {Lambda.unsupportedQuantifierBinderError .exist (toString (Std.format ty))}"
      else continue
    axiomInsts := axiomInsts.push
      { type := .ASSUME, locationNum := axiomLoc,
        guard := gotoExpr,
        sourceLoc := { CProverGOTO.SourceLocation.nil with
          function := pname, comment := s!"axiom {ax.name}" } }
    axiomLoc := axiomLoc + 1
  -- Emit distinct declarations as pairwise != ASSUME instructions
  for (dname, exprs) in distincts do
    let gotoExprs ← exprs.mapM fun e =>
      Lambda.LExpr.toGotoExprCtx (TBase := ⟨Core.ExpressionMetadata, Unit⟩) [] e
        |>.mapError fun err =>
          f!"{exprSourcePos sourceText e.metadata}distinct {Core.CoreIdent.toPretty dname}: {err}"
    for i in List.range gotoExprs.length do
      for j in List.range gotoExprs.length do
        if i < j then
          let ei := gotoExprs[i]!
          let ej := gotoExprs[j]!
          let neqExpr : CProverGOTO.Expr :=
            { id := .binary .NotEqual, type := .Boolean, operands := [ei, ej] }
          let srcLoc : CProverGOTO.SourceLocation :=
            { CProverGOTO.SourceLocation.nil with
                function := pname
                comment := s!"distinct {Core.CoreIdent.toPretty dname}" }
          axiomInsts := axiomInsts.push
            { type := .ASSUME, locationNum := axiomLoc, guard := neqExpr, sourceLoc := srcLoc }
          axiomLoc := axiomLoc + 1
  let ans ← match cfg? with
    | some g => do
      let cmdToGoto (c : Core.Command)
          (trans : Imperative.GotoTransform Core.Expression.TyEnv) :
          Except Std.Format (Imperative.GotoTransform Core.Expression.TyEnv) :=
        match c with
        | .cmd c' => Imperative.Cmd.toGotoInstructions trans.T pname (renameCmd rn c') trans
        | .call procName _ callArgs md => callToGoto rn procName callArgs md trans
      let renamed : Core.DetCFG :=
        { g with blocks := g.blocks.map fun (l, b) =>
            (l, { b with transfer := match b.transfer with
              | .condGoto c lt lf md => .condGoto (renameExpr rn c) lt lf md
              | t => t }) }
      let t ← Imperative.detCFGToGotoTransformWith Env' pname cmdToGoto renamed (loc := axiomLoc)
        (sourceText := sourceText) (finishJumpsToEnd := true)
      let toExpr := Lambda.LExpr.toGotoExprCtx
        (TBase := ⟨Core.ExpressionMetadata, Unit⟩) []
      let mut insts := axiomInsts ++ t.instructions
      for (label, blk) in g.blocks do
        let invs := blk.md.loopInvariantValues.filterMap fun v => match v with
          | .expr e => some e
          | _ => none
        unless invs.isEmpty do
          let invExprs ← invs.mapM (fun e => toExpr (renameExpr rn e))
          let annotation : CProverGOTO.Expr :=
            { id := .multiary .And, type := CProverGOTO.Ty.Boolean, operands := invExprs }
          match insts.find? (fun i => i.labels == [label]) with
          | some head =>
            insts := insts.map fun i =>
              if i.target == some head.locationNum && i.locationNum > head.locationNum &&
                  i.guard != .not .true then
                { i with guard := i.guard.setNamedField "#spec_loop_invariant" annotation }
              else i
          | none => pure ()
      pure { t with instructions := insts }
    | none =>
      if hasCallStmt body then
        coreStmtsToGoto Env' pname rn body
          { instructions := axiomInsts, nextLoc := axiomLoc, T := Env', sourceText := sourceText }
      else do
        let impBody ← body.mapM (unwrapCmdExt rn)
        Imperative.Stmts.toGotoTransform Env' pname impBody (loc := axiomLoc) (sourceText := sourceText)
          |>.map fun ans => { ans with instructions := axiomInsts ++ ans.instructions }
  let ending_insts : Array CProverGOTO.Instruction :=
    #[{ type := .END_FUNCTION, locationNum := if cfg?.isSome then ans.nextLoc else ans.nextLoc + 1 }]
  let pgm := { name := pname,
               parameterIdentifiers := new_formals.toArray,
               instructions := ans.instructions ++ ending_insts }
  -- Translate procedure contracts to GOTO JSON annotations
  -- Free specs (CheckAttr.Free) are assumed but not checked, so we skip them.
  let mut contracts : List (String × Lean.Json) := []
  let preChecks := p.spec.preconditions.values.filter (fun c => c.attr == .Default)
  let postChecks := p.spec.postconditions.values.filter (fun c => c.attr == .Default)
  let checkToGoto (c : Core.Procedure.Check) :=
    Imperative.withSourcePos c.md sourceText
      (Lambda.LExpr.toGotoExprCtx (TBase := ⟨Core.ExpressionMetadata, Unit⟩) []
        (renameExpr rn c.expr))
  if !preChecks.isEmpty then
    let preGoto ← preChecks.mapM checkToGoto
    let preJson ← (preGoto.mapM CProverGOTO.exprToJson).mapError (fun e => f!"{e}")
    contracts := contracts ++ [("#spec_requires",
      Lean.Json.mkObj [("id", ""), ("sub", Lean.Json.arr preJson.toArray)])]
  if !postChecks.isEmpty then
    let postGoto ← postChecks.mapM checkToGoto
    let postJson ← (postGoto.mapM CProverGOTO.exprToJson).mapError (fun e => f!"{e}")
    contracts := contracts ++ [("#spec_ensures",
      Lean.Json.mkObj [("id", ""), ("sub", Lean.Json.arr postJson.toArray)])]
  -- Build localTypes map for output parameters (so they get proper types in symbol table)
  let output_tys ← outputTys.mapM Lambda.LMonoTy.toGotoType
  let localTypes : Std.HashMap String CProverGOTO.Ty :=
    (outputs.zip output_tys).foldl (init := {}) fun m (k, v) => m.insert k v
  let ctx : CoreToGOTO.CProverGOTO.Context :=
    { program := pgm, formals := formals_tys, ret := ret_ty,
      locals := outputs ++ locals, contracts := contracts,
      localTypes := localTypes, covers := ans.covers }
  return ctx

/--
Translate a Core function into a CProver GOTO context.
The body is emitted as a single SET_RETURN_VALUE instruction.
-/
def functionToGotoCtx
    (_Env : Core.Expression.TyEnv) (f : Core.Function)
    (sourceText : Option String := none)
    : Except Std.Format CoreToGOTO.CProverGOTO.Context := do
  let fname := Core.CoreIdent.toPretty f.name
  if !f.typeArgs.isEmpty then
    .error f!"{functionPolymorphicError}"
  let some body := f.body
    | .error f!"{functionNoBodyError fname}"
  let ret_ty ← Lambda.LMonoTy.toGotoType f.output
  let formals := f.inputs.keys.map Core.CoreIdent.toPretty
  let formals_tys ← f.inputs.values.mapM Lambda.LMonoTy.toGotoType
  -- Report a rejected operation on source names before translating the body.
  if let some refusal := cbmcRejection? sourceText fname body then throw refusal
  let new_formals := formals.map (CProverGOTO.mkFormalSymbol fname ·)
  let formals_tys : Map String CProverGOTO.Ty := formals.zip formals_tys
  let rn : Std.HashMap String String :=
    (formals.zip new_formals).foldl (init := {}) fun m (k, v) => m.insert k v
  let bodyExpr := renameExpr rn body
  let gotoBody ← Lambda.LExpr.toGotoExpr bodyExpr |>.mapError fun error =>
    f!"{functionBodySourcePrefix sourceText fname body}{error}"
  let retInst : CProverGOTO.Instruction :=
    { type := .SET_RETURN_VALUE, code := .set_return_value gotoBody, locationNum := 0 }
  let endInst : CProverGOTO.Instruction :=
    { type := .END_FUNCTION, locationNum := 1 }
  let pgm := { name := fname,
               parameterIdentifiers := new_formals.toArray,
               instructions := #[retInst, endInst] }
  return { program := pgm, formals := formals_tys, ret := ret_ty, locals := [] }

/--
Translate the transitive closure of eligible top-level Core functions
reachable — via `function_application` nodes — from the seed names. A
function is *eligible* when it is monomorphic and carries a body; its GOTO
translation is a real function body (`functionToGotoCtx`) that CBMC's symex
can execute once call sites are hoisted (`Context.hoistFnApps`). This
closure includes recursive functions; `collectHoistableFuncCtxs` decides
whether they keep their bodies. Bodiless functions are not emitted: their
applications remain uninterpreted. A function whose body fails to translate is
skipped (left uninterpreted) rather than failing the pipeline; the skipped
names are returned so the caller can warn, since a silently uninterpreted
call otherwise looks like a clean verification result.
-/
private partial def collectUsedFuncCtxs
    (Env : Core.Expression.TyEnv)
    (eligible : Std.HashMap String Core.Function)
    (queue : List String) (defined : Std.HashSet String)
    (acc : List (String × CoreToGOTO.CProverGOTO.Context))
    (dropped : List (String × Std.Format)) :
    List (String × CoreToGOTO.CProverGOTO.Context) × Std.HashSet String
      × List (String × Std.Format) :=
  match queue with
  | [] => (acc, defined, dropped)
  | n :: rest =>
    if defined.contains n then
      collectUsedFuncCtxs Env eligible rest defined acc dropped
    else
      match eligible.get? n with
      | none => collectUsedFuncCtxs Env eligible rest defined acc dropped
      | some f =>
        match functionToGotoCtx Env f with
        | .error e =>
          collectUsedFuncCtxs Env eligible rest defined acc ((n, e) :: dropped)
        | .ok fctx =>
          let more := (CProverGOTO.collectFnApps fctx.program).map (·.name)
          collectUsedFuncCtxs Env eligible (rest ++ more) (defined.insert n)
            (acc ++ [(n, fctx)]) dropped

/--
Names of the emitted functions that lie on a call cycle among themselves:
`n` is recursive when it reaches itself through the defined callees of the
emitted bodies. Calls to functions outside `defined` stay uninterpreted, so
they do not close a cycle.
-/
private def recursiveFuncs
    (usedCtxs : List (String × CoreToGOTO.CProverGOTO.Context))
    (defined : Std.HashSet String) : List String :=
  let callees : Std.HashMap String (List String) :=
    usedCtxs.foldl (init := {}) fun m (n, c) =>
      m.insert n ((CProverGOTO.collectFnApps c.program).map (·.name) |>.filter defined.contains)
  -- Depth-first reachability, bounded by the number of emitted functions.
  let reaches (start : String) : Bool := Id.run do
    let mut seen : Std.HashSet String := {}
    let mut stack := callees.getD start []
    for _ in [0:usedCtxs.length * usedCtxs.length + 1] do
      match stack with
      | [] => return false
      | n :: rest =>
        stack := rest
        if n == start then return true
        if !seen.contains n then
          seen := seen.insert n
          stack := callees.getD n [] ++ stack
    return false
  usedCtxs.filterMap fun (n, _) => if reaches n then some n else none

/--
Like `collectUsedFuncCtxs`, but additionally keeps out of `defined` every
function that has an application hoisting must leave in place — under a
quantifier, in a spec annotation (`CProverGOTO.residualFnApps`), or in the
procedure's contracts. Such an application needs its callee to remain a
`mathematical_function` symbol, which a function with an emitted GOTO body
cannot also be, so such a function stays uninterpreted everywhere and none
of its applications is hoisted.

Unless `hoistRecursive` is set, functions on a call cycle
(`recursiveFuncs`) are kept out of `defined` as well. Symex unwinds a
recursive GOTO call just as it unwinds a loop, so a call whose recursion
depth is symbolic (e.g. a list-processing prelude function on a list of
symbolic length) diverges unless cbmc is given an `--unwind` bound; only
callers that supply one should opt in.

Excluding a function can only shrink the set of emitted bodies, so the loop
terminates.
-/
private partial def collectHoistableFuncCtxs
    (Env : Core.Expression.TyEnv)
    (eligible : Std.HashMap String Core.Function)
    (ctx : CoreToGOTO.CProverGOTO.Context)
    (hoistRecursive : Bool) :
    List (String × CoreToGOTO.CProverGOTO.Context) × Std.HashSet String
      × List (String × Std.Format) :=
  let seeds := (CProverGOTO.collectFnApps ctx.program).map (·.name)
  let (usedCtxs, defined, dropped) := collectUsedFuncCtxs Env eligible seeds {} [] []
  let residual := CProverGOTO.residualFnApps ctx.program
    ++ ctx.contracts.flatMap (fun (_, j) => CProverGOTO.jsonFnAppNames j)
    ++ usedCtxs.flatMap (fun (_, c) => CProverGOTO.residualFnApps c.program)
  let recursive := if hoistRecursive then [] else recursiveFuncs usedCtxs defined
  let excluded := (residual ++ recursive).filter defined.contains
  if excluded.isEmpty then (usedCtxs, defined, dropped)
  else
    collectHoistableFuncCtxs Env (excluded.foldl (init := eligible) (·.erase ·)) ctx
      hoistRecursive

/-- The bodies of the functions in `funcs` that `ctx`'s procedure reaches: those
it applies anywhere GOTO emits (its instructions, quantifier bodies, spec
annotations and contracts), and transitively those their bodies apply.
Quantifier triggers do not count because GOTO does not serialize them. -/
private def reachableFuncBodies (funcs : List Core.Function)
    (ctx : CoreToGOTO.CProverGOTO.Context) : List (String × Core.Expression.Expr) := Id.run do
  let bodies : Std.HashMap String Core.Expression.Expr :=
    funcs.foldl (init := {}) fun m f =>
      match f.body with
      | some b => m.insert (Core.CoreIdent.toPretty f.name) b
      | none => m
  let mut queue := (CProverGOTO.collectFnApps ctx.program).map (·.name)
    ++ CProverGOTO.residualFnApps ctx.program
    ++ ctx.contracts.flatMap (fun (_, j) => CProverGOTO.jsonFnAppNames j)
  let mut seen : Std.HashSet String := {}
  let mut found : List (String × Core.Expression.Expr) := []
  -- Each function is expanded at most once, so `bodies.size` rounds suffice.
  for _ in [0:bodies.size + 1] do
    let pending := queue.filter fun n => !seen.contains n && bodies.contains n
    if pending.isEmpty then break
    queue := []
    for n in pending.eraseDups do
      seen := seen.insert n
      let body := bodies.getD n default
      found := found ++ [(n, body)]
      queue := queue ++ gotoOpNames body
  return found

/--
Emit a procedure context and its associated functions as combined
symtab/goto JSON. Emits a real GOTO function body for every eligible
top-level function in `topLevelFuncs` reachable from the procedure
(`collectHoistableFuncCtxs`), then hoists their applications to statement-level
`FUNCTION_CALL` instructions (`Context.hoistFnApps`) so CBMC executes the
bodies instead of treating the calls as uninterpreted. With the default
`topLevelFuncs := []` nothing is hoisted. `Env` is the type environment the
function bodies are translated in. Recursive functions stay uninterpreted
unless `hoistRecursive` is set; set it only when cbmc runs with an
`--unwind` bound. A function body that cannot be translated stays
uninterpreted, with a warning. It is an error, located with `sourceText`, when
the translation rejects an operation for CBMC
(`Lambda.LExpr.findCbmcRejected?`) in the body of any function the procedure
reaches, hoisted or not. An unsupported universal binder may instead leave the
function uninterpreted, with a warning, when the procedure has no `cover`;
this over-approximates assertion checking. Prints a warning when the emitted programs apply a
string operator that stays uninterpreted
(`Imperative.cbmcUninterpretedStringOps`), and fails when an uninterpreted
operator reaches a procedure with a `cover`
(`CoreToGOTO.uninterpretedCoverError?`).
-/
def emitProc (procName : String)
    (mainCtx : CoreToGOTO.CProverGOTO.Context)
    (extraSyms : Lean.Json) (moduleName : String)
    (topLevelFuncs : List Core.Function := [])
    (Env : Core.Expression.TyEnv := Lambda.TEnv.default)
    (hoistRecursive : Bool := false)
    (sourceText : Option String := none)
    (moreProcs : List (String × CoreToGOTO.CProverGOTO.Context) := [])
    : IO (Lean.Json × Lean.Json) := do
  let procNames : Std.HashSet String := moreProcs.foldl (·.insert ·.1) {}
  -- The procedures are emitted one by one, but which functions they reach is decided over all
  -- of them, as one context holding all their instructions, contracts and covers.
  let ctx : CoreToGOTO.CProverGOTO.Context := moreProcs.foldl (init := mainCtx) fun acc (_, c) =>
    { acc with
      program := { acc.program with instructions := acc.program.instructions ++ c.program.instructions }
      contracts := acc.contracts ++ c.contracts
      covers := acc.covers ++ c.covers }
  let eligible : Std.HashMap String Core.Function :=
    topLevelFuncs.foldl (init := {}) fun m f =>
      if f.body.isSome && f.typeArgs.isEmpty then
        m.insert (Core.CoreIdent.toPretty f.name) f
      else m
  -- A rejected reached body is normally an error. An unsupported universal
  -- binder may stay uninterpreted for assertion checking: arbitrary function
  -- results over-approximate the real body. Covers keep the strict rule because
  -- an arbitrary interpretation could create a false witness.
  let mut skippedUniversal : Std.HashSet String := {}
  for (n, body) in reachableFuncBodies topLevelFuncs ctx do
    if let some msg := cbmcRejection? sourceText n body then
      if ctx.covers.isEmpty && (cbmcSkippableUniversalBinder? body).isSome then
        skippedUniversal := skippedUniversal.insert n
        IO.eprintln s!"warning: {msg}; its body is not emitted and its applications remain uninterpreted"
      else
        throw (IO.userError s!"{msg}")
  let (usedCtxs, defined, dropped) := collectHoistableFuncCtxs Env eligible ctx hoistRecursive
  for (n, e) in dropped do
    unless skippedUniversal.contains n do
      IO.eprintln s!"warning: top-level function {n} could not be translated to GOTO ({e}); its applications remain uninterpreted"
  let mainCtx := mainCtx.hoistFnApps defined procName
  let procCtxs := moreProcs.map fun (n, c) => (n, c.hoistFnApps defined n)
  let allFuncCtxs := usedCtxs.map fun (n, c) =>
    (n, c.hoistFnApps defined n)
  if let some w := CoreToGOTO.uninterpretedStringOpsWarning
      (mainCtx.program :: (procCtxs ++ allFuncCtxs).map (·.2.program)) then
    IO.eprintln w
  let json ← IO.ofExcept (CoreToGOTO.CProverGOTO.Context.toJson procName mainCtx)
  let mut symtabObj := match json.symtab with | .obj m => m | _ => .empty
  let mut gotoFns := match json.goto with
    | .obj m => match m.toList.find? (·.1 == "functions") with
      | some (_, .arr fns) => fns | _ => #[]
    | _ => #[]
  for (name, pctx) in procCtxs do
    let pjson ← IO.ofExcept (CoreToGOTO.CProverGOTO.Context.toJson name pctx)
    match pjson.symtab with
    | .obj m => for (k, v) in m.toList do
        if k == name || !(procNames.contains k || defined.contains k) then
          symtabObj := symtabObj.insert k v
    | _ => pure ()
    match pjson.goto with
    | .obj m => match m.toList.find? (·.1 == "functions") with
      | some (_, .arr fns) => gotoFns := gotoFns ++ fns
      | _ => pure ()
    | _ => pure ()
  for (funcName, fctx) in allFuncCtxs do
    let fjson ← IO.ofExcept (CoreToGOTO.CProverGOTO.Context.toJson funcName fctx)
    match fjson.symtab with
    | .obj m => for (k, v) in m.toList do
        -- A defined function's key is written only by its own context: any other
        -- context's entry under that key is a nil-valued symbol synthesized for a
        -- hoisted call's callee reference (`Context.toJson`'s `extraSymbols`), and
        -- inserting it would clobber the real function symbol whenever the
        -- reference is processed after the definition. Definitions win,
        -- independent of emission order.
        if k == funcName || !(defined.contains k || procNames.contains k) then
          symtabObj := symtabObj.insert k v
    | _ => pure ()
    match fjson.goto with
    | .obj m => match m.toList.find? (·.1 == "functions") with
      | some (_, .arr fns) => gotoFns := gotoFns ++ fns
      | _ => pure ()
    | _ => pure ()
  match extraSyms with
  | .obj m => for (k, v) in m.toList do
      symtabObj := symtabObj.insert k v
  | _ => pure ()
  let symtab := CProverGOTO.wrapSymtab symtabObj (moduleName := moduleName)
  let goto := Lean.Json.mkObj [("functions", Lean.Json.arr gotoFns)]
  if let some e := CoreToGOTO.uninterpretedCoverError? ctx.covers
      (CProverGOTO.jsonFnAppNames symtab ++ CProverGOTO.jsonFnAppNames goto) then
    throw (IO.userError e)
  return (symtab, goto)

/-! ## High-level pipeline steps

Composable building blocks for translating Core programs to GOTO.
-/

/-- Type-check a Core program using the standard context and factory.
    Returns the type-checked program, with its type ascriptions erased when `eraseAscriptions`,
    and the resulting type environment. A program that is checked again keeps its ascriptions:
    they may be what fixes an instance. -/
public def typeCheckCore (program : Core.Program)
    (factory : @Lambda.Factory Core.CoreLParams := Core.Factory)
    (eraseAscriptions : Bool := true)
    : Except String (Core.Program × Core.Expression.TyEnv) := do
  let Ctx := { Core.initTyContext with functions := factory }
  let Env := Lambda.TEnv.default
  match Core.Program.typeCheck Ctx Env program with
  | .ok (tcPgm, Env') =>
    return (if eraseAscriptions then tcPgm.eraseAscriptions else tcPgm, Env')
  | .error e => throw s!"{e.format none}"

/-- `p` with each call of a procedure in `procs` made a call without a result: such a procedure is
    emitted as a GOTO function of its own (`procedureToGotoCtx`), which returns nothing. -/
private def voidCallsTo (procs : Std.HashSet String) (p : CProverGOTO.Program) : CProverGOTO.Program :=
  { p with instructions := p.instructions.map fun i =>
      match i.type, i.code.operands with
      | .FUNCTION_CALL, [_, callee, args] =>
        match callee.id with
        | .nullary (.symbol n) =>
          if procs.contains n then
            { i with code := { i.code with operands := [{ id := .nullary .nil, type := .Empty },
                CProverGOTO.Expr.symbol n
                  (CProverGOTO.Ty.mkFunctionType (callee.type.subtypes.drop 1) .Empty), args] } }
          else i
        | _ => i
      | _, _ => i }

/-- Translate a type-checked Core program to CProver GOTO JSON files.
    Finds an entry-point procedure from `entryPoints` (defaulting to
    `["main", "__main__"]`), translates it to GOTO, and writes
    `<baseName>.symtab.json` and `<baseName>.goto.json`. Recursive top-level
    functions get GOTO bodies only with `hoistRecursive` (see `emitProc`). Each procedure in
    `calledProcs` is emitted as a GOTO function of its own, and the calls of it as calls without a
    result (`voidCallsTo`). -/
public def coreToGotoFiles (tcPgm : Core.Program) (Env : Core.Expression.TyEnv)
    (baseName : String)
    (sourceText : Option String := none)
    (entryPoints : List String := ["main", "__main__"])
    (hoistRecursive : Bool := false)
    (calledProcs : List String := [])
    : EIO String Unit := do
  let findProc (name : String) := tcPgm.decls.find? fun d =>
      match d with
      | .proc p _ => Core.CoreIdent.toPretty p.header.name == name
      | _ => false
  let mainDecl ← match entryPoints.findSome? findProc with
    | some d => pure d
    | none => throw s!"No entry-point procedure found (tried {entryPoints})"
  let some p := mainDecl.getProc?
    | throw "entry point is not a procedure"
  -- Always use "main" as the GOTO function name (CBMC expects --function main)
  let procName := "main"
  let axiomCache := _root_.Core.IrrelevantAxioms.Cache.build tcPgm
  let (axioms, axiomWarnings) := cbmcAxiomsForProcedure tcPgm axiomCache p sourceText
  for w in axiomWarnings do
    let _ ← IO.eprintln w |>.toBaseIO
  let distincts := tcPgm.decls.filterMap fun d => match d with
    | .distinct name es _ => some (name, es) | _ => none
  let voids : Std.HashSet String := calledProcs.foldl (·.insert ·) {}
  let moreProcs ← calledProcs.mapM fun n => do
    let some (.proc q _) := findProc n
      | throw s!"GOTO export: no procedure '{n}' to emit"
    let (qAxioms, qWarnings) := cbmcAxiomsForProcedure tcPgm axiomCache q sourceText
    for w in qWarnings do
      let _ ← IO.eprintln w |>.toBaseIO
    match procedureToGotoCtx Env q sourceText (axioms := qAxioms) (distincts := distincts) with
    | .error e => throw s!"{e}"
    | .ok c => pure (n, { c with program := voidCallsTo voids c.program })
  match procedureToGotoCtx Env p sourceText (axioms := axioms) (distincts := distincts)
        |>.map (fun c => { c with program := voidCallsTo voids c.program }) with
  | .error e => throw s!"{e}"
  | .ok ctx =>
    let extraSyms ← match collectExtraSymbols tcPgm with
      | .ok s => pure (Lean.toJson s)
      | .error e => throw s!"{e}"
    let topLevelFuncs := tcPgm.decls.flatMap fun d => match d with
      | .func f _ => [f]
      | .recFuncBlock fs _ => fs
      | _ => []
    let (symtab, goto) ←
      match ← emitProc procName ctx extraSyms (moduleName := baseName)
              (topLevelFuncs := topLevelFuncs) (Env := Env)
              (hoistRecursive := hoistRecursive) (sourceText := sourceText)
              (moreProcs := moreProcs) |>.toBaseIO with
      | .ok r => pure r
      | .error e => throw s!"{e}"
    let symTabFile := s!"{baseName}.symtab.json"
    let gotoFile := s!"{baseName}.goto.json"
    match ← writeJsonFile symTabFile symtab |>.toBaseIO with
    | .ok () => pure ()
    | .error e => throw s!"Error writing {symTabFile}: {e}"
    match ← writeJsonFile gotoFile goto |>.toBaseIO with
    | .ok () => pure ()
    | .error e => throw s!"Error writing {gotoFile}: {e}"
    let _ ← IO.println s!"Written {symTabFile} and {gotoFile}" |>.toBaseIO

/-- The statements that check a call to `entry` from an arbitrary state: havoc its parameters,
    `assume` its preconditions, then call the procedure named `callee` with them (`entry` itself,
    or a transparent copy of it). Inlining the call then checks `entry`'s body under its
    preconditions, as Core's "preconditions are assumed for the body" semantics says (otherwise
    the back-end's synthesized harness leaves inputs unconstrained and reports spurious
    failures). -/
private def harnessStmts (entry : Core.Procedure) (callee : String)
    (tyArgs : Option (List Core.Expression.Ty) := none) (outputs : Bool := true) :
    List Core.Statement :=
  let md : Imperative.MetaData Core.Expression := #[]
  let inKeys := entry.header.inputs.keys
  let outKeys := if outputs then entry.header.outputs.keys else []
  let inDecls : List Core.Statement := entry.header.inputs.toList.map (fun (id, ty) =>
    .cmd (.cmd (.init id (.forAll [] ty) .nondet md)))
  let outOnlyDecls : List Core.Statement := if !outputs then [] else
    (entry.header.outputs.toList.filter (fun (id, _) => id ∉ inKeys)).map (fun (id, ty) =>
      .cmd (.cmd (.init id (.forAll [] ty) .nondet md)))
  let assumes : List Core.Statement := entry.spec.preconditions.toList.mapIdx (fun i (_, chk) =>
    .cmd (.cmd (.assume s!"harness_pre_{i}" chk.expr md)))
  let inArgs : List (Imperative.CallArg Core.Expression) := entry.header.inputs.toList.map (fun (id, _) =>
    if id ∈ outKeys then .inoutArg id else .inArg (.read default id none))
  let outArgs : List (Imperative.CallArg Core.Expression) := if !outputs then [] else
    (entry.header.outputs.toList.filter (fun (id, _) => id ∉ inKeys)).map (fun (id, _) =>
      .outArg id)
  inDecls ++ outOnlyDecls ++ assumes ++ [.call callee tyArgs (inArgs ++ outArgs) md]

/-- The name of the transparent copy of the opaque procedure `name` that a check block calls. -/
private def checkedCopyName (name : String) : String := s!"{name}$checked"

/-- The name of the parameterless procedure that checks the procedure `name` (`harnessStmts`). -/
private def checkName (name : String) : String := s!"{name}$check"

/-- A transparent parameterless procedure named `name` whose body is `body`. -/
private def paramlessProc (name : String) (body : List Core.Statement) : Core.Procedure :=
  { header := { name := ⟨name, ()⟩, typeArgs := [], inputs := [], outputs := [] },
    spec := { preconditions := [], postconditions := [] },
    body := .structured body false }

/-- One of the statement lists `blocks`, chosen nondeterministically. -/
private def chooseOne : List (List Core.Statement) → List Core.Statement
  | [] => []
  | [b] => b
  | b :: rest => [.ite .nondet b (chooseOne rest) #[]]

/-- The nullary type at which a generic body is checked for a type variable that a call leaves
    unconstrained, as procedure inlining instantiates such a variable with a nullary type. -/
private def defaultCheckType : String := "$__opaqueCheckTy"

/-- The concrete type instances at which the procedures `start` of the type-checked `program`
    and the procedures they reach call each generic procedure, in order of discovery. A call in a
    generic procedure's body is read at that procedure's instance, so the instances are those at
    which inlining the callers into `start` would inline the callee. A type variable that a call
    leaves unconstrained (a call without type arguments, or one whose type arguments keep a type
    variable) is instantiated with `defaultCheckType`, so every called generic body is checked at
    least once. -/
private def genericCallInstances (program : Core.Program) (start : List Core.Procedure) :
    Except String (List (Core.Procedure × List Lambda.LMonoTy)) :=
  let closeOver (ty : Lambda.LMonoTy) : Lambda.LMonoTy :=
    ty.subst (Lambda.Subst.ofZip ty.freeVars (ty.freeVars.map fun _ => .tcons defaultCheckType []))
  let instanceAt (S : Lambda.Subst) (q : Core.Procedure) (cs : Core.CallSite) :
      List Lambda.LMonoTy :=
    match cs.tyArgs with
    | some tys => tys.map fun t => closeOver ((Lambda.LTy.toMonoTypeUnsafe t).subst S)
    | none => q.header.typeArgs.map fun _ => .tcons defaultCheckType []
  -- Each round visits the calls of the procedures found in the previous one; the instances are
  -- finite in a program without polymorphic recursion. A search that runs out of fuel with new
  -- instances left fails, so that no instance is left unchecked.
  let rec go (fuel : Nat) (found : List (Core.Procedure × List Lambda.LMonoTy))
      (frontier : List (Core.Procedure × Lambda.Subst)) :
      Except String (List (Core.Procedure × List Lambda.LMonoTy)) :=
    match fuel, frontier with
    | _, [] => pure found
    | 0, _ => throw "GOTO export: the type instances of the generic opaque procedures do not \
        terminate (polymorphic recursion), so their bodies cannot all be checked"
    | fuel + 1, _ =>
      let next := frontier.flatMap fun (p, S) => p.callSites.filterMap fun cs =>
        match program.findProcByString? cs.procName with
        | some q => if q.header.typeArgs.isEmpty then none else some (q, instanceAt S q cs)
        | none => none
      let new := next.foldl (init := []) fun acc (q, tys) =>
        if (found ++ acc).any (fun (q', tys') => q'.header.name == q.header.name && tys' == tys)
        then acc else acc ++ [(q, tys)]
      go fuel (found ++ new) (new.map fun (q, tys) => (q, Lambda.Subst.ofZip q.header.typeArgs tys))
  go (8 * (program.decls.length + 1)) [] (start.map (·, Lambda.Subst.empty))

/-- Prepare the type-checked `program` for a GOTO export of the entry `entry`, so that every
    body the export should check is in the GOTO `main`. An opaque procedure (`Body.isOpaque`) is
    inlined as its contract, so the inlining of `main` does not check its body. So for each opaque
    procedure with a body (`Body.isOpaqueWithBody`) that the entry reaches, `program` gets a
    transparent copy (`checkedCopyName`), and `main` runs, nondeterministically, either the entry's
    own check or the check of one such procedure from an arbitrary state (`harnessStmts`). A
    generic opaque procedure is checked once for each concrete type instance at which the entry
    reaches it (`genericCallInstances`), since a GOTO program has no type variables. The entry's
    own check is its body when the entry is a parameterless `main` without a contract and a
    structured body, and otherwise a call to a transparent copy of it from an arbitrary state; it
    comes first, so its properties keep their numbers. A parameterless entry with nothing to check
    is exported as it is. When the entry reaches a generic opaque procedure with a body, it fails if
    the type instances of the generic procedures do not terminate.

    Inlining folds a callee only into structured code, so a copy whose body is a CFG is not
    inlined: it is emitted as a GOTO function of its own, which the check calls, and which asserts
    the postconditions where it finishes. A generic one gets a copy for each instance. Besides the
    program, the result names those copies. -/
private def withOpaqueBodyChecks (program : Core.Program) (entry : Core.Procedure) :
    Except String (Core.Program × List String) := do
  let entryName := Core.CoreIdent.toPretty entry.header.name
  let reached := program.toProcedureCG.getAllCalleesClosure [entryName]
  let reachedProcs := (entryName :: reached).eraseDups.filterMap program.findProcByString?
  let concreteOpaque := reachedProcs.filter fun q =>
    q.body.isOpaqueWithBody && q.header.typeArgs.isEmpty &&
      Core.CoreIdent.toPretty q.header.name != "main"
  -- The instance search runs only when a generic opaque body needs checking, so that a program
  -- without one exports whatever its generic procedures do.
  let instances ←
    if reachedProcs.any fun q => q.body.isOpaqueWithBody && !q.header.typeArgs.isEmpty then
      genericCallInstances program (reachedProcs.filter (·.header.typeArgs.isEmpty))
    else pure []
  let genericOpaque := instances.filter fun (q, _) => q.body.isOpaqueWithBody
  -- A parameterless entry, `main` or another (`__main__`), with nothing to check is exported as
  -- it is, as the export picks it as the GOTO `main` (`coreToGotoFiles`).
  let paramlessMain := entryName == "main" && entry.header.inputs.isEmpty
  if entry.header.inputs.isEmpty && concreteOpaque.isEmpty && genericOpaque.isEmpty then
    return (program, [])
  -- A parameterless `main` without a contract is checked as its body. Any other entry is checked
  -- through a call to its copy, since a contract on the combined `main` would also govern the
  -- other checks.
  let entryInline := paramlessMain && entry.spec.preconditions.isEmpty &&
    entry.spec.postconditions.isEmpty
  -- The procedures checked through a transparent copy, each with its type instances (`none` for
  -- a procedure that is not generic). A structured copy asserts the non-free postconditions after
  -- its body, as `ProcBodyVerify` does: inlining a callee runs only its body, and callers assume
  -- them.
  let concreteChecked := (if entryInline then [] else [entry]) ++
    concreteOpaque.filter fun q => Core.CoreIdent.toPretty q.header.name != entryName
  let isCfg (q : Core.Procedure) : Bool := q.body matches .cfg _ _
  let copiedProcs := concreteChecked ++
    ((genericOpaque.filter (!isCfg ·.1)).map (·.1)).foldl (init := []) fun acc q =>
      if acc.any (·.header.name == q.header.name) then acc else acc ++ [q]
  let copyBody (q : Core.Procedure) : Core.Procedure.Body :=
    let posts := Imperative.Check.asserts (q.spec.postconditions.toList.filter (·.2.attr = .Default))
    match q.body with
    | .structured ss _ =>
      .structured (.block s!"body_{Core.CoreIdent.toPretty q.header.name}" ss #[] ::
        posts.map Imperative.Stmt.cmd) false
    | .cfg g _ =>
      let inKeys := q.header.inputs.keys
      let outInits : List Core.Command :=
        (q.header.outputs.toList.filter (·.1 ∉ inKeys)).map fun (x, ty) =>
          .cmd (.init x (.forAll [] ty) .nondet #[])
      .cfg { g with blocks := g.blocks.map fun (l, b) =>
        let b := if l == g.entry then { b with cmds := outInits ++ b.cmds } else b
        (l, match b.transfer with
          | .finish _ => { b with cmds := b.cmds ++ posts }
          | _ => b) } false
    | .abstract => .abstract
  -- A copy that is a GOTO function of its own has no outputs: such a function returns nothing,
  -- so they are locals of its body (`copyBody`), which the check does not read.
  let copyHeader (q : Core.Procedure) (name : String) : Core.Procedure.Header :=
    { q.header with name := ⟨name, ()⟩, outputs := if isCfg q then [] else q.header.outputs }
  -- A copy that is a GOTO function of its own carries no contract: its body asserts the
  -- postconditions, and a contract would have `goto-instrument` instrument it as one.
  let copySpec (q : Core.Procedure) : Core.Procedure.Spec :=
    if isCfg q then { q.spec with preconditions := [], postconditions := [] } else q.spec
  let copies : List Core.Decl := copiedProcs.map fun q =>
    .proc { q with
      header := copyHeader q (checkedCopyName (Core.CoreIdent.toPretty q.header.name))
      spec := copySpec q
      body := copyBody q } #[]
  -- The copy of a generic procedure with a CFG body at the `i`th instance `tys`, which is not
  -- generic, since a GOTO function has no type variables.
  let instanceName (q : Core.Procedure) (i : Nat) : String :=
    s!"{checkedCopyName (Core.CoreIdent.toPretty q.header.name)}{i}"
  let instanceCopies : List Core.Decl := genericOpaque.zipIdx.filterMap fun ((q, tys), i) =>
    match q.body with
    | .cfg g o =>
      let S := Lambda.Subst.ofZip q.header.typeArgs tys
      let substCheck (c : Core.Procedure.Check) : Core.Procedure.Check :=
        { c with expr := Lambda.LExpr.applyTypeSubst c.expr S }
      let inst : Core.Procedure := { q with
        header := { q.header with
          name := ⟨instanceName q i, ()⟩, typeArgs := []
          inputs := q.header.inputs.map fun (x, t) => (x, t.subst S)
          outputs := q.header.outputs.map fun (x, t) => (x, t.subst S) }
        spec := { q.spec with
          preconditions := q.spec.preconditions.map fun (l, c) => (l, substCheck c)
          postconditions := q.spec.postconditions.map fun (l, c) => (l, substCheck c) }
        body := .cfg { g with blocks := g.blocks.map fun (l, b) =>
          (l, Core.Statement.BasicBlock.subst S b) } o }
      some (.proc { inst with
        header := copyHeader inst (instanceName q i), body := copyBody inst, spec := copySpec inst } #[])
    | _ => none
  -- Each check runs in its own parameterless procedure, so that inlining it into `main` gives
  -- its locals fresh names. A generic one declares its parameters at the instance's types and
  -- calls the copy at them.
  let concreteChecks : List (String × List Core.Statement) := concreteChecked.map fun q =>
    let n := Core.CoreIdent.toPretty q.header.name
    (checkName n, harnessStmts q (checkedCopyName n) (outputs := !isCfg q))
  let genericChecks : List (String × List Core.Statement) := genericOpaque.zipIdx.map
    fun ((q, tys), i) =>
      let n := Core.CoreIdent.toPretty q.header.name
      let S := Lambda.Subst.ofZip q.header.typeArgs tys
      let stmts := if isCfg q then harnessStmts q (instanceName q i) (outputs := false)
        else harnessStmts q (checkedCopyName n) (some (tys.map (Lambda.LTy.forAll [])))
      (s!"{checkName n}{i}", stmts.map (Core.Statement.Statement.subst S))
  let checks := concreteChecks ++ genericChecks
  let checkProcs : List Core.Decl := checks.map fun (n, body) => .proc (paramlessProc n body) #[]
  let callCheck (n : String) : List Core.Statement := [.call n none [] #[]]
  let entryCheck : List Core.Statement :=
    match entryInline, entry.body with
    | true, .structured ss _ => ss
    | _, _ => callCheck (checkName entryName)
  let otherChecks := (checks.filter fun (n, _) => n != checkName entryName).map (·.1)
  let calleeChecks := otherChecks.map callCheck
  -- A parameterless `main` without a contract keeps its header; only its body gains the checks.
  -- A CFG body gains them as a first block that jumps, nondeterministically, to the body's own
  -- entry or to a block that calls one check, each emitted as a GOTO function of its own.
  let mainBody := chooseOne (entryCheck :: calleeChecks)
  let (main, mainCalls) : Core.Procedure × List String :=
    match entryInline, entry.body with
    | true, .structured _ _ => ({ entry with body := .structured mainBody false }, [])
    | true, .cfg g o =>
      let md : Imperative.MetaData Core.Expression := #[]
      let choice (i : Nat) : Core.CoreIdent := ⟨s!"$check_choice_{i}", ()⟩
      let checkLabel (i : Nat) : String := s!"$check_{i}"
      let choose : List (String × Imperative.DetBlock String Core.Command Core.Expression) :=
        otherChecks.zipIdx.map fun (_, i) =>
          (s!"$choose_{i}",
           { cmds := [.cmd (.init (choice i) (.forAll [] .bool) .nondet md)]
             transfer := .condGoto (.read default (choice i) (some .bool)) (checkLabel i)
               (if i + 1 < otherChecks.length then s!"$choose_{i + 1}" else g.entry) md })
      let calls := otherChecks.zipIdx.map fun (n, i) =>
        (checkLabel i, ({ cmds := [.call n none [] md], transfer := .finish md } :
          Imperative.DetBlock String Core.Command Core.Expression))
      let entryLabel := if otherChecks.isEmpty then g.entry else "$choose_0"
      ({ entry with body := .cfg { g with entry := entryLabel, blocks := choose ++ calls ++ g.blocks } o },
       otherChecks)
    | _, _ => (paramlessProc "main" mainBody, [])
  -- The nullary type `defaultCheckType`, which a generic instance may use.
  let defaultDecl : List Core.Decl :=
    if genericOpaque.isEmpty then [] else [Core.Decl.opaqueType defaultCheckType]
  let isMain (d : Core.Decl) : Bool := match d with
    | .proc q _ => Core.CoreIdent.toPretty q.header.name == "main"
    | _ => false
  -- The new `main` takes the place, and the metadata, of the old one, so that the procedures
  -- placed after it may still call it; the copies and checks go right before it, since `main`
  -- calls them, at the start of its procedure block and tagged as members when it has one, so
  -- that they may call every procedure `main` may. Without an old `main`, all of them go last.
  let ds := program.decls
  let newDecls : List Core.Decl := match ds.findIdx? isMain with
    | none => ds ++ copies ++ instanceCopies ++ checkProcs ++ [.proc main #[]]
    | some i =>
      let tag := ds[i]!.procBlockTag?
      let sameBlock := ((ds.take i).reverse.takeWhile fun d =>
        tag.isSome && d.procBlockTag? == tag).length
      let replaced := ds.set i (Core.Decl.proc main ds[i]!.metadata)
      let inBlock : Core.Decl → Core.Decl := match tag with
        | some t => Core.Decl.withProcBlockTag t
        | none => id
      replaced.take (i - sameBlock) ++ (copies ++ instanceCopies ++ checkProcs).map inBlock ++
        replaced.drop (i - sameBlock)
  let called := mainCalls ++ (copiedProcs.filter isCfg).map (checkedCopyName <| Core.CoreIdent.toPretty ·.header.name) ++
    (genericOpaque.zipIdx.filter (isCfg ·.1.1)).map fun ((q, _), i) => instanceName q i
  return ({ program with decls := defaultDecl ++ newDecls }, called)

/--
Type-check, inline procedures, and emit CProver GOTO JSON files.
-/
public def inlineCoreToGotoFiles (program : Core.Program)
    (baseName : String)
    (sourceText : Option String := none)
    (entryPoints : List String := ["main", "__main__"])
    (factory : @Lambda.Factory Core.CoreLParams := Core.Factory)
    (hoistRecursive : Bool := false)
    : EIO String Unit := do
  -- The GOTO `main` checks the entry (a parameter-carrying entry through a harness that havocs
  -- its parameters, assumes its preconditions and calls it) and the body of every opaque
  -- procedure the entry reaches (`withOpaqueBodyChecks`); the inliner then folds them in.
  let findEntry (name : String) := program.decls.find? fun d =>
    match d with | .proc p _ => Core.CoreIdent.toPretty p.header.name == name | _ => false
  -- The body checks read the type instances of calls, which type checking fills in, so the
  -- program is type-checked again after they are added.
  let (tcPgm0, _) ← match typeCheckCore program factory (eraseAscriptions := false) with
    | .ok r => pure r
    | .error msg => throw msg
  let program := match entryPoints.findSome? findEntry with
    | some (.proc p _) =>
      match tcPgm0.findProcByString? (Core.CoreIdent.toPretty p.header.name) with
      | some p' => withOpaqueBodyChecks tcPgm0 p'
      | none => pure (program, [])
    | _ => pure (program, [])
  let (program, called) ← match program with
    | .ok p => pure p
    | .error msg => throw msg
  let (tcPgm, Env) ← match typeCheckCore program factory with
    | .ok r => pure r
    | .error msg => throw msg
  let phase := Core.procedureInliningPipelinePhase
    { doInline := (fun _caller callee _ => callee ≠ "main" && !called.contains callee), maxIters := some 10 }
  let inlined ← match Core.Transform.run tcPgm (fun prog => do
      let (_, prog') ← phase.transform prog; return prog') with
    | .ok r => pure r
    | .error msg => throw (toString msg)
  coreToGotoFiles inlined Env baseName sourceText entryPoints
    (hoistRecursive := hoistRecursive) (calledProcs := called)

end -- public section

end Strata
