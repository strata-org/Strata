/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataDDM.AST
public import StrataLaurel.Implementation.LaurelAST

namespace Strata
namespace Laurel

public section

open Std (ToFormat Format format)
open Strata (Uri FileRange SourceRange)
open StrataDDM (QualifiedIdent Arg Decimal)
open Lean.Parser (InputContext)
open Imperative (MetaData)

structure TransState where
  /-- The file the program being translated came from. Compiler-embedded
      preludes name their defining `.lean` file and set `synthesized`. -/
  uri : Uri
  /-- True when the source is a compiler-embedded prelude rather than a user
      file. Only affects the Core `MetaData` provenance; `FileRange`s still
      name `uri` so every AST node carries a real file. -/
  synthesized : Bool := false
  errors : Array String

abbrev TransM := StateT TransState (Except String)

def TransM.run (uri : Uri) (m : TransM α) (synthesized : Bool := false) : Except String α :=
  match StateT.run m { uri := uri, synthesized := synthesized, errors := #[] } with
  | .ok (v, _) => .ok v
  | .error e => .error e

def TransM.error (msg : String) : TransM α :=
  throw msg

private def SourceRange.toFileRange (uri : Uri) (sr : SourceRange) : FileRange :=
  ⟨ uri, sr ⟩

private def getArgFileRange (arg : Arg) : TransM FileRange := do
  return SourceRange.toFileRange (← get).uri arg.ann

def getArgMetaData (arg : Arg) : TransM (Imperative.MetaData Core.Expression) := do
  let s ← get
  return if s.synthesized then
    Imperative.MetaData.ofProvenance (.synthesized .laurelParse)
  else
    Imperative.MetaData.ofSourceRange s.uri arg.ann

def checkOp (op : StrataDDM.Operation) (name : QualifiedIdent) (argc : Nat) :
  TransM Unit := do
  if op.name != name then
    TransM.error s!"Op name mismatch! \n\
                   Name: {repr name}\n\
                   Op: {repr op}"
  if op.args.size != argc then
    TransM.error s!"Op arg count mismatch! \n\
                   Expected: {argc}\n\
                   Got: {op.args.size}\n\
                   Op: {repr op}"
  return ()

def translateIdent (arg : Arg) : TransM Identifier := do
  let .ident _ id := arg
    | TransM.error s!"translateIdent expects ident"
  let source ← getArgFileRange arg
  return { text := id, source := source }

def translateBool (arg : Arg) : TransM Bool := do
  match arg with
  | .expr (.fn _ name) =>
    match name with
    | q`Init.boolTrue => return true
    | q`Init.boolFalse => return false
    | _ => TransM.error s!"translateBool expects boolTrue or boolFalse, got {repr name}"
  | .op op =>
    match op.name with
    | q`Init.boolTrue => return true
    | q`Init.boolFalse => return false
    | _ => TransM.error s!"translateBool expects boolTrue or boolFalse, got {repr op.name}"
  | x => TransM.error s!"translateBool expects expression or operation, got {repr x}"

instance : Inhabited Parameter where
  default := { name := "" , type := default }

def mkHighTypeMd (t : HighType) (source : FileRange) : HighTypeMd := { val := t, source := source }
def mkStmtExprMd (e : StmtExpr) (source : FileRange) : StmtExprMd := { val := e, source := source }

def translateNat (arg : Arg) : TransM Nat := do
  let .num _ n := arg
    | TransM.error s!"translateNat expects num literal"
  return n

def translateHighType (arg : Arg) : TransM HighTypeMd := do
  let src ← getArgFileRange arg
  match _harg : arg with
  | .op op =>
    -- Dispatch on the operator name via `if` chains and match `op.args.toList`;
    -- this structure lets Lean generate the match equations needed for
    -- well-founded recursion.
    if op.name == q`Laurel.intType then return mkHighTypeMd .TInt src
    else if op.name == q`Laurel.boolType then return mkHighTypeMd .TBool src
    else if op.name == q`Laurel.float64Type then return mkHighTypeMd .TFloat64 src
    else if op.name == q`Laurel.realType then return mkHighTypeMd .TReal src
    else if op.name == q`Laurel.stringType then return mkHighTypeMd .TString src
    else if op.name == q`Laurel.bvType then
      match op.args.toList with
      | [widthArg] =>
        let width ← translateNat widthArg
        return mkHighTypeMd (.TBv width) src
      | _ => TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
    else if op.name == q`Laurel.coreType then
      match op.args.toList with
      | [.ident _ name] => return mkHighTypeMd (.UserDefined name) src
      | _ => TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
    else if op.name == q`Laurel.totalMapType then
      match _hargs : op.args.toList with
      | [keyArg, valArg] =>
        let keyType ← translateHighType keyArg
        let valType ← translateHighType valArg
        return mkHighTypeMd (.TMap keyType valType) src
      | _ => TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
    else if op.name == q`Laurel.compositeType then
      match op.args.toList with
      | [nameArg] =>
        let name ← translateIdent nameArg
        return mkHighTypeMd (.UserDefined name) src
      | _ => TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
    else if op.name == q`Laurel.appliedType then
      match _hargsApp : op.args.toList with
      | [baseArg, argsArg] =>
        let base ← translateIdent baseArg
        -- The type arguments arrive as one `CommaSepBy` arg: a `.seq` for two or
        -- more, the bare type itself for one. Both recurse (a type argument can
        -- be another application, `Option<Option<int>>`); `attach` carries each
        -- element's membership proof for the termination argument.
        let args ← match _hseqApp : argsArg with
          | .seq _ .comma elems => elems.toList.attach.mapM (fun ⟨a, _⟩ => translateHighType a)
          | _ => do let a ← translateHighType argsArg; pure [a]
        return mkHighTypeMd (.Applied (mkHighTypeMd (.UserDefined base) src) args) src
      | _ => TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
    else if op.name == q`Laurel.parenType then
      -- Parenthesized type: unwrap to the inner type. Parens carry no semantics;
      -- they exist only so the pretty-printer's parenthesization of a non-atomic
      -- type (e.g. `(Option<int>)`) re-parses.
      match _hargsParen : op.args.toList with
      | [innerArg] => translateHighType innerArg
      | _ => TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
    else if op.name == q`Laurel.arrayType then
      match _hargsArray : op.args.toList with
      | [elemArg] => return mkHighTypeMd (.TArray (← translateHighType elemArg)) src
      | _ => TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
    else TransM.error s!"translateHighType: unsupported type operator {repr op.name}"
  | _ => TransM.error s!"translateHighType expects operation"
  termination_by sizeOf arg
  decreasing_by
    -- `totalMapType`: two direct args of `op`.
    all_goals (try (
      have hmk : keyArg ∈ op.args := by
        have h1 : keyArg ∈ op.args.toList := by simp [_hargs]
        simpa using h1
      have hmv : valArg ∈ op.args := by
        have h1 : valArg ∈ op.args.toList := by simp [_hargs]
        simpa using h1
      have h2k := Array.sizeOf_lt_of_mem hmk
      have h2v := Array.sizeOf_lt_of_mem hmv
      subst _harg
      cases op
      simp at h2k h2v ⊢
      omega))
    -- `appliedType`, one type argument: the argument arg itself is a direct arg.
    all_goals (try (
      have hm : argsArg ∈ op.args := by
        have h1 : argsArg ∈ op.args.toList := by simp [_hargsApp, _hseqApp]
        simpa using h1
      have h2 := Array.sizeOf_lt_of_mem hm
      subst _harg
      cases op
      simp at h2 ⊢
      omega))
    -- `appliedType`, two or more: element of the `.seq` that is a direct arg, so
    -- the chain is element < seq elements < op.args < the `.op` node.
    all_goals (try (
      have hmem : a ∈ elems := by simpa using ‹a ∈ elems.toList›
      have h1 := Array.sizeOf_lt_of_mem hmem
      have hm : argsArg ∈ op.args := by
        have h := show argsArg ∈ op.args.toList by simp [_hargsApp, _hseqApp]
        simpa using h
      have h2 := Array.sizeOf_lt_of_mem hm
      subst _harg
      cases op
      simp [_hseqApp] at h1 h2 ⊢
      omega))
    -- `parenType`: the inner type is a direct arg.
    all_goals (try (
      have hm : innerArg ∈ op.args := by
        have h1 : innerArg ∈ op.args.toList := by simp [_hargsParen]
        simpa using h1
      have h2 := Array.sizeOf_lt_of_mem hm
      subst _harg
      cases op
      simp at h2 ⊢
      omega))
    -- `arrayType`: the element type is a direct arg.
    all_goals (try (
      have hm : elemArg ∈ op.args := by
        have h1 : elemArg ∈ op.args.toList := by simp [_hargsArray]
        simpa using h1
      have h2 := Array.sizeOf_lt_of_mem hm
      subst _harg
      cases op
      simp at h2 ⊢
      omega))


def translateString (arg : Arg) : TransM String := do
  let .strlit _ s := arg
    | TransM.error s!"translateString expects string literal"
  return s

def translateDecimal (arg : Arg) : TransM Decimal := do
  let .decimal _ d := arg
    | TransM.error s!"translateDecimal expects decimal literal"
  return d

def translateParameter (arg : Arg) : TransM Parameter := do
  let .op op := arg
    | TransM.error s!"translateParameter expects operation"
  match op.name, op.args with
  | q`Laurel.parameter, #[arg0, arg1] =>
    let name ← translateIdent arg0
    let paramType ← translateHighType arg1
    return { name := name, type := paramType }
  | q`Laurel.parameter, args =>
    TransM.error s!"parameter needs two arguments, not {args.size}"
  | _, _ =>
    TransM.error s!"translateParameter expects parameter operation, got {repr op.name}"

def translateParameters (arg : Arg) : TransM (List Parameter) := do
  match arg with
  | .seq _ .comma args =>
    args.toList.mapM translateParameter
  | _ => pure []

/-- Parse an `Option TypeParams` arg (`<T, U>`) into the list of type-parameter
    identifiers. Absent (monomorphic) yields `[]`. -/
private def translateTypeParams (arg : Arg) : TransM (List Identifier) := do
  match arg with
  | .option _ (some (.op op)) =>
    match op.name, op.args with
    | q`Laurel.typeParams, #[paramsArg] =>
      match paramsArg with
      | .seq _ .comma args => args.toList.mapM translateIdent
      | single => do let i ← translateIdent single; pure [i]
    | _, _ => TransM.error s!"Expected typeParams operation, got {repr op.name}"
  | _ => pure []

/-- Parse an `Option NewTypeArgs` arg (`<int, bool>` on a `new`) into the list of
    type arguments. Absent (bare `new C`) yields `[]`. Mirrors `appliedType`. -/
private def translateNewTypeArgs (arg : Arg) : TransM (List HighTypeMd) := do
  match arg with
  | .option _ (some (.op op)) =>
    match op.name, op.args with
    | q`Laurel.newTypeArgs, #[argsArg] =>
      match argsArg with
      | .seq _ .comma args => args.toList.mapM translateHighType
      | single => do let a ← translateHighType single; pure [a]
    | _, _ => TransM.error s!"Expected newTypeArgs operation, got {repr op.name}"
  | _ => pure []

instance : Inhabited Procedure where
  default := {
    name := ""
    inputs := []
    outputs := []
    preconditions := []
    decreases := none
    invokeOn := none
    body := .Transparent { val := .LiteralBool true, source := default }
  }

def getBinaryOp? (name : QualifiedIdent) : Option Operation :=
  match name with
  | q`Laurel.add => some Operation.Add
  | q`Laurel.sub => some Operation.Sub
  | q`Laurel.mul => some Operation.Mul
  | q`Laurel.div => some Operation.Div
  | q`Laurel.mod => some Operation.Mod
  | q`Laurel.divT => some Operation.DivT
  | q`Laurel.modT => some Operation.ModT
  | q`Laurel.eq => some Operation.Eq
  | q`Laurel.neq => some Operation.Neq
  | q`Laurel.gt => some Operation.Gt
  | q`Laurel.lt => some Operation.Lt
  | q`Laurel.le => some Operation.Leq
  | q`Laurel.ge => some Operation.Geq
  | q`Laurel.and => some Operation.And
  | q`Laurel.or => some Operation.Or
  | q`Laurel.andThen => some Operation.AndThen
  | q`Laurel.orElse => some Operation.OrElse
  | q`Laurel.implies => some Operation.Implies
  | q`Laurel.strConcat => some Operation.StrConcat
  | _ => none

def getUnaryOp? (name : QualifiedIdent) : Option Operation :=
  match name with
  | q`Laurel.not => some Operation.Not
  | q`Laurel.neg => some Operation.Neg
  | _ => none

/-- Translate a `Seq InvariantClause` into the list of invariant conditions,
    using `translate` for each clause body. Shared by the `while`, `forLoop`,
    and `doWhile` arms. Takes `translate` as a parameter so it can stay outside
    the `translateStmtExpr` mutual block and thus be a total `def`. -/
def translateInvariantClauses (translate : Arg → TransM StmtExprMd) (arg : Arg) :
    TransM (List StmtExprMd) := do
  match arg with
  | .seq _ _ clauses => clauses.toList.mapM fun clause => match clause with
      | .op invOp => match invOp.name, invOp.args with
        | q`Laurel.invariantClause, #[exprArg] => translate exprArg
        | _, _ => TransM.error "Expected invariantClause"
      | _ => TransM.error "Expected operation"
  | _ => pure []

mutual

partial def translateStmtExpr (arg : Arg) : TransM StmtExprMd := do
  let src ← getArgFileRange arg
  match arg with
  | .op op => match op.name, op.args with
    | q`Laurel.assert, #[arg0, errMsgArg] =>
      let cond ← translateStmtExpr arg0
      let summary ← match errMsgArg with
        | .option _ (some (.op errOp)) => match errOp.name, errOp.args with
          | q`Laurel.errorSummary, #[strArg] => do
            let msg ← translateString strArg
            pure (some msg)
          | _, _ => pure none
        | _ => pure none
      return mkStmtExprMd (.Assert cond summary false) src
    | q`Laurel.check, #[arg0, errMsgArg] =>
      let cond ← translateStmtExpr arg0
      let summary ← match errMsgArg with
        | .option _ (some (.op errOp)) => match errOp.name, errOp.args with
          | q`Laurel.errorSummary, #[strArg] => do
            let msg ← translateString strArg
            pure (some msg)
          | _, _ => pure none
        | _ => pure none
      return mkStmtExprMd (.Assert cond summary true) src
    | q`Laurel.assume, #[arg0] =>
      let cond ← translateStmtExpr arg0
      return mkStmtExprMd (.Assume cond) src
    | q`Laurel.throw, #[arg0] =>
      let value ← translateStmtExpr arg0
      return mkStmtExprMd (.Throw value) src
    | q`Laurel.tryCatch, #[bodyArg, catchSeqArg, finallyArg] =>
      let body ← translateStmtExpr bodyArg
      let catches ← match catchSeqArg with
        | .seq _ _ clauses => clauses.toList.mapM fun arg => match arg with
            | .op cOp => match cOp.name, cOp.args with
              | q`Laurel.catchClause, #[bindingArg, guardArg, cBodyArg] => do
                let binding ← translateIdent bindingArg
                let predicate ← match guardArg with
                  | .option _ (some (.op gOp)) => match gOp.name, gOp.args with
                    | q`Laurel.catchGuard, #[pArg] => translateStmtExpr pArg >>= (pure ∘ some)
                    | _, _ => pure none
                  | _ => pure none
                let cBody ← translateStmtExpr cBodyArg
                pure ({ binding := binding, predicate := predicate, body := cBody } : CatchClause)
              | _, _ => TransM.error "Expected catchClause"
            | _ => TransM.error "Expected operation"
        | _ => pure []
      let finally? ← match finallyArg with
        | .option _ (some (.op fOp)) => match fOp.name, fOp.args with
          | q`Laurel.finallyClause, #[fBodyArg] => translateStmtExpr fBodyArg >>= (pure ∘ some)
          | _, _ => pure none
        | _ => pure none
      return mkStmtExprMd (.Try body catches finally?) src
    | q`Laurel.block, #[arg0] =>
      let stmts ← translateSeqCommand arg0
      return mkStmtExprMd (.Block stmts none [] none) src
    | q`Laurel.labelledBlock, #[arg0, arg1, invSeqArg] =>
      let stmts ← translateSeqCommand arg0
      let label ← translateIdent arg1
      let invariants ← translateInvariantClauses translateStmtExpr invSeqArg
      return mkStmtExprMd (.Block stmts (some label.text) invariants none) src
    | q`Laurel.exit, #[arg0] =>
      let label ← translateIdent arg0
      return mkStmtExprMd (.Goto label.text .blockEnd) src
    | q`Laurel.goto, #[arg0] =>
      let label ← translateIdent arg0
      return mkStmtExprMd (.Goto label.text .blockStart) src
    | q`Laurel.literalBool, #[arg0] => return mkStmtExprMd (.LiteralBool (← translateBool arg0)) src
    | q`Laurel.int, #[arg0] =>
      let n ← translateNat arg0
      return mkStmtExprMd (.LiteralInt n) src
    | q`Laurel.real, #[arg0] =>
      let d ← translateDecimal arg0
      return mkStmtExprMd (.LiteralDecimal d) src
    | q`Laurel.string, #[arg0] =>
      let s ← translateString arg0
      return mkStmtExprMd (.LiteralString s) src
    | q`Laurel.bvLiteral, #[valueArg, widthArg] =>
      let value ← translateNat valueArg
      let width ← translateNat widthArg
      return mkStmtExprMd (.LiteralBv value width) src
    | q`Laurel.hole, #[] => return mkStmtExprMd (.Hole true none) src
    | q`Laurel.nondetHole, #[] => return mkStmtExprMd (.Hole false none) src
    | q`Laurel.varDecl, #[arg0, typeArg, assignArg] =>
      let name ← translateIdent arg0
      -- The type annotation is optional. When absent, the declaration's type is
      -- recovered by the resolution pass: synthesized from the initializer for
      -- `var x := e`, or `Unknown` (with a diagnostic) for `var x`.
      let varType? ← match typeArg with
        | .option _ (some (.op typeOp)) => match typeOp.name, typeOp.args with
          | q`Laurel.typeAnnotation, #[typeArg0] => (some <$> translateHighType typeArg0)
          | _, _ => TransM.error s!"Variable {name} has a malformed type annotation"
        | .option _ none => pure none
        | _ => TransM.error s!"Variable {name} has a malformed type annotation"
      let value ← match assignArg with
        | .option _ (some (.op assignOp)) => match assignOp.args with
          | #[assignArg0] => translateStmtExpr assignArg0 >>= (pure ∘ some)
          | _ => TransM.error s!"assignArg {repr assignArg} didn't match expected pattern for variable {name}"
        | .option _ none => pure none
        | _ => TransM.error s!"assignArg {repr assignArg} didn't match expected pattern for variable {name}"
      match value with
      | some init => return mkStmtExprMd (.Assign [⟨.Declare ⟨name, varType?⟩, src⟩] init) src
      | none => return mkStmtExprMd (.Var (.Declare ⟨name, varType?⟩)) src
    | q`Laurel.identifier, #[arg0] =>
      let name ← translateIdent arg0
      return mkStmtExprMd (.Var (.Local name)) src
    | q`Laurel.parenthesis, #[arg0] => translateStmtExpr arg0
    | q`Laurel.assign, #[arg0, arg1] =>
      let target ← translateStmtExpr arg0
      let targetVar : VariableMd ← match target.val with
        | .Var v => pure ⟨v, target.source⟩
        | _ => TransM.error s!"assign target must be a variable or field access"
      let value ← translateStmtExpr arg1
      return mkStmtExprMd (.Assign [targetVar] value) src
    | q`Laurel.preIncr, #[arg0] =>
      let target ← translateIncrDecrTarget arg0 "preIncr"
      return mkStmtExprMd (.IncrDecr .Pre .Incr target) src
    | q`Laurel.preDecr, #[arg0] =>
      let target ← translateIncrDecrTarget arg0 "preDecr"
      return mkStmtExprMd (.IncrDecr .Pre .Decr target) src
    | q`Laurel.postIncr, #[arg0] =>
      let target ← translateIncrDecrTarget arg0 "postIncr"
      return mkStmtExprMd (.IncrDecr .Post .Incr target) src
    | q`Laurel.postDecr, #[arg0] =>
      let target ← translateIncrDecrTarget arg0 "postDecr"
      return mkStmtExprMd (.IncrDecr .Post .Decr target) src
    | q`Laurel.addAssign, #[arg0, arg1] =>
      let target ← translateIncrDecrTarget arg0 "+="
      return mkStmtExprMd (.CompoundAssign .Add target (← translateStmtExpr arg1)) src
    | q`Laurel.subAssign, #[arg0, arg1] =>
      let target ← translateIncrDecrTarget arg0 "-="
      return mkStmtExprMd (.CompoundAssign .Sub target (← translateStmtExpr arg1)) src
    | q`Laurel.mulAssign, #[arg0, arg1] =>
      let target ← translateIncrDecrTarget arg0 "*="
      return mkStmtExprMd (.CompoundAssign .Mul target (← translateStmtExpr arg1)) src
    | q`Laurel.divAssign, #[arg0, arg1] =>
      let target ← translateIncrDecrTarget arg0 "/="
      return mkStmtExprMd (.CompoundAssign .Div target (← translateStmtExpr arg1)) src
    | q`Laurel.modAssign, #[arg0, arg1] =>
      let target ← translateIncrDecrTarget arg0 "%="
      return mkStmtExprMd (.CompoundAssign .Mod target (← translateStmtExpr arg1)) src
    | q`Laurel.strConcatAssign, #[arg0, arg1] =>
      let target ← translateIncrDecrTarget arg0 "^="
      return mkStmtExprMd (.CompoundAssign .StrConcat target (← translateStmtExpr arg1)) src
    | q`Laurel.multiAssign, #[targetsSeq, valueArg] =>
      let targets ← match targetsSeq with
        | .seq _ .comma args => args.toList.mapM fun targ => do
          let tSrc ← getArgFileRange targ
          let .op top := targ
            | TransM.error s!"multiAssign target expects operation"
          match top.name, top.args with
          | q`Laurel.assignTargetDecl, #[nameArg, typeArg] =>
            let name ← translateIdent nameArg
            -- Like varDecl's, the annotation is optional; resolution infers the type from the callee's corresponding output.
            let ty? ← match typeArg with
              | .option _ (some (.op typeOp)) => match typeOp.name, typeOp.args with
                | q`Laurel.typeAnnotation, #[typeArg0] => (some <$> translateHighType typeArg0)
                | _, _ => TransM.error s!"Assign target {name} has a malformed type annotation"
              | .option _ none => pure none
              | _ => TransM.error s!"Assign target {name} has a malformed type annotation"
            pure (⟨.Declare ⟨name, ty?⟩, tSrc⟩ : VariableMd)
          | q`Laurel.assignTargetPath, #[pathArg] =>
            let path ← translateFieldPath pathArg
            match path.val with
            | .Var v => pure (⟨v, tSrc⟩ : VariableMd)
            | _ => TransM.error "multiAssign: a parenthesized expression is not an assignment target"
          | _, _ => TransM.error s!"multiAssign: unexpected target {repr top.name}"
        | _ => pure []
      let value ← translateStmtExpr valueArg
      return mkStmtExprMd (.Assign targets value) src
    | q`Laurel.new, #[nameArg, typeArgsArg] =>
      let name ← translateIdent nameArg
      let typeArgs ← translateNewTypeArgs typeArgsArg
      return mkStmtExprMd (.New name typeArgs) src
    | q`Laurel.newArray, #[typeArg, lengthArg] =>
      let elementType ← translateHighType typeArg
      return mkStmtExprMd (.NewArray elementType (← translateStmtExpr lengthArg)) src
    | q`Laurel.arrayElement, #[arrayArg, indexArg] =>
      let array ← translateStmtExpr arrayArg
      return mkStmtExprMd (.Var (.ArrayElement array (← translateStmtExpr indexArg))) src
    | q`Laurel.isType, #[targetArg, typeArg] =>
      let target ← translateStmtExpr targetArg
      let ty ← translateHighType typeArg
      return mkStmtExprMd (.IsType target ty) src
    | q`Laurel.asType, #[targetArg, typeArg] =>
      let target ← translateStmtExpr targetArg
      let ty ← translateHighType typeArg
      return mkStmtExprMd (.AsType target ty) src
    | q`Laurel.call, #[arg0, argsSeq] =>
      let callee ← translateStmtExpr arg0
      let argsList ← match argsSeq with
        | .seq _ .comma args => args.toList.mapM translateStmtExpr
        | _ => pure []
      -- `obj#method(args)` parses as `call(fieldAccess(obj, method), args)`.
      -- Treat such calls as instance-method calls; everything else stays a
      -- static call by callee text (empty when the callee is a higher-order
      -- expression — preserved to match prior behavior).
      match callee.val with
      | .Var (.Field target fieldName) =>
        return mkStmtExprMd (.Call (some target) fieldName argsList []) src
      | .Var (.Local name) =>
        -- `resume(target [, value])` and `has_next(target)` flow through the
        -- same `Laurel.call` production; special-case them by callee text
        -- into dedicated coroutine AST nodes so the inverse (A→C) can
        -- recognize and reprint them. Everything else is a static call.
        if name.text == "resume" then
          match argsList with
          | [target] => return mkStmtExprMd (.Resume target none) src
          | [target, value] => return mkStmtExprMd (.Resume target (some value)) src
          | _ => TransM.error s!"resume expects 1 or 2 arguments, got {argsList.length}"
        else if name.text == "has_next" then
          match argsList with
          | [target] => return mkStmtExprMd (.HasNext target) src
          | _ => TransM.error s!"has_next expects 1 argument, got {argsList.length}"
        else
          return mkStmtExprMd (.Call none name argsList []) src
      | _ =>
        return mkStmtExprMd (.Call none (mkId "") argsList []) src
    | q`Laurel.return, #[arg0, moreArg] =>
      let value ← match arg0 with
        | .option _ (some valArg) => some <$> translateStmtExpr valArg
        | _ => pure none
      let more ← match moreArg with
        | .option _ (some (.op moreOp)) => match moreOp.name, moreOp.args with
          | q`Laurel.returnMore, #[valuesSeq] => match valuesSeq with
            | .seq _ .comma vals => vals.toList.mapM translateStmtExpr
            | _ => pure []
          | _, _ => pure []
        | _ => pure []
      if value.isNone && !more.isEmpty then
        TransM.error "return: value list cannot begin with a comma"
      else
        return mkStmtExprMd (.Return (value.toList ++ more)) src
    | q`Laurel.yield, _ => return mkStmtExprMd .Yield src
    | q`Laurel.ifThenElse, #[arg0, arg1, elseArg] =>
      let cond ← translateStmtExpr arg0
      let thenBranch ← translateStmtExpr arg1
      let elseBranch ← match elseArg with
        | .option _ (some (.op elseOp)) => match elseOp.name, elseOp.args with
          | q`Laurel.elseBranch, #[elseArg0] => translateStmtExpr elseArg0 >>= (pure ∘ some)
          | _, _ => pure none
        | _ => pure none
      return mkStmtExprMd (.IfThenElse cond thenBranch elseBranch) src
    | q`Laurel.fieldAccess, #[objArg, fieldArg] =>
      let obj ← translateStmtExpr objArg
      let field ← translateIdent fieldArg
      let fieldSrc ← getArgFileRange fieldArg
      return mkStmtExprMd (.Var (.Field obj field)) fieldSrc
    | q`Laurel.while, #[condArg, invSeqArg, bodyArg] =>
      let cond ← translateStmtExpr condArg
      let invariants ← translateInvariantClauses translateStmtExpr invSeqArg
      let body ← translateStmtExpr bodyArg
      return mkStmtExprMd (.While cond invariants none body false) src
    | q`Laurel.forLoop, #[initArg, condArg, stepArg, invSeqArg, bodyArg] =>
      let init ← translateStmtExpr initArg
      let cond ← translateStmtExpr condArg
      let step ← translateStmtExpr stepArg
      let invariants ← translateInvariantClauses translateStmtExpr invSeqArg
      let body ← translateStmtExpr bodyArg
      let whileBody := mkStmtExprMd (.Block [body, step] none [] none) src
      let whileStmt := mkStmtExprMd (.While cond invariants none whileBody false) src
      return mkStmtExprMd (.Block [init, whileStmt] none [] none) src
    | q`Laurel.doWhile, #[bodyArg, condArg, invSeqArg] =>
      -- A `do … while` is a post-test `While`. The `EliminateDoWhile` pass
      -- lowers `postTest := true` to the pre-test form later.
      let body ← translateStmtExpr bodyArg
      let cond ← translateStmtExpr condArg
      let invariants ← translateInvariantClauses translateStmtExpr invSeqArg
      return mkStmtExprMd (.While cond invariants none body (postTest := true)) src
    | q`Laurel.old, #[arg0] =>
      let inner ← translateStmtExpr arg0
      return mkStmtExprMd (.Old inner) src
    | q`Laurel.oldGuarantee, #[arg0] =>
      let inner ← translateStmtExpr arg0
      return mkStmtExprMd (.OldGuarantee inner) src
    | q`Laurel.oldRelies, #[arg0] =>
      let inner ← translateStmtExpr arg0
      return mkStmtExprMd (.OldRelies inner) src
    | q`Laurel.forallExpr, #[nameArg, tyArg, triggerArg, bodyArg] =>
      let name ← translateIdent nameArg
      let ty ← translateHighType tyArg
      let trigger ← match triggerArg with
        | .option _ (some (.op triggerOp)) => match triggerOp.name, triggerOp.args with
          | q`Laurel.trigger, #[triggerExprArg] =>
            translateStmtExpr triggerExprArg >>= (pure ∘ some)
          | _, _ => pure none
        | _ => pure none
      let body ← translateStmtExpr bodyArg
      return mkStmtExprMd (.Quantifier .Forall { name := name, type := ty } trigger body) src
    | q`Laurel.existsExpr, #[nameArg, tyArg, triggerArg, bodyArg] =>
      let name ← translateIdent nameArg
      let ty ← translateHighType tyArg
      let trigger ← match triggerArg with
        | .option _ (some (.op triggerOp)) => match triggerOp.name, triggerOp.args with
          | q`Laurel.trigger, #[triggerExprArg] =>
            translateStmtExpr triggerExprArg >>= (pure ∘ some)
          | _, _ => pure none
        | _ => pure none
      let body ← translateStmtExpr bodyArg
      return mkStmtExprMd (.Quantifier .Exists { name := name, type := ty } trigger body) src
    -- Operators are calls to the built-in `$`-prefixed wrapper procedures
    -- (see `Operation.procName`), so there is no dedicated operator node.
    | _, #[arg0] => match getUnaryOp? op.name with
      | some primOp =>
        let inner ← translateStmtExpr arg0
        return mkStmtExprMd (.Call none (mkId primOp.procName) [inner] []) src
      | none => TransM.error s!"Unknown unary operation: {op.name}"
    | _, #[arg0, arg1] => match getBinaryOp? op.name with
      | some primOp =>
        let lhs ← translateStmtExpr arg0
        let rhs ← translateStmtExpr arg1
        return mkStmtExprMd (.Call none (mkId primOp.procName) [lhs, rhs] []) src
      | none => TransM.error s!"Unknown operation: {op.name}"
    | _, _ => TransM.error s!"Unknown operation: {op.name}"
  | _ => TransM.error s!"translateStmtExpr expects operation"

partial def translateSeqCommand (arg : Arg) : TransM (List StmtExprMd) := do
  let .seq _ _ args := arg
    | TransM.error s!"translateSeqCommand expects seq"
  let mut stmts : List StmtExprMd := []
  for arg in args do
    let stmt ← translateStmtExpr arg
    stmts := stmts ++ [stmt]
  return stmts

partial def translateCommand (arg : Arg) : TransM StmtExprMd := do
  translateStmtExpr arg

/--
Translate the target of an increment/decrement operator. The target must be an
lvalue: a local variable reference (`Var (.Local _)`), a field access
(`Var (.Field _ _)`) or an array element (`Var (.ArrayElement _ _)`). Anything else is
reported as a translation error.
-/
partial def translateIncrDecrTarget (arg : Arg) (opName : String) : TransM VariableMd := do
  let inner ← translateStmtExpr arg
  match inner.val with
  | .Var v@(.Local _) => pure ⟨v, inner.source⟩
  | .Var v@(.Field _ _) => pure ⟨v, inner.source⟩
  | .Var v@(.ArrayElement _ _) => pure ⟨v, inner.source⟩
  | _ =>
    TransM.error s!"{opName} target must be a local variable, field access or array element"

/-- Translate a `FieldPath` (the object of a field-write target, or the array of an
    element-write target) into a `StmtExprMd`: `fieldPathRoot name` → `.Var (.Local name)`;
    `fieldPathStep obj field` → `.Var (.Field <obj> field)`; `fieldPathElement obj index` →
    `.Var (.ArrayElement <obj> <index>)`; `fieldPathParen e` → `e`. This builds the same
    chain a read produces, so downstream lowering is uniform. (`FieldPath` is a dedicated
    grammar category rather than `StmtExpr` — see `LaurelGrammar.st` for why.) -/
partial def translateFieldPath (arg : Arg) : TransM StmtExprMd := do
  let src ← getArgFileRange arg
  let .op op := arg
    | TransM.error s!"translateFieldPath expects operation, got {repr arg}"
  match op.name, op.args with
  | q`Laurel.fieldPathRoot, #[nameArg] =>
    let name ← translateIdent nameArg
    return mkStmtExprMd (.Var (.Local name)) src
  | q`Laurel.fieldPathStep, #[objArg, fieldArg] =>
    let obj ← translateFieldPath objArg
    let field ← translateIdent fieldArg
    return mkStmtExprMd (.Var (.Field obj field)) src
  | q`Laurel.fieldPathElement, #[arrayArg, indexArg] =>
    let array ← translateFieldPath arrayArg
    return mkStmtExprMd (.Var (.ArrayElement array (← translateStmtExpr indexArg))) src
  | q`Laurel.fieldPathParen, #[innerArg] => translateStmtExpr innerArg
  | _, _ => TransM.error s!"translateFieldPath: unexpected {repr op.name}"

end

def translateModifiesExprs (arg : Arg) : TransM (List StmtExprMd) := do
  match arg with
  | .seq _ .comma args =>
    args.toList.mapM translateStmtExpr
  | _ => pure []

/-- User `modifies` clauses fold into a single unguarded `ModifiesGroup` — one
    frame, exactly the pre-guard semantics. A `modifiesWhenClause` (pass-generated,
    but parsed here so printed output round-trips) contributes its own guarded
    group. -/
def translateModifiesClauses (arg : Arg) : TransM (List ModifiesGroup) := do
  match arg with
  | .seq _ _ args => do
    let mut plainTargets : List StmtExprMd := []
    let mut guardedGroups : List ModifiesGroup := []
    for clauseArg in args do
      match clauseArg with
      | .op clauseOp => match clauseOp.name, clauseOp.args with
        | q`Laurel.modifiesClause, #[refsArg] =>
          let refs ← translateModifiesExprs refsArg
          plainTargets := plainTargets ++ refs
        | q`Laurel.modifiesWildcard, #[] =>
          let src := SourceRange.toFileRange (← get).uri clauseOp.ann
          plainTargets := plainTargets ++ [mkStmtExprMd .All src]
        | q`Laurel.modifiesWhenClause, #[refsArg, guardArg] =>
          let refs ← translateModifiesExprs refsArg
          let guard ← translateStmtExpr guardArg
          guardedGroups := guardedGroups ++ [{ targets := refs, guard := some guard }]
        | _, _ => TransM.error s!"Expected modifiesClause operation, got {repr clauseOp.name}"
      | _ => TransM.error s!"Expected modifiesClause operation in modifies sequence"
    -- The plain group exists even with no clauses: for an opaque procedure, an
    -- absent `modifies` means "nothing may change", which is the empty frame —
    -- not the absence of one. (This function is only reached from an
    -- `opaqueSpec`, so the group never lands on a transparent body.)
    pure ({ targets := plainTargets : ModifiesGroup } :: guardedGroups)
  | _ => pure ModifiesGroup.nothingChanges

/-- Translate the optional `summary "..."` argument of a clause. -/
private def translateErrorSummary (errMsgArg : Arg) : TransM (Option String) := do
  match errMsgArg with
  | .option _ (some (.op errOp)) => match errOp.name, errOp.args with
    | q`Laurel.errorSummary, #[strArg] => do
      let msg ← translateString strArg
      pure (some msg)
    | _, _ => pure none
  | _ => pure none

def translateRequiresClauses (arg : Arg) : TransM (List Condition) := do
  match arg with
  | .seq _ _ args => do
    let mut allRequires : List Condition := []
    for clauseArg in args do
      match clauseArg with
      | .op clauseOp =>
        -- All three variants share the `(cond, errorMessage)` shape; only the
        -- mode differs. `free` keeps the assumption, `checked` keeps the
        -- assertion, and the plain form keeps both.
        let mode ← match clauseOp.name with
          | q`Laurel.requiresClause => pure ConditionMode.Both
          | q`Laurel.freeRequiresClause => pure ConditionMode.Assume
          | q`Laurel.checkedRequiresClause => pure ConditionMode.Assert
          | _ => TransM.error s!"Expected requiresClause operation, got {repr clauseOp.name}"
        match clauseOp.args with
        | #[exprArg, errMsgArg] =>
          let expr ← translateStmtExpr exprArg
          let summary ← translateErrorSummary errMsgArg
          allRequires := allRequires ++ [{ condition := expr, summary, mode }]
        | _ => TransM.error s!"Expected requiresClause operation with 2 arguments, got {repr clauseOp.name}"
      | _ => TransM.error s!"Expected requiresClause operation in requires sequence"
    pure allRequires
  | _ => pure []

def translateEnsuresClauses (arg : Arg) : TransM (List Condition) := do
  match arg with
  | .seq _ _ args => do
    let mut allEnsures : List Condition := []
    for clauseArg in args do
      match clauseArg with
      | .op clauseOp =>
        let mode ← match clauseOp.name with
          | q`Laurel.ensuresClause => pure ConditionMode.Both
          | q`Laurel.freeEnsuresClause => pure ConditionMode.Assume
          | q`Laurel.checkedEnsuresClause => pure ConditionMode.Assert
          | _ => TransM.error s!"Expected ensuresClause operation, got {repr clauseOp.name}"
        match clauseOp.args with
        | #[exprArg, errMsgArg] =>
          let expr ← translateStmtExpr exprArg
          let summary ← translateErrorSummary errMsgArg
          allEnsures := allEnsures ++ [{ condition := expr, summary, mode }]
        | _ => TransM.error s!"Expected ensuresClause operation with 2 arguments, got {repr clauseOp.name}"
      | _ => TransM.error s!"Expected ensuresClause operation in ensures sequence"
    pure allEnsures
  | _ => pure []

/-- Translate the single-output `Laurel.returnType` op into the implicit
    `$result` output parameter.

    A producer may attach a source range only to the outer `returnType` op:
    the Java front-end builds the inner type op from a javac `Type`, which
    carries no tree position, so the inner op's range is the `SourceRange.none`
    sentinel. Fall back to the outer op's range in that case, so the `ensures`
    that `ConstrainedTypeElim` synthesizes for a constrained output type (e.g.
    `int32` for a Java `int`) inherits a real location — otherwise an implicit
    no-overflow failure is reported at the whole-file fallback position instead
    of at the return type.

    The jverify producer now stamps the declared type tree's range on the inner
    op itself (this CR's StrataJavaFrontEnd commit), so for current jverify the
    inner range wins and this fallback is a safety net — it remains load-bearing
    for other producers and previously-emitted Ion. -/
def translateSingleReturnType (returnTypeOp : StrataDDM.Operation) :
    TransM (List Parameter) := do
  match returnTypeOp.name, returnTypeOp.args with
  | q`Laurel.returnType, #[typeArg] =>
    let retType ← translateHighType typeArg
    let retType ← if retType.source.range.isNone then
        do pure { retType with source := ← getArgFileRange (.op returnTypeOp) }
      else pure retType
    pure [{ name := resultOutputName, type := retType : Parameter }]
  | _, _ => TransM.error s!"Expected optionalReturnType operation, got {repr returnTypeOp.name}"

def parseProcedure (arg : Arg) : TransM Procedure := do
  let .op op := arg
    | TransM.error s!"parseProcedure expects operation"

  -- Transitional shim: normalize legacy `procedure` shapes to the current
  -- 14-argument form (`name typeParams parameters returnType returnParameters
  -- throws requires invokeOn entry implicit frame unverified opaqueSpec body`). Older producers
  -- emitted a shape lacking the newer args — `typeParams` (polymorphism), `throws`
  -- (exceptions), and `entry` — in various combinations: an absent slot is
  -- spliced for each missing arg so a post-CR binary can still consume Ion
  -- artifacts produced against a previous grammar. (The exceptional
  -- postcondition/frame clauses now live inside `opaqueSpec`, whose own legacy
  -- 2-argument shape is normalized where it is parsed below.)
  let absentOpt : Arg := .option SourceRange.none none
  let args : Array Arg ← match op.name, op.args with
    -- 8-arg: pre-typeParams, pre-throws, pre-entry.
    | q`Laurel.procedure, #[nameArg, paramArg, returnTypeArg, returnParamsArg,
        requiresArg, invokeOnArg, opaqueSpecArg, bodyArg] =>
      pure #[nameArg, absentOpt, paramArg, returnTypeArg, returnParamsArg,
             absentOpt, requiresArg, invokeOnArg, absentOpt, absentOpt,
             opaqueSpecArg, bodyArg]
    -- 9-arg: pre-typeParams, pre-throws, has entry.
    | q`Laurel.procedure, #[nameArg, paramArg, returnTypeArg, returnParamsArg,
        requiresArg, invokeOnArg, entryArg, opaqueSpecArg, bodyArg] =>
      pure #[nameArg, absentOpt, paramArg, returnTypeArg, returnParamsArg,
             absentOpt, requiresArg, invokeOnArg, entryArg, absentOpt,
             opaqueSpecArg, bodyArg]
    -- 10-arg: pre-typeParams, has throws + entry (the pre-polymorphism shape).
    | q`Laurel.procedure, #[nameArg, paramArg, returnTypeArg, returnParamsArg,
        throwsArg, requiresArg, invokeOnArg, entryArg, opaqueSpecArg, bodyArg] =>
      pure #[nameArg, absentOpt, paramArg, returnTypeArg, returnParamsArg,
             throwsArg, requiresArg, invokeOnArg, entryArg, absentOpt,
             opaqueSpecArg, bodyArg]
    | q`Laurel.procedure, #[nameArg, typeParamsArg, paramArg, returnTypeArg, returnParamsArg,
        throwsArg, requiresArg, invokeOnArg, entryArg, opaqueSpecArg, bodyArg] =>
      pure #[nameArg, typeParamsArg, paramArg, returnTypeArg, returnParamsArg,
             throwsArg, requiresArg, invokeOnArg, entryArg, absentOpt,
             opaqueSpecArg, bodyArg]
    | _, other => pure other
  let args : Array Arg :=
    if op.name == q`Laurel.procedure && args.size == 12 then
      (args.extract 0 10).push absentOpt ++ args.extract 10 12
    else args
  let args : Array Arg :=
    if op.name == q`Laurel.procedure && args.size == 13 then
      (args.extract 0 11).push absentOpt ++ args.extract 11 13
    else args

  match op.name, args with
  | q`Laurel.procedure, #[nameArg, typeParamsArg, paramArg, returnTypeArg, returnParamsArg,
      throwsArg, requiresArg, invokeOnArg, entryArg, implicitArg, frameArg, unverifiedArg,
      opaqueSpecArg, bodyArg] =>

    let name ← translateIdent nameArg
    let typeArgs ← translateTypeParams typeParamsArg
    let parameters ← translateParameters paramArg
    -- Either returnTypeArg or returnParamsArg may have a value, not both
    -- If returnTypeArg is set, create a single "result" parameter
    let returnParameters ← match returnTypeArg with
      | .option _ (some (.op returnTypeOp)) => translateSingleReturnType returnTypeOp
      | .option _ none =>
        -- No return type, check returnParamsArg instead
        match returnParamsArg with
        | .option _ (some (.op returnOp)) => match returnOp.name, returnOp.args with
          | q`Laurel.returnParameters, #[returnArg0] => translateParameters returnArg0
          | _, _ => TransM.error s!"Expected returnParameters operation, got {repr returnOp.name}"
        | .option _ none => pure []
        | _ => TransM.error s!"Expected returnParameters operation, got {repr returnParamsArg}"
      | _ => TransM.error s!"Expected optionalReturnType operation, got {repr returnTypeArg}"
    -- Parse preconditions (requires clauses - zero or more)
    let preconditions ← translateRequiresClauses requiresArg
    -- Parse the optional `throws (e: T)` clause, which names the thrown value as
    -- well as its type, scoping the name over the `throwsOn` blocks below. The two
    -- come from one op, so they are set or unset together.
    let (throwsType, throwsBinding, throwsInferred) ← match throwsArg with
      | .option _ (some (.op throwsOp)) => match throwsOp.name, throwsOp.args with
        | q`Laurel.throwsClause, #[bindingArg, tyArg] => do
          let binding ← translateIdent bindingArg
          let ty ← translateHighType tyArg
          pure (some ty, some binding, false)
        | q`Laurel.throwsInferredClause, #[bindingArg] => do
          let binding ← translateIdent bindingArg
          pure (none, some binding, true)
        | q`Laurel.throwsDeclaredInferredClause, #[bindingArg, tyArg] => do
          let binding ← translateIdent bindingArg
          let ty ← translateHighType tyArg
          pure (some ty, some binding, true)
        | _, _ => TransM.error s!"Expected throwsClause, got {repr throwsOp.name}"
      | _ => pure (none, none, false)
    -- Parse optional invokeOn clause
    let invokeOn ← match invokeOnArg with
      | .option _ (some (.op invokeOnOp)) => match invokeOnOp.name, invokeOnOp.args with
        | q`Laurel.invokeOnClause, #[triggerExprArg] =>
          translateStmtExpr triggerExprArg >>= (pure ∘ some)
        | _, _ => TransM.error s!"Expected invokeOnClause operation, got {repr invokeOnOp.name}"
      | .option _ none => pure none
      | _ => pure none
    -- Parse optional entry marker (producer-set entry point for interpretation)
    let isInterpretEntry ← match entryArg with
      | .option _ (some (.op entryOp)) => match entryOp.name, entryOp.args with
        | q`Laurel.entryClause, #[] => pure true
        | _, _ => TransM.error s!"Expected entryClause operation, got {repr entryOp.name}"
      | .option _ none => pure false
      | _ => pure false
    -- An `entry`-marked procedure is invoked with no arguments by `runEntry`,
    -- so it cannot take inputs. Reject the combination here rather than
    -- silently running with unbound inputs at interpretation time.
    let isImplicit ← match implicitArg with
      | .option _ (some (.op implicitOp)) => match implicitOp.name, implicitOp.args with
        | q`Laurel.implicitClause, #[] => pure true
        | _, _ => TransM.error s!"Expected implicitClause operation, got {repr implicitOp.name}"
      | _ => pure false
    let isFrame ← match frameArg with
      | .option _ (some (.op frameOp)) => match frameOp.name, frameOp.args with
        | q`Laurel.frameClause, #[] => pure true
        | _, _ => TransM.error s!"Expected frameClause operation, got {repr frameOp.name}"
      | _ => pure false
    let isUnverified ← match unverifiedArg with
      | .option _ (some (.op unverifiedOp)) => match unverifiedOp.name, unverifiedOp.args with
        | q`Laurel.unverifiedClause, #[] => pure true
        | _, _ => TransM.error s!"Expected unverifiedClause operation, got {repr unverifiedOp.name}"
      | _ => pure false
    if isInterpretEntry && !parameters.isEmpty then
      TransM.error s!"entry procedure '{name.text}' cannot take inputs: \
                      an entry point is invoked with no arguments"
    -- Parse optional opaqueSpec: the caller-visible contract, holding the
    -- normal-path clauses (`ensures`, `modifies`) and the exceptional behavior
    -- cases (`throwsOn <guard> { ensures … modifies … }`).
    -- Transitional shim: a 2-argument `opaqueSpec` carries no exceptional cases
    -- and is read as having none.
    --
    -- One `throwsOn` block becomes one `ThrowsOnBlock`. Within a block the
    -- `ensures` clauses accumulate as postconditions and the `modifies` clauses
    -- union their refs, exactly as the normal-path clauses do at the top level.
    let parseThrowsOnClauses (a : Arg) : TransM (List Condition × List StmtExprMd) :=
      match a with
      | .seq _ _ clauses => do
        let mut posts : List Condition := []
        let mut mods : List StmtExprMd := []
        for arg in clauses do
          match arg with
          | .op cOp => match cOp.name, cOp.args with
            | q`Laurel.throwsOnEnsures, #[condArg, summaryArg] =>
              let condition ← translateStmtExpr condArg
              let summary ← translateErrorSummary summaryArg
              posts := posts ++ [({ condition := condition, summary := summary } : Condition)]
            | q`Laurel.throwsOnModifies, #[refsArg] =>
              let refs ← translateModifiesExprs refsArg
              mods := mods ++ refs
            | _, _ => TransM.error s!"Expected throwsOn ensures/modifies, got {repr cOp.name}"
          | _ => TransM.error "Expected operation in throwsOn clause sequence"
        pure (posts, mods)
      | _ => pure ([], [])
    let parseThrowsOn (a : Arg) : TransM (List ThrowsOnBlock) :=
      match a with
      | .seq _ _ blocks => blocks.toList.mapM fun arg => match arg with
          | .op bOp => match bOp.name, bOp.args with
            | q`Laurel.throwsOnClause, #[guardArg, clausesArg] => do
              let guard ← translateStmtExpr guardArg
              let (posts, mods) ← parseThrowsOnClauses clausesArg
              pure ({ guard := guard, postconditions := posts,
                      modifies := mods } : ThrowsOnBlock)
            | _, _ => TransM.error s!"Expected throwsOnClause, got {repr bOp.name}"
          | _ => TransM.error "Expected operation in throwsOn sequence"
      | _ => pure []
    -- Each `reads`/`writes` clause names one or more globals; repeated clauses
    -- union their names, as the `modifies` clauses do.
    let parseGlobalsClauses (opName : QualifiedIdent) (a : Arg) : TransM (List Identifier) :=
      match a with
      | .seq _ _ clauses => do
        let mut names : List Identifier := []
        for arg in clauses do
          match arg with
          | .op cOp =>
            if cOp.name == opName then
              match cOp.args with
              | #[globalsArg] =>
                -- A one-element `CommaSepBy` arrives as the bare element, not a
                -- `.seq` (the shape `extends` handles for its parent list).
                let clauseNames ← match globalsArg with
                  | .seq _ .comma args => args.toList.mapM translateIdent
                  | singleArg => do let n ← translateIdent singleArg; pure [n]
                names := names ++ clauseNames
              | _ => TransM.error s!"Expected one argument for {opName}, got {repr cOp.args}"
            else TransM.error s!"Expected {opName}, got {repr cOp.name}"
          | _ => TransM.error "Expected operation in globals clause sequence"
        pure names
      | _ => pure []
    let (isOpaque, postconditions, modifies, throwsOn, readsGlobals, writesGlobals) ←
      match opaqueSpecArg with
      | .option _ (some (.op opaqueSpecOp)) => match opaqueSpecOp.name, opaqueSpecOp.args with
        | q`Laurel.opaqueSpec, #[ensuresArg, modifiesArg, throwsOnArg, readsArg, writesArg] =>
          let postconditions ← translateEnsuresClauses ensuresArg
          let modifies ← translateModifiesClauses modifiesArg
          let throwsOn ← parseThrowsOn throwsOnArg
          let reads ← parseGlobalsClauses q`Laurel.readsGlobalsClause readsArg
          let writes ← parseGlobalsClauses q`Laurel.writesGlobalsClause writesArg
          pure (true, postconditions, modifies, throwsOn, reads, writes)
        | q`Laurel.opaqueSpec, #[ensuresArg, modifiesArg, throwsOnArg] =>
          -- Legacy (pre-declared-global-effects) shape.
          let postconditions ← translateEnsuresClauses ensuresArg
          let modifies ← translateModifiesClauses modifiesArg
          let throwsOn ← parseThrowsOn throwsOnArg
          pure (true, postconditions, modifies, throwsOn, [], [])
        | q`Laurel.opaqueSpec, #[ensuresArg, modifiesArg] =>
          -- Legacy (pre-exceptional-case) shape.
          let postconditions ← translateEnsuresClauses ensuresArg
          let modifies ← translateModifiesClauses modifiesArg
          pure (true, postconditions, modifies, [], [], [])
        | _, _ => TransM.error s!"Expected opaqueSpec operation, got {repr opaqueSpecOp.name}"
      | .option _ none => pure (false, [], [], [], [], [])
      | _ => pure (false, [], [], [], [], [])
    -- Parse optional body
    let isExternal ← match bodyArg with
      | .option _ (some (.op bodyOp)) => match bodyOp.name, bodyOp.args with
        | q`Laurel.externalBody, #[] => pure true
        | _, _ => pure false
      | _ => pure false
    let body ← match bodyArg with
      | .option _ (some (.op bodyOp)) => match bodyOp.name, bodyOp.args with
        | q`Laurel.body, #[exprArg] => translateCommand exprArg >>= (pure ∘ some)
        | q`Laurel.externalBody, #[] => pure none
        | _, _ => TransM.error s!"Expected body or externalBody operation, got {repr bodyOp.name}"
      | .option _ none => pure none
      | _ => TransM.error s!"Expected body, got {repr bodyArg}"
    -- Determine procedure body kind
    let procBody :=
      if isExternal then Body.External
      else if isOpaque then Body.Opaque postconditions body modifies
      else match body with
      | some b => Body.Transparent b
      | none => Body.Opaque [] none modifies
    return {
      name := name
      typeArgs := typeArgs
      inputs := parameters
      outputs := returnParameters
      preconditions := preconditions
      decreases := none
      invokeOn := invokeOn
      isInterpretEntry := isInterpretEntry
      isImplicit := isImplicit
      isFrame := isFrame
      isUnverified := isUnverified
      throwsType := throwsType
      throwsBinding := throwsBinding
      throwsInferred := throwsInferred
      throwsOn := throwsOn
      readsGlobals := readsGlobals
      writesGlobals := writesGlobals
      body := procBody
    }
  | q`Laurel.procedure, args =>
    TransM.error s!"parseProcedure expects 14 arguments (or a legacy 8/9/10/11/12/13-arg shape the \
      shim upgrades), got {args.size} (stale-arity op — regenerate the producer's Laurel \
      bindings, e.g. `strata javaGen Laurel`)"
  | _, _ =>
    TransM.error s!"parseProcedure expects procedure, got {repr op.name}"

/-- Translate a sequence of `reliesClause`/`guaranteesClause` ops. The two
    share their grammar shape with `requiresClause`/`ensuresClause` (a
    condition plus an optional error summary); only the wrapping op name
    differs. -/
def translateRelyGuaranteeClauses (arg : Arg)
    (opName : QualifiedIdent) : TransM (List Condition) := do
  match arg with
  | .seq _ _ args => do
    let mut allClauses : List Condition := []
    for clauseArg in args do
      match clauseArg with
      | .op clauseOp =>
        if clauseOp.name == opName then
          match clauseOp.args with
          | #[exprArg, errMsgArg] =>
            let expr ← translateStmtExpr exprArg
            let summary ← match errMsgArg with
              | .option _ (some (.op errOp)) => match errOp.name, errOp.args with
                | q`Laurel.errorSummary, #[strArg] => do
                  let msg ← translateString strArg
                  pure (some msg)
                | _, _ => pure none
              | _ => pure none
            allClauses := allClauses ++ [{ condition := expr, summary }]
          | _ => TransM.error s!"Expected {repr opName} with 2 args"
        else
          TransM.error s!"Expected {repr opName}, got {repr clauseOp.name}"
      | _ => TransM.error s!"Expected {repr opName} in clause sequence"
    pure allClauses
  | _ => pure []

/-- Parse a `coroutineSpec` op into its five sub-sequences:
    `(requires, ensures, relies, guarantees, modifies)`. -/
def translateCoroutineSpec (arg : Arg)
    : TransM (List Condition × List Condition × List Condition × List Condition × List ModifiesGroup) := do
  match arg with
  | .op op => match op.name, op.args with
    | q`Laurel.coroutineSpec, #[reqArg, ensArg, relArg, guaArg, modArg] =>
      let r ← translateRequiresClauses reqArg
      let e ← translateEnsuresClauses ensArg
      let rl ← translateRelyGuaranteeClauses relArg q`Laurel.reliesClause
      let g ← translateRelyGuaranteeClauses guaArg q`Laurel.guaranteesClause
      let m ← translateModifiesClauses modArg
      pure (r, e, rl, g, m)
    | _, _ => pure ([], [], [], [], [])
  | _ => pure ([], [], [], [], [])

/-- Parse an optional `yieldsClause` or `resumesClause`. Both share the
    `(parameters: CommaSepBy Parameter)` grammar shape with `returns (...)`.
    Empty parens are rejected — omit the clause when there is no value. -/
def parseChannelClause (arg : Arg) (opName : QualifiedIdent)
    : TransM (List Parameter) := do
  match arg with
  | .option _ (some (.op clauseOp)) => match clauseOp.name, clauseOp.args with
    | name, #[paramsArg] =>
      if name == opName then
        let params ← translateParameters paramsArg
        if params.isEmpty then
          TransM.error
            s!"{repr opName} requires at least one parameter; \
               omit the clause if there is no value"
        else
          pure params
      else
        TransM.error s!"Expected {repr opName}, got {repr name}"
    | _, _ => TransM.error s!"Expected {repr opName}, got malformed op"
  | .option _ none => pure []
  | _ => pure []

def parseCoroutine (arg : Arg) : TransM Procedure := do
  let .op op := arg
    | TransM.error s!"parseCoroutine expects operation"
  match op.name, op.args with
  | q`Laurel.coroutine, #[nameArg, paramArg, yieldsArg, resumesArg, specArg, bodyArg] =>
    let name ← translateIdent nameArg
    let parameters ← translateParameters paramArg
    let yields ← parseChannelClause yieldsArg q`Laurel.yieldsClause
    let resumes ← parseChannelClause resumesArg q`Laurel.resumesClause
    -- Construction `requires`, halt `ensures`, per-yield rely/guarantee, modifies.
    let (preconditions, postconditions, relies, guarantees, modifies) ← match specArg with
      | .option _ (some specOp) => translateCoroutineSpec specOp
      | _ => pure ([], [], [], [], [])
    let isExternal ← match bodyArg with
      | .option _ (some (.op bodyOp)) => match bodyOp.name, bodyOp.args with
        | q`Laurel.externalBody, #[] => pure true
        | _, _ => pure false
      | _ => pure false
    let bodyExpr ← match bodyArg with
      | .option _ (some (.op bodyOp)) => match bodyOp.name, bodyOp.args with
        | q`Laurel.body, #[exprArg] => translateCommand exprArg >>= (pure ∘ some)
        | q`Laurel.externalBody, #[] => pure none
        | _, _ => TransM.error s!"Expected body or externalBody operation, got {repr bodyOp.name}"
      | .option _ none => pure none
      | _ => TransM.error s!"Expected body, got {repr bodyArg}"
    -- A coroutine's body is always Opaque: callers reason via the
    -- per-yield postconditions and per-resume preconditions.
    let procBody : Body :=
      if isExternal then Body.External
      else Body.Opaque postconditions bodyExpr modifies
    return {
      name := name
      inputs := parameters
      outputs := []   -- coroutines flow values via `yields`, not `outputs`
      preconditions := preconditions
      contracts := .Coroutine relies guarantees yields resumes
      decreases := none
      invokeOn := none
      body := procBody
    }
  | q`Laurel.coroutine, args =>
    TransM.error s!"parseCoroutine expects 6 arguments, got {args.size}"
  | _, _ =>
    TransM.error s!"parseCoroutine expects coroutine, got {repr op.name}"

def parseField (arg : Arg) : TransM Field := do
  let .op op := arg
    | TransM.error s!"parseField expects operation"
  match op.name, op.args with
  | q`Laurel.mutableField, #[nameArg, typeArg] =>
    let name ← translateIdent nameArg
    let fieldType ← translateHighType typeArg
    return { name := name, isMutable := true, type := fieldType }
  | q`Laurel.immutableField, #[nameArg, typeArg] =>
    let name ← translateIdent nameArg
    let fieldType ← translateHighType typeArg
    return { name := name, isMutable := false, type := fieldType }
  | _, _ =>
    TransM.error s!"parseField expects mutableField or immutableField, got {repr op.name}"

def parseComposite (arg : Arg) : TransM TypeDefinition := do
  let .op op := arg
    | TransM.error s!"parseComposite expects operation"
  match op.name, op.args with
  | q`Laurel.composite, #[nameArg, typeParamsArg, extendsArg, fieldsArg, procsArg] =>
    let name ← translateIdent nameArg
    let typeArgs ← translateTypeParams typeParamsArg
    let extending ← match extendsArg with
      | .option _ (some (.op extendsOp)) => match extendsOp.name, extendsOp.args with
        | q`Laurel.extends, #[parentsArg] =>
          -- Parents are a `CommaSepBy LaurelType`: each is a full type
          -- (`Base` or generic `Base<T>`), translated via `translateHighType` — the same
          -- path `appliedType` args already use.
          match parentsArg with
          | .seq _ .comma args => args.toList.mapM translateHighType
          | singleArg => do let parent ← translateHighType singleArg; pure [parent]
        | _, _ => TransM.error s!"Expected optionalExtends operation, got {repr extendsOp.name}"
      | .option _ none => pure []
      | _ => TransM.error s!"Expected optionalExtends, got {repr extendsArg}"
    let fields ← match fieldsArg with
      | .seq _ _ args => args.toList.mapM parseField
      | _ => pure []
    let instanceProcedures ← match procsArg with
      | .seq _ _ args => args.toList.mapM parseProcedure
      | _ => pure []
    return .Composite { name := name, typeArgs := typeArgs, extending := extending, fields := fields, instanceProcedures := instanceProcedures }
  | _, _ =>
    TransM.error s!"parseComposite expects composite, got {repr op.name}"

def parseDatatypeConstructorArg (arg : Arg) : TransM Parameter := do
  let .op op := arg
    | TransM.error s!"parseDatatypeConstructorArg expects operation"
  match op.name, op.args with
  | q`Laurel.datatypeConstructorArg, #[nameArg, typeArg] =>
    let name ← translateIdent nameArg
    let argType ← translateHighType typeArg
    return { name := name, type := argType }
  | _, _ =>
    TransM.error s!"parseDatatypeConstructorArg expects datatypeConstructorArg, got {repr op.name}"

def parseDatatypeConstructor (arg : Arg) : TransM DatatypeConstructor := do
  let .op op := arg
    | TransM.error s!"parseDatatypeConstructor expects operation"
  match op.name, op.args with
  | q`Laurel.datatypeConstructor, #[nameArg, argsSeq] =>
    let name ← translateIdent nameArg
    let args ← match argsSeq with
      | .seq _ .comma args => args.toList.mapM parseDatatypeConstructorArg
      | _ => pure []
    return { name := name, args := args }
  | q`Laurel.datatypeConstructorNoArgs, #[nameArg] =>
    let name ← translateIdent nameArg
    return { name := name, args := [] }
  | _, _ =>
    TransM.error s!"parseDatatypeConstructor expects datatypeConstructor, got {repr op.name}"

def parseDatatype (arg : Arg) : TransM TypeDefinition := do
  let .op op := arg
    | TransM.error s!"parseDatatype expects operation"
  -- Transitional shim: normalize the legacy pre-`typeParams` 2-argument datatype
  -- shape (`name, constructors`) to the current 3-argument form by splicing in an
  -- absent `typeParams` option. Mirrors `parseProcedure`'s cross-version shims so
  -- a post-CR binary can still consume Ion artifacts produced against the
  -- pre-generics grammar.
  let args : Array Arg ← match op.name, op.args with
    | q`Laurel.datatype, #[nameArg, constructorsArg] =>
      pure #[nameArg, .option SourceRange.none none, constructorsArg]
    | _, other => pure other
  match op.name, args with
  | q`Laurel.datatype, #[nameArg, typeParamsArg, constructorsArg] =>
    let name ← translateIdent nameArg
    let typeArgs ← match typeParamsArg with
      | .option _ (some (.op tpOp)) => match tpOp.name, tpOp.args with
        | q`Laurel.typeParams, #[paramsArg] =>
          match paramsArg with
          | .seq _ .comma args => args.toList.mapM translateIdent
          | singleArg => do let p ← translateIdent singleArg; pure [p]
        | _, _ => TransM.error s!"Expected typeParams, got {repr tpOp.name}"
      -- Only a genuinely-absent option means "no type parameters"; a present but
      -- malformed slot is a corrupt/unexpected artifact and must be rejected
      -- rather than silently coerced to zero type parameters.
      | .option _ none => pure []
      | other => TransM.error s!"parseDatatype: expected Option TypeParams, got {repr other}"
    let constructors ← match constructorsArg with
      | .op listOp => match listOp.name, listOp.args with
        | q`Laurel.datatypeConstructorList, #[csArg] =>
          match csArg with
          | .seq _ .comma args => args.toList.mapM parseDatatypeConstructor
          | singleArg => do let c ← parseDatatypeConstructor singleArg; pure [c]
        | _, _ => TransM.error s!"Expected datatypeConstructorList, got {repr listOp.name}"
      | _ => TransM.error s!"Expected datatypeConstructorList operation"
    return .Datatype { name := name, typeArgs := typeArgs, constructors := constructors }
  | _, _ =>
    TransM.error s!"parseDatatype expects datatype, got {repr op.name}"

def parseConstrainedType (arg : Arg) : TransM ConstrainedType := do
  let .op op := arg
    | TransM.error s!"parseConstrainedType expects operation"
  match op.name, op.args with
  | q`Laurel.constrainedType, #[nameArg, valueNameArg, baseArg, constraintArg, witnessArg] =>
    let name ← translateIdent nameArg
    let valueName ← translateIdent valueNameArg
    let base ← translateHighType baseArg
    let constraint ← translateStmtExpr constraintArg
    let witness ← translateStmtExpr witnessArg
    return { name, base, valueName, constraint, witness }
  | _, _ =>
    TransM.error s!"parseConstrainedType expects constrainedType, got {repr op.name}"

/-- The result of translating one top-level command: at most one of a static
    procedure, a type definition, or a global (static) field. -/
private structure TopLevel where
  proc : Option Procedure := none
  type : Option TypeDefinition := none
  field : Option Field := none
  heapField : Option HeapField := none

private def parseTopLevelWithGlobals (arg : Arg) : TransM TopLevel := do
  let .op op := arg
    | TransM.error s!"parseTopLevel expects operation"

  match op.name, op.args with
  | q`Laurel.procedureCommand, #[procArg] =>
    let proc ← parseProcedure procArg
    return { proc := some proc }
  | q`Laurel.coroutineCommand, #[coroutineArg] =>
    let proc ← parseCoroutine coroutineArg
    return { proc := some proc }
  | q`Laurel.compositeCommand, #[compositeArg] =>
    let typeDef ← parseComposite compositeArg
    return { type := some typeDef }
  | q`Laurel.datatypeCommand, #[datatypeArg] =>
    let typeDef ← parseDatatype datatypeArg
    return { type := some typeDef }
  | q`Laurel.constrainedTypeCommand, #[ctArg] =>
    let ct ← parseConstrainedType ctArg
    return { type := some (.Constrained ct) }
  | q`Laurel.typeAliasCommand, #[aliasArg] =>
    let .op aliasOp := aliasArg
      | TransM.error s!"typeAliasCommand expects operation"
    match aliasOp.name, aliasOp.args with
    | q`Laurel.typeAlias, #[nameArg, typeParamsArg, targetArg] =>
      let name ← translateIdent nameArg
      let typeArgs ← translateTypeParams typeParamsArg
      let target ← translateHighType targetArg
      return { type := some (.Alias { name := name, typeArgs := typeArgs, target := target }) }
    | _, _ => TransM.error s!"typeAliasCommand expects typeAlias op, got {repr aliasOp.name}"
  | q`Laurel.opaqueTypeCommand, #[opaqueArg] =>
    let .op opaqueOp := opaqueArg
      | TransM.error s!"opaqueTypeCommand expects operation"
    match opaqueOp.name, opaqueOp.args with
    | q`Laurel.opaqueType, #[nameArg, typeParamsArg] =>
      let name ← translateIdent nameArg
      let typeArgs ← translateTypeParams typeParamsArg
      return { type := some (.Opaque { name := name, typeArgs := typeArgs }) }
    | _, _ => TransM.error s!"opaqueTypeCommand expects opaqueType op, got {repr opaqueOp.name}"
  | q`Laurel.globalVarCommand, #[nameArg, typeArg, initArg] =>
    let name ← translateIdent nameArg
    let fieldType ← translateHighType typeArg
    let initializer ← match initArg with
      | .option _ (some (.op initOp)) => match initOp.name, initOp.args with
        | q`Laurel.initializer, #[valueArg] => translateStmtExpr valueArg
        | _, _ => TransM.error s!"global '{name.text}' has a malformed initializer"
      | .option _ none =>
        TransM.error s!"file-scope global '{name.text}' must declare an initializer: \
                        'var {name.text}: <type> := <value>'"
      | _ => TransM.error s!"global '{name.text}' has a malformed initializer"
    return { field := some { name := name, isMutable := true, type := fieldType,
                             initializer := some initializer } }
  | q`Laurel.heapFieldCommand, #[fieldArg, locationArg] =>
    let field ← parseField fieldArg
    let location ← match locationArg with
      | .option _ (some (.op locOp)) => match locOp.name, locOp.args with
        | q`Laurel.heapFieldLocation, #[nameArg] => translateIdent nameArg
        | _, _ => TransM.error s!"heap field '{field.name.text}' has a malformed location"
      | _ => pure field.name
    return { heapField := some { toField := field, location } }
  | q`Laurel.globalVarCommand, #[nameArg, _typeArg] =>
    let name ← translateIdent nameArg
    TransM.error s!"file-scope global '{name.text}' must declare an initializer: \
                    'var {name.text}: <type> := <value>'"
  | _, _ =>
    TransM.error s!"parseTopLevel expects procedureCommand, compositeCommand, datatypeCommand, constrainedTypeCommand, typeAliasCommand, or globalVarCommand, got {repr op.name}"

/-- Translate one non-global top-level command, preserving the existing public API. -/
def parseTopLevel (arg : Arg) : TransM (Option Procedure × Option TypeDefinition) := do
  let topLevel ← parseTopLevelWithGlobals arg
  if topLevel.field.isSome || topLevel.heapField.isSome then
    TransM.error
      "parseTopLevel expects procedureCommand, compositeCommand, or datatypeCommand, got `Laurel.globalVarCommand`"
  return (topLevel.proc, topLevel.type)

/--
Translate concrete Laurel syntax into abstract Laurel syntax
-/
def parseProgram (prog : StrataDDM.Program) : TransM Laurel.LaurelProgram := do
  let mut procedures : List Procedure := []
  let mut types : List TypeDefinition := []
  let mut fields : List Field := []
  let mut heapFields : List HeapField := []
  for op in prog.commands do
    let { proc := procOpt, type := typeOpt, field := fieldOpt, heapField := heapFieldOpt } ←
      parseTopLevelWithGlobals (.op op)
    match procOpt with
    | some proc => procedures := procedures ++ [proc]
    | none => pure ()
    match typeOpt with
    | some typeDef => types := types ++ [typeDef]
    | none => pure ()
    match fieldOpt with
    | some field => fields := fields ++ [field]
    | none => pure ()
    match heapFieldOpt with
    | some field => heapFields := heapFields ++ [field]
    | none => pure ()
  return {
    staticProcedures := procedures
    staticFields := fields
    types := types
    heapFields := heapFields
  }

end

end Laurel
