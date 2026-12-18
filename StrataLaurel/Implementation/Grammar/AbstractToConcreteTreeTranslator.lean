/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataDDM.AST
public import StrataLaurel.Implementation.LaurelAST
import StrataDDM.Format
import StrataLaurel.Implementation.Grammar.LaurelGrammar
import Strata.Util.Tactics

namespace Strata
namespace Laurel

public section

open Strata (SourceRange)
open StrataDDM (QualifiedIdent Arg Operation SepFormat FormatContext FormatState)

private def sr : SourceRange := .none

private def laurelOp (name : String) (args : Array Arg := #[]) : Arg :=
  .op { ann := sr, name := { dialect := "Laurel", name := name }, args := args }

private def ident (s : String) : Arg := .ident sr s

private def optionArg (a : Option Arg) : Arg := .option sr a

private def commaSep (args : Array Arg) : Arg := .seq sr .comma args

private def semicolonSep (args : Array Arg) : Arg := .seq sr .semicolonNewline args

private def seqArg (args : Array Arg) : Arg := .seq sr .none args

-- Internal-only: these are public because `mutual` prevents `private`
mutual

def highTypeToArg (t : HighTypeMd) : Arg := highTypeValToArg t.val
  termination_by sizeOf t
  decreasing_by cases t; simp; omega

def highTypeValToArg : HighType → Arg
  | .TInt => laurelOp "intType"
  | .TBool => laurelOp "boolType"
  | .TFloat64 => laurelOp "float64Type"
  | .TReal => laurelOp "realType"
  | .TString => laurelOp "stringType"
  | .TBv n => laurelOp "bvType" #[.num sr n]
  | .TMap k v => laurelOp "totalMapType" #[highTypeToArg k, highTypeToArg v]
  | .UserDefined name => laurelOp "compositeType" #[ident name.text]
  -- A type variable renders as a bare identifier in type position; resolution
  -- reclassifies it back to `.TVar` when it matches an in-scope type parameter.
  | .TVar name => laurelOp "compositeType" #[ident name.text]
  | .TVoid => laurelOp "compositeType" #[ident "void"]
  -- Type parameters discarded; the grammar cannot represent Set[T]
  | .TSet _et => laurelOp "compositeType" #[ident "Set"]
  | .TArray et => laurelOp "arrayType" #[highTypeToArg et]
  | .Applied base args =>
    -- Emit `Base<arg…>` as the grammar's `appliedType` op (whose name slot is an `Ident`,
    -- so peel the base to its name — mirrors `newTypeArgs`/`isType` emission). Emitting the
    -- args (not just the bare base) is what round-trips a generic `extends Base<T>`.
    match highBaseName? base.val with
    | some n => laurelOp "appliedType" #[ident n.text, commaSep (args.map highTypeToArg).toArray]
    | none => highTypeToArg base  -- unnameable base: best-effort (shouldn't occur)
  | .Intersection types =>
    match types with
    | [] => laurelOp "compositeType" #[ident "Unknown"]
    | t :: _ => highTypeToArg t
  | .Unknown => laurelOp "compositeType" #[ident "Unknown"]
  | .MultiValuedExpr _ => laurelOp "compositeType" #[ident "BUG_MultiValuedExpr"]
  termination_by t => sizeOf t
  decreasing_by
    -- The `.Applied` arm maps over the type-argument *list*, so its goal comes
    -- with an `x ∈ args` hypothesis; `term_by_mem` turns that into the size
    -- lemma. The remaining arms recurse into direct subterms.
    all_goals (try term_by_mem)
    all_goals (simp; try omega)

end

private def boolToArg (b : Bool) : Arg :=
  .op { ann := sr, name := { dialect := "Init", name := if b then "boolTrue" else "boolFalse" }, args := #[] }

private def operationName : Operation → String
  | .Eq => "eq" | .Neq => "neq" | .And => "and" | .Or => "or"
  | .AndThen => "andThen" | .OrElse => "orElse" | .Not => "not"
  | .Implies => "implies" | .Neg => "neg" | .Add => "add"
  | .Sub => "sub" | .Mul => "mul" | .Div => "div" | .Mod => "mod"
  | .DivT => "divT" | .ModT => "modT" | .Lt => "lt" | .Leq => "le"
  | .Gt => "gt" | .Geq => "ge" | .StrConcat => "strConcat"

/-- Recognize a type-specific Core primitive (`$intLe`, `$realAdd`, `$bv32SLt`, …)
    as the operator it implements, so a pass-generated call to one prints as
    `a <= b` rather than `$intLe(a, b)`.

    Printing only, and suppressed while printing an operator wrapper's own body:
    there the delegate name is the only thing saying which primitive that overload
    bottoms out in. Re-parsing the printed text yields the wrapper, not the
    delegate, so print→parse→print still converges on the same text but does not
    preserve the delegate.

    The `Div`/`Mod`/`DivT`/`ModT` family is deliberately absent: for `int` the
    plain and the `Safe` delegate would both print as `/`, hiding which one a dump
    actually holds. Reals have no `Safe` counterpart, so excluding them too is
    conservative. Those keep printing as calls. -/
private def operationOfDelegate? : String → Option Operation
  | "$intAdd"  | "$realAdd"  => some .Add
  | "$intSub"  | "$realSub"  => some .Sub
  | "$intMul"  | "$realMul"  => some .Mul
  | "$intNeg"  | "$realNeg"  => some .Neg
  | "$intLt"   | "$realLt"   => some .Lt
  | "$intLe"   | "$realLe"   => some .Leq
  | "$intGt"   | "$realGt"   => some .Gt
  | "$intGe"   | "$realGe"   => some .Geq
  | "$boolNot"     => some .Not
  | "$boolAnd"     => some .And
  | "$boolOr"      => some .Or
  | "$boolImplies" => some .Implies
  | "$bv1SLt" | "$bv8SLt" | "$bv16SLt" | "$bv32SLt" | "$bv64SLt" => some .Lt
  | "$bv1SLe" | "$bv8SLe" | "$bv16SLe" | "$bv32SLe" | "$bv64SLe" => some .Leq
  | "$bv1SGt" | "$bv8SGt" | "$bv16SGt" | "$bv32SGt" | "$bv64SGt" => some .Gt
  | "$bv1SGe" | "$bv8SGe" | "$bv16SGe" | "$bv32SGe" | "$bv64SGe" => some .Geq
  | _ => none

-- Internal-only: public because `partial` prevents `private` in this section
-- Printing never consults source locations, so this is defined on the bare
-- `StmtExpr`; `stmtExprToArg` below is the `StmtExprMd` wrapper.
-- `mapDelegates := false` keeps a type-specific delegate (`$intLe`) printing as a
-- call; it stays constant across the whole recursion.
partial def stmtExprValToArg (e : StmtExpr) (mapDelegates : Bool := true) : Arg :=
  go e
where
  stmtExprToArg (s : StmtExprMd) : Arg := go s.val
  fieldPathToArg (s : StmtExprMd) : Arg :=
    match s.val with
    | .Var (.Local name) => laurelOp "fieldPathRoot" #[ident name.text]
    | .Var (.Field obj field) => laurelOp "fieldPathStep" #[fieldPathToArg obj, ident field.text]
    | .Var (.ArrayElement a i) => laurelOp "fieldPathElement" #[fieldPathToArg a, stmtExprToArg i]
    | _ => laurelOp "fieldPathParen" #[stmtExprToArg s]
  variableToArg : Variable → Arg
    | .Local name => laurelOp "identifier" #[ident name.text]
    | .Field target field => laurelOp "fieldAccess" #[stmtExprToArg target, ident field.text]
    -- Declare is handled specially in the `Assign [⟨.Declare …⟩]` case of `go`.
    -- This fallback drops the type; it should not be reached in normal operation.
    | .Declare param => laurelOp "identifier" #[ident param.name.text]
    | .Stack _ => laurelOp "identifier" #[ident "$stack"]
    | .ArrayElement a i => laurelOp "arrayElement" #[stmtExprToArg a, stmtExprToArg i]
  go : StmtExpr → Arg
    | .LiteralBool b => laurelOp "literalBool" #[boolToArg b]
    | .LiteralInt n =>
      match n with
      | .ofNat n => laurelOp "int" #[.num sr n]
      | .negSucc n => laurelOp "neg" #[laurelOp "int" #[.num sr (n + 1)]]
    | .LiteralDecimal d => laurelOp "real" #[.decimal sr d]
    | .LiteralString s => laurelOp "string" #[.strlit sr s]
    | .LiteralBv value width => laurelOp "bvLiteral" #[.num sr value, .num sr width]
    | .Hole true _ => laurelOp "hole"
    | .Hole false _ => laurelOp "nondetHole"
    | .Var (.Local name) => laurelOp "identifier" #[ident name.text]
    | .Var (.Stack _) => laurelOp "identifier" #[ident "$stack"]
    | .Var (.ArrayElement a i) => laurelOp "arrayElement" #[stmtExprToArg a, stmtExprToArg i]
    | .NewArray t n => laurelOp "newArray" #[highTypeToArg t, stmtExprToArg n]
    | .ArrayLength a => go (.Call (some a) (mkId "length") [] [])
    | .Block stmts label invs _decreases =>
      let stmtArgs := stmts.map stmtExprToArg |>.toArray
      let invArgs := invs.map (fun i => laurelOp "invariantClause" #[stmtExprToArg i]) |>.toArray
      match label with
      | none => laurelOp "block" #[semicolonSep stmtArgs]
      | some l => laurelOp "labelledBlock" #[semicolonSep stmtArgs, ident l, seqArg invArgs]
    | .Var (.Declare param) =>
      let typeOpt := optionArg (param.type.map fun t => laurelOp "typeAnnotation" #[highTypeToArg t])
      let initOpt := optionArg none
      laurelOp "varDecl" #[ident param.name.text, typeOpt, initOpt]
    | .Assign [⟨.Declare param, _⟩] value =>
      let typeOpt := optionArg (param.type.map fun t => laurelOp "typeAnnotation" #[highTypeToArg t])
      let initOpt := optionArg (some (laurelOp "initializer" #[stmtExprToArg value]))
      laurelOp "varDecl" #[ident param.name.text, typeOpt, initOpt]
    | .Assign targets value =>
      if targets.length > 1 then
        let targetArgs := targets.map fun t =>
          match t.val with
          | .Declare ⟨name, ty?⟩ =>
            let typeOpt := optionArg (ty?.map fun t => laurelOp "typeAnnotation" #[highTypeToArg t])
            laurelOp "assignTargetDecl" #[ident name.text, typeOpt]
          | .Local name => laurelOp "assignTargetPath" #[laurelOp "fieldPathRoot" #[ident name.text]]
          | .Stack _ => laurelOp "assignTargetPath" #[laurelOp "fieldPathRoot" #[ident "$stack"]]
          | .ArrayElement a i => laurelOp "assignTargetPath" #[laurelOp "fieldPathElement" #[fieldPathToArg a, stmtExprToArg i]]
          | .Field target fieldName =>
            laurelOp "assignTargetPath" #[laurelOp "fieldPathStep" #[fieldPathToArg target, ident fieldName.text]]
        laurelOp "multiAssign" #[commaSep targetArgs.toArray, stmtExprToArg value]
      else
        let targetArg := match targets with
          | t :: _ => variableToArg t.val
          | [] => laurelOp "identifier" #[ident "_"]
        laurelOp "assign" #[targetArg, stmtExprToArg value]
    | .Var (.Field target field) =>
      laurelOp "fieldAccess" #[stmtExprToArg target, ident field.text]
    | .IncrDecr mode op target =>
      let opName := match mode, op with
        | .Pre,  .Incr => "preIncr"
        | .Pre,  .Decr => "preDecr"
        | .Post, .Incr => "postIncr"
        | .Post, .Decr => "postDecr"
      let targetArg := match target.val with
        | .Field obj fieldName =>
          laurelOp "fieldAccess" #[stmtExprToArg obj, ident fieldName.text]
        | .Local name => laurelOp "identifier" #[ident name.text]
        | .Declare param => laurelOp "identifier" #[ident param.name.text]
        | .Stack _ => laurelOp "identifier" #[ident "$stack"]
        | .ArrayElement a i => laurelOp "arrayElement" #[stmtExprToArg a, stmtExprToArg i]
      laurelOp opName #[targetArg]
    | .CompoundAssign op target rhs =>
      -- `op` is invariably Add/Sub/Mul/Div/Mod/StrConcat (the C2A translator only
      -- builds those); the fallback emits a non-reparsing sentinel so a future
      -- miswiring fails the round-trip instead of silently masquerading as `+=`.
      let opName := match op with
        | .Add => "addAssign" | .Sub => "subAssign" | .Mul => "mulAssign"
        | .Div => "divAssign" | .Mod => "modAssign" | .StrConcat => "strConcatAssign"
        | _ => "invalidCompoundAssign"
      let targetArg := match target.val with
        | .Field obj fieldName =>
          laurelOp "fieldAccess" #[stmtExprToArg obj, ident fieldName.text]
        | .Local name => laurelOp "identifier" #[ident name.text]
        | .Declare param => laurelOp "identifier" #[ident param.name.text]
        | .Stack _ => laurelOp "identifier" #[ident "$stack"]
        | .ArrayElement a i => laurelOp "arrayElement" #[stmtExprToArg a, stmtExprToArg i]
      laurelOp opName #[targetArg, stmtExprToArg rhs]
    -- The inferred `typeArgs` are DROPPED when printing: the grammar's `call` op has no
    -- type-argument slot (unlike `new`), so there is nothing to print them as. Nothing is lost —
    -- they are a resolution output, and re-resolving the printed program re-infers them.
    | .Call none callee args _ =>
      -- A call to a built-in operator wrapper (`$add`, `$lt`, …) came from
      -- operator syntax, so print it back as an operator to round-trip. A
      -- type-specific delegate (`$intLe`, …) prints as its operator too, unless
      -- delegate mapping is off.
      match (Operation.ofWrapperName? callee.text
              <|> (if mapDelegates then operationOfDelegate? callee.text else none)).filter
              (·.arity == args.length), args with
      | some op, [a] => laurelOp (operationName op) #[stmtExprToArg a]
      | some op, [a, b] => laurelOp (operationName op) #[stmtExprToArg a, stmtExprToArg b]
      | _, _ =>
        let calleeArg := laurelOp "identifier" #[ident callee.text]
        let argsArr := args.map stmtExprToArg |>.toArray
        laurelOp "call" #[calleeArg, commaSep argsArr]
    | .IfThenElse cond thenBr elseBr =>
      let elseOpt := optionArg (elseBr.map fun e => laurelOp "elseBranch" #[stmtExprToArg e])
      laurelOp "ifThenElse" #[stmtExprToArg cond, stmtExprToArg thenBr, elseOpt]
    | .While cond invs _decreases body postTest =>
      let invArgs := invs.map (fun i => laurelOp "invariantClause" #[stmtExprToArg i]) |>.toArray
      if postTest then
        -- `do … while`; grammar op order is `doWhile(body, cond, invariants)`.
        laurelOp "doWhile" #[stmtExprToArg body, stmtExprToArg cond, seqArg invArgs]
      else
        laurelOp "while" #[stmtExprToArg cond, seqArg invArgs, stmtExprToArg body]
    | .Return [] => laurelOp "return" #[optionArg none, optionArg none]
    | .Return (value :: more) =>
      let moreOpt := optionArg (if more.isEmpty then none
        else some (laurelOp "returnMore" #[commaSep (more.map stmtExprToArg).toArray]))
      laurelOp "return" #[optionArg (some (stmtExprToArg value)), moreOpt]
    | .Yield => laurelOp "yield" #[]
    | .Resume target none =>
      laurelOp "call" #[laurelOp "identifier" #[ident "resume"], commaSep #[stmtExprToArg target]]
    | .Resume target (some value) =>
      laurelOp "call" #[laurelOp "identifier" #[ident "resume"], commaSep #[stmtExprToArg target, stmtExprToArg value]]
    | .HasNext target =>
      laurelOp "call" #[laurelOp "identifier" #[ident "has_next"], commaSep #[stmtExprToArg target]]
    | .Goto label .blockEnd => laurelOp "exit" #[ident label]
    | .Goto label .blockStart => laurelOp "goto" #[ident label]
    -- A check-only assertion prints as `check`.
    | .Assert cond summary checkOnly =>
      let errOpt := optionArg (summary.map fun msg =>
        laurelOp "errorSummary" #[.strlit sr msg])
      laurelOp (if checkOnly then "check" else "assert") #[stmtExprToArg cond, errOpt]
    | .Assume cond => laurelOp "assume" #[stmtExprToArg cond]
    | .Throw value => laurelOp "throw" #[stmtExprToArg value]
    | .Try body catches finally? =>
      let catchArgs := catches.map (fun c =>
        let guardArg := optionArg (c.predicate.map fun p => laurelOp "catchGuard" #[stmtExprToArg p])
        laurelOp "catchClause" #[ident c.binding.text, guardArg, stmtExprToArg c.body]) |>.toArray
      let finallyArg := optionArg (finally?.map fun f => laurelOp "finallyClause" #[stmtExprToArg f])
      laurelOp "tryCatch" #[stmtExprToArg body, seqArg catchArgs, finallyArg]
    | .New name typeArgs =>
      let typeArgsArg := optionArg (if typeArgs.isEmpty then none
        else some (laurelOp "newTypeArgs" #[commaSep (typeArgs.map (fun t => highTypeToArg t)).toArray]))
      laurelOp "new" #[ident name.text, typeArgsArg]
    | .This => laurelOp "identifier" #[ident "this"]
    | .IsType target ty =>
      laurelOp "isType" #[stmtExprToArg target, highTypeToArg ty]
    | .AsType target ty =>
      laurelOp "asType" #[stmtExprToArg target, highTypeToArg ty]
    | .Call (some target) callee args _ =>
      -- Emit as a static call on target.callee(args)
      let calleeExpr := laurelOp "fieldAccess" #[stmtExprToArg target, ident callee.text]
      let argsArr := args.map stmtExprToArg |>.toArray
      laurelOp "call" #[calleeExpr, commaSep argsArr]
    | .Quantifier mode param trigger body =>
      let trigOpt := optionArg (trigger.map fun t => laurelOp "trigger" #[stmtExprToArg t])
      let opName := match mode with | .Forall => "forallExpr" | .Exists => "existsExpr"
      laurelOp opName #[ident param.name.text, highTypeToArg param.type, trigOpt, stmtExprToArg body]
    | .ReferenceEquals lhs rhs =>
      laurelOp "eq" #[stmtExprToArg lhs, stmtExprToArg rhs]
    | .Assigned name => laurelOp "call" #[laurelOp "identifier" #[ident "assigned"], commaSep #[stmtExprToArg name]]
    | .Old value none => laurelOp "old" #[stmtExprToArg value]
    -- A labeled `old` has no surface syntax (a transient lowering artifact);
    -- printed as a call only for `.laurel.st` debug dumps.
    | .Old value (some label) =>
      laurelOp "call" #[laurelOp "identifier" #[ident "oldAt"], commaSep #[laurelOp "identifier" #[ident label.text], stmtExprToArg value]]
    | .OldGuarantee value => laurelOp "oldGuarantee" #[stmtExprToArg value]
    | .OldRelies value => laurelOp "oldRelies" #[stmtExprToArg value]
    -- No surface syntax (a transient lowering artifact); printed as a call
    -- only for `.laurel.st` debug dumps.
    | .Snapshot label =>
      laurelOp "call" #[laurelOp "identifier" #[ident "snapshot"], commaSep #[laurelOp "identifier" #[ident label.text]]]
    | .Fresh value => laurelOp "call" #[laurelOp "identifier" #[ident "fresh"], commaSep #[stmtExprToArg value]]
    | .ProveBy value _proof => go value.val
    | .ContractOf _type fn => go fn.val
    | .Abstract => laurelOp "identifier" #[ident "abstract"]
    | .All => laurelOp "identifier" #[ident "all"]
    | .PureFieldUpdate target field value =>
      -- Not directly in grammar; emit as assignment to field
      laurelOp "assign" #[
        laurelOp "fieldAccess" #[stmtExprToArg target, ident field.text],
        stmtExprToArg value
      ]

-- Internal-only: public because `partial` prevents `private` in this section
def stmtExprToArg (s : StmtExprMd) : Arg := stmtExprValToArg s.val

/-- `stmtExprToArg` for the body of an operator wrapper: a type-specific delegate
    keeps printing as `$intLe(x, y)`, so each overload still shows its primitive. -/
def stmtExprToArgKeepDelegates (s : StmtExprMd) : Arg :=
  stmtExprValToArg s.val (mapDelegates := false)

private def parameterToArg (p : Parameter) : Arg :=
  laurelOp "parameter" #[ident p.name.text, highTypeToArg p.type]

private def fieldToArg (f : Field) : Arg :=
  if f.isMutable then
    laurelOp "mutableField" #[ident f.name.text, highTypeToArg f.type]
  else
    laurelOp "immutableField" #[ident f.name.text, highTypeToArg f.type]

/-- Pick the clause op name for a condition's `mode`. `Both` is the plain
    clause, `Assume` the `free` form, and `Assert` the `checked` form. -/
private def clauseOpName (base : String) : ConditionMode → String
  | .Both => base
  | .Assume => "free" ++ base.capitalize
  | .Assert => "checked" ++ base.capitalize

private def requiresClauseToArg (c : Condition) : Arg :=
  let errOpt := optionArg (c.summary.map fun msg =>
    laurelOp "errorSummary" #[.strlit sr msg])
  laurelOp (clauseOpName "requiresClause" c.mode) #[stmtExprToArg c.condition, errOpt]

private def errorSummaryToArg (summary : Option String) : Arg :=
  optionArg (summary.map fun msg => laurelOp "errorSummary" #[.strlit sr msg])

private def ensuresClauseToArg (c : Condition) : Arg :=
  laurelOp (clauseOpName "ensuresClause" c.mode)
    #[stmtExprToArg c.condition, errorSummaryToArg c.summary]

private def modifiesTargetsToArgs (targets : List StmtExprMd) : Array Arg :=
  let (wildcards, specific) := targets.partition StmtExprMd.isWildcard
  let wildcardArgs := wildcards.map (fun _ => laurelOp "modifiesWildcard" #[]) |>.toArray
  let specificArgs := if specific.isEmpty then #[]
    else #[laurelOp "modifiesClause" #[commaSep (specific.map stmtExprToArg |>.toArray)]]
  wildcardArgs ++ specificArgs

/-- Guards have no *authored* syntax (only passes create them), so a guarded
    group prints its guard as a `when`-suffixed clause via `modifiesWhenClause`.
    The clause is a real grammar op that `ConcreteToAbstractTreeTranslator`
    parses back — the round-trip is deliberate, so between-pass output stays
    loadable; do not drop either side. An unguarded group prints exactly as
    before. -/
private def modifiesClausesToArgs (groups : List ModifiesGroup) : Array Arg :=
  groups.foldl (init := #[]) fun acc g =>
    match g.guard with
    | none => acc ++ modifiesTargetsToArgs g.targets
    | some guard =>
      acc.push (laurelOp "modifiesWhenClause"
        #[commaSep (g.targets.map stmtExprToArg |>.toArray), stmtExprToArg guard])

/-- Emit the `Option TypeParams` slot: `none` for monomorphic, else
    `<T, U>`. Position matches the grammar (right after the name). -/
private def typeParamsToArg (typeArgs : List Identifier) : Arg :=
  if typeArgs.isEmpty then optionArg none
  else optionArg (some (laurelOp "typeParams"
    #[commaSep (typeArgs.map (fun t => ident t.text) |>.toArray)]))

private def procedureToOp (proc : Procedure) : StrataDDM.Operation :=
  let params := proc.inputs.map parameterToArg |>.toArray
  let returnTypeArg : Arg :=
    match proc.outputs with
    | [single] =>
      if single.name.text == resultOutputName
      then optionArg (some (laurelOp "returnType" #[highTypeToArg single.type]))
      else optionArg none
    | _ => optionArg none
  let returnParamsArg : Arg :=
    match proc.outputs with
    | [single] =>
      if single.name.text == resultOutputName
      then optionArg none
      else optionArg (some (laurelOp "returnParameters" #[commaSep #[parameterToArg single]]))
    | _ =>
      if proc.outputs.isEmpty then optionArg none
      else optionArg (some (laurelOp "returnParameters" #[commaSep (proc.outputs.map parameterToArg |>.toArray)]))
  let requiresArgs := proc.preconditions.map requiresClauseToArg |>.toArray
  -- `throws` carries the binding as well as the type. The two are set together by
  -- the parser (one op), and `EliminateExceptions` clears them together, so the
  -- fallback name below is unreachable for anything this printer is given.
  let throwsBindingArg := ident (proc.throwsBinding.map (·.text) |>.getD "e")
  let throwsArg := optionArg <|
    if proc.throwsInferred then
      some (match proc.throwsType with
        | some t => laurelOp "throwsDeclaredInferredClause" #[throwsBindingArg, highTypeToArg t]
        | none => laurelOp "throwsInferredClause" #[throwsBindingArg])
    else proc.throwsType.map fun t =>
      laurelOp "throwsClause" #[throwsBindingArg, highTypeToArg t]
  let throwsOnArgs := proc.throwsOn.map (fun blk =>
    let ens := blk.postconditions.map (fun c =>
      laurelOp "throwsOnEnsures" #[stmtExprToArg c.condition, errorSummaryToArg c.summary])
    let mods := if blk.modifies.isEmpty then []
      else [laurelOp "throwsOnModifies" #[commaSep (blk.modifies.map stmtExprToArg |>.toArray)]]
    laurelOp "throwsOnClause"
      #[stmtExprToArg blk.guard, seqArg (ens ++ mods).toArray]) |>.toArray
  let invokeOnArg := optionArg (proc.invokeOn.map fun e =>
    laurelOp "invokeOnClause" #[stmtExprToArg e])
  let entryArg := optionArg (if proc.isInterpretEntry then some (laurelOp "entryClause" #[]) else none)
  let implicitArg := optionArg (if proc.isImplicit then some (laurelOp "implicitClause" #[]) else none)
  let frameArg := optionArg (if proc.isFrame then some (laurelOp "frameClause" #[]) else none)
  let unverifiedArg := optionArg (if proc.isUnverified then some (laurelOp "unverifiedClause" #[]) else none)
  -- The exceptional behavior cases live inside `opaqueSpec` alongside
  -- `ensures`/`modifies`, so they are emitted with it. (A `.Transparent` body has
  -- no spec block to carry them; such a procedure cannot be written in the
  -- surface grammar, since these cases require `opaque`.)
  -- One clause per non-empty list; each carries its names as a `CommaSepBy Ident`.
  let globalsClauseArgs (opName : String) (globals : List Identifier) : Array Arg :=
    if globals.isEmpty then #[]
    else #[laurelOp opName #[commaSep (globals.map (ident ·.text) |>.toArray)]]
  let readsArgs := globalsClauseArgs "readsGlobalsClause" proc.readsGlobals
  let writesArgs := globalsClauseArgs "writesGlobalsClause" proc.writesGlobals
  -- This procedure IS an operator wrapper: its body names the primitive the
  -- overload bottoms out in, so do not print that name as an operator.
  let bodyToArg :=
    if (Operation.ofWrapperName? proc.name.text).isSome
    then stmtExprToArgKeepDelegates else stmtExprToArg
  let (opaqueSpecArg, bodyArg) := match proc.body with
    | .Transparent body =>
      (optionArg none, optionArg (some (laurelOp "body" #[bodyToArg body])))
    | .Opaque postconds impl modifies =>
      let ens := postconds.map ensuresClauseToArg |>.toArray
      let mods := if modifies.isEmpty then #[] else modifiesClausesToArgs modifies
      let body := optionArg (impl.map fun e => laurelOp "body" #[bodyToArg e])
      (optionArg (some (laurelOp "opaqueSpec"
        #[seqArg ens, seqArg mods, seqArg throwsOnArgs,
          seqArg readsArgs, seqArg writesArgs])), body)
    | .Abstract postconds =>
      let ens := postconds.map ensuresClauseToArg |>.toArray
      (optionArg (some (laurelOp "opaqueSpec"
        #[seqArg ens, seqArg #[], seqArg throwsOnArgs,
          seqArg readsArgs, seqArg writesArgs])), optionArg none)
    | .External =>
      (optionArg none, optionArg (some (laurelOp "externalBody")))
  { ann := sr
    name := { dialect := "Laurel", name := "procedure" }
    args := #[
      ident proc.name.text,
      typeParamsToArg proc.typeArgs,
      commaSep params,
      returnTypeArg,
      returnParamsArg,
      throwsArg,
      seqArg requiresArgs,
      invokeOnArg,
      entryArg,
      implicitArg,
      frameArg,
      unverifiedArg,
      opaqueSpecArg,
      bodyArg
    ] }

private def compositeToOp (ct : CompositeType) : StrataDDM.Operation :=
  let extendsArg := if ct.extending.isEmpty then
    optionArg none
  else
    -- `extending` is now `List HighTypeMd`: emit each parent as a full type (a bare
    -- `Base` renders via `compositeType`, a generic `Base<T>` via `appliedType`).
    optionArg (some (laurelOp "extends" #[commaSep (ct.extending.map highTypeToArg |>.toArray)]))
  let fields := ct.fields.map fieldToArg |>.toArray
  let procs := ct.instanceProcedures.map (fun p => .op (procedureToOp p)) |>.toArray
  let compositeOp : StrataDDM.Operation :=
    { ann := sr
      name := { dialect := "Laurel", name := "composite" }
      args := #[ident ct.name.text, typeParamsToArg ct.typeArgs, extendsArg, seqArg fields, seqArg procs] }
  { ann := sr
    name := { dialect := "Laurel", name := "compositeCommand" }
    args := #[.op compositeOp] }

private def datatypeConstructorArgToArg (p : Parameter) : Arg :=
  laurelOp "datatypeConstructorArg" #[ident p.name.text, highTypeToArg p.type]

private def datatypeConstructorToArg (c : DatatypeConstructor) : Arg :=
  if c.args.isEmpty then
    laurelOp "datatypeConstructorNoArgs" #[ident c.name.text]
  else
    let args := c.args.map datatypeConstructorArgToArg |>.toArray
    laurelOp "datatypeConstructor" #[ident c.name.text, commaSep args]

private def datatypeToOp (dt : DatatypeDefinition) : StrataDDM.Operation :=
  let ctors := dt.constructors.map datatypeConstructorToArg |>.toArray
  let ctorList := laurelOp "datatypeConstructorList" #[commaSep ctors]
  let datatypeOp : StrataDDM.Operation :=
    { ann := sr
      name := { dialect := "Laurel", name := "datatype" }
      args := #[ident dt.name.text, typeParamsToArg dt.typeArgs, ctorList] }
  { ann := sr
    name := { dialect := "Laurel", name := "datatypeCommand" }
    args := #[.op datatypeOp] }

private def constrainedTypeToOp (ct : ConstrainedType) : StrataDDM.Operation :=
  let ctOp : StrataDDM.Operation :=
    { ann := sr
      name := { dialect := "Laurel", name := "constrainedType" }
      args := #[
        ident ct.name.text,
        ident ct.valueName.text,
        highTypeToArg ct.base,
        stmtExprToArg ct.constraint,
        stmtExprToArg ct.witness
      ] }
  { ann := sr
    name := { dialect := "Laurel", name := "constrainedTypeCommand" }
    args := #[.op ctOp] }

private def typeDefinitionToOp : TypeDefinition → StrataDDM.Operation
  | .Composite ct => compositeToOp ct
  | .Constrained ct => constrainedTypeToOp ct
  | .Datatype dt => datatypeToOp dt
  | .Alias ta =>
    let aliasOp : StrataDDM.Operation :=
      { ann := sr
        name := { dialect := "Laurel", name := "typeAlias" }
        args := #[ident ta.name.text, typeParamsToArg ta.typeArgs, highTypeToArg ta.target] }
    { ann := sr
      name := { dialect := "Laurel", name := "typeAliasCommand" }
      args := #[.op aliasOp] }
  | .Opaque ot =>
    let opaqueOp : StrataDDM.Operation :=
      { ann := sr
        name := { dialect := "Laurel", name := "opaqueType" }
        args := #[ident ot.name.text, typeParamsToArg ot.typeArgs] }
    { ann := sr
      name := { dialect := "Laurel", name := "opaqueTypeCommand" }
      args := #[.op opaqueOp] }

private def procedureCommandOp (proc : Procedure) : StrataDDM.Operation :=
  { ann := sr
    name := { dialect := "Laurel", name := "procedureCommand" }
    args := #[.op (procedureToOp proc)] }

private def globalVarCommandOp (f : Field) : StrataDDM.Operation :=
  { ann := sr
    name := { dialect := "Laurel", name := "globalVarCommand" }
    args := #[ident f.name.text, highTypeToArg f.type,
              optionArg (f.initializer.map fun value =>
                laurelOp "initializer" #[stmtExprToArg value])] }

private def heapFieldCommandOp (f : HeapField) : StrataDDM.Operation :=
  { ann := sr
    name := { dialect := "Laurel", name := "heapFieldCommand" }
    args := #[fieldToArg f.toField,
              optionArg (if f.location.text == f.name.text then none
                else some (laurelOp "heapFieldLocation" #[ident f.location.text]))] }

/-- Convert a Laurel.LaurelProgram to a StrataDDM.Program (DDM concrete syntax tree).
    The resulting program can be formatted using `StrataDDM.Program.format` to
    produce Laurel source text.
    Note: `constants` are not emitted because the Laurel grammar has no
    top-level command for them. `staticFields` are emitted as `globalVarCommand`s
    so that a program with globals round-trips through source. -/
def programToStrata (prog : Laurel.LaurelProgram) : StrataDDM.Program :=
  let fieldOps := prog.staticFields.map globalVarCommandOp |>.toArray
  let heapFieldOps := prog.heapFields.map heapFieldCommandOp |>.toArray
  let typeOps := prog.types.map typeDefinitionToOp |>.toArray
  let procOps := (prog.staticFunctions ++ prog.staticProcedures).map procedureCommandOp |>.toArray
  StrataDDM.Program.create Laurel_map "Laurel" (fieldOps ++ heapFieldOps ++ typeOps ++ procOps)

/-! ### Identifiers named `check`

`check` is a Laurel keyword (the `check` statement), so an identifier named `check` is written
`|check|`. DDM pipe-delimits keyword-named identifiers only under `quoteKeywords`, which also
delimits every name that some token could swallow, such as each name starting with `t` (after
` /t `): that would change how most programs print. So the printer delimits `check` alone: before
formatting, an identifier `check` is renamed to `checkMark`, a name DDM must delimit (it starts
with a control character); after formatting, the text `checkMark` becomes `check`, which leaves
`|check|`. -/

/-- The name an identifier `check` is printed under before `unmarkCheck`. -/
private def checkMark : String := "\x01check"

/-- The concrete syntax tree `a` with each identifier `check` renamed to `checkMark`. -/
private partial def markCheck : Arg → Arg
  | .op o => .op { o with args := o.args.map markCheck }
  | .ident ann s => .ident ann (if s == "check" then checkMark else s)
  | .option ann a => .option ann (a.map markCheck)
  | .seq ann sep as => .seq ann sep (as.map markCheck)
  | a => a

/-- The operation `o` with each identifier `check` renamed to `checkMark`. -/
private def markCheckOp (o : StrataDDM.Operation) : StrataDDM.Operation :=
  { o with args := o.args.map markCheck }

/-- The formatted text `f` with `checkMark` written `check`. -/
private def unmarkCheck : Std.Format → Std.Format
  | .text s => .text (s.replace checkMark "check")
  | .append a b => .append (unmarkCheck a) (unmarkCheck b)
  | .nest n f => .nest n (unmarkCheck f)
  | .group f b => .group (unmarkCheck f) b
  | .tag n f => .tag n (unmarkCheck f)
  | f@.nil | f@.line | f@(.align _) => f

/-- Format a Laurel program by converting to DDM concrete syntax and using the grammar-based formatter.
    This avoids duplicating the grammar in a separate formatter. An identifier named `check`
    prints as `|check|`, so the text parses back to the same names. -/
def formatProgram (prog : Laurel.LaurelProgram) : Std.Format :=
  let sp := programToStrata prog
  let c := sp.formatContext {}
  let s := sp.formatState
  let fmts := sp.commands.map fun cmd => (StrataDDM.mformat (markCheckOp cmd) c s).format
  unmarkCheck (Std.Format.joinSep fmts.toList "\n\n")

open Std (Format format)
open Std.Format

private def laurelFmtCtx : FormatContext :=
  FormatContext.ofDialects Laurel_map

private def laurelFmtState : FormatState where
  openDialects := ({} : Std.HashSet String).insert "Laurel"

/-- The text of a fragment; an identifier named `check` prints as `|check|`. -/
private def formatArg (a : Arg) : Format :=
  unmarkCheck (StrataDDM.mformat (markCheck a) laurelFmtCtx laurelFmtState).format

/-- The text of an operation; an identifier named `check` prints as `|check|`. -/
private def formatOp (o : StrataDDM.Operation) : Format :=
  unmarkCheck (StrataDDM.mformat (markCheckOp o) laurelFmtCtx laurelFmtState).format

def formatHighType (t : HighTypeMd) : Format := formatArg (highTypeToArg t)
def formatHighTypeVal (t : HighType) : Format := formatArg (highTypeValToArg t)
def formatStmtExpr (s : StmtExprMd) : Format := formatArg (stmtExprToArg s)
def formatStmtExprVal (s : StmtExpr) : Format := formatArg (stmtExprValToArg s)
def formatParameter (p : Parameter) : Format := formatArg (parameterToArg p)
def formatField (f : Field) : Format := formatArg (fieldToArg f)
def formatHeapField (f : HeapField) : Format := formatOp (heapFieldCommandOp f)
def formatDatatypeConstructor (c : DatatypeConstructor) : Format := formatArg (datatypeConstructorToArg c)
def formatProcedure (proc : Procedure) : Format := formatOp (procedureToOp proc)
def formatCompositeType (ct : CompositeType) : Format := formatOp (compositeToOp ct)
def formatConstrainedType (ct : ConstrainedType) : Format := formatOp (constrainedTypeToOp ct)
def formatDatatypeDefinition (dt : DatatypeDefinition) : Format := formatOp (datatypeToOp dt)
def formatOpaqueTypeDefinition (ot : OpaqueTypeDefinition) : Format :=
  formatOp (typeDefinitionToOp (.Opaque ot))

def formatTypeDefinition : TypeDefinition → Format
  | .Composite ty => formatCompositeType ty
  | .Constrained ty => formatConstrainedType ty
  | .Datatype ty => formatDatatypeDefinition ty
  -- Emit via the op path (like the other type defs) so the target type uses the grammar's
  -- `typeAlias` arg slot — re-parseable — rather than `formatHighType`'s parenthesized form.
  | .Alias ta => formatOp (typeDefinitionToOp (.Alias ta))
  | .Opaque ot => formatOpaqueTypeDefinition ot

def formatVariable (v : Variable) : Format :=
  formatArg (stmtExprValToArg (.Var v))

def formatVariableMd (v : VariableMd) : Format :=
  formatArg (stmtExprToArg ⟨.Var v.val, v.source⟩)

def formatConstant (c : Constant) : Format :=
  "const " ++ format c.name ++ ": " ++ formatHighType c.type ++
  match c.initializer with
  | none => ""
  | some e => " := " ++ formatStmtExpr e

instance : Std.ToFormat HighTypeMd where format := formatHighType
instance : Std.ToFormat HighType where format := formatHighTypeVal
instance : Std.ToFormat StmtExprMd where format := formatStmtExpr
instance : Std.ToFormat StmtExpr where format := formatStmtExprVal
instance : Std.ToFormat Parameter where format := formatParameter
instance : Std.ToFormat Procedure where format := formatProcedure
instance : Std.ToFormat Field where format := formatField
instance : Std.ToFormat CompositeType where format := formatCompositeType
instance : Std.ToFormat ConstrainedType where format := formatConstrainedType
instance : Std.ToFormat DatatypeConstructor where format := formatDatatypeConstructor
instance : Std.ToFormat DatatypeDefinition where format := formatDatatypeDefinition
instance : Std.ToFormat OpaqueTypeDefinition where format := formatOpaqueTypeDefinition
instance : Std.ToFormat Variable where format := formatVariable
instance : Std.ToFormat VariableMd where format := formatVariableMd
instance : Std.ToFormat Constant where format := formatConstant
instance : Std.ToFormat TypeDefinition where format := formatTypeDefinition
instance : Std.ToFormat LaurelProgram where format := formatProgram

instance : Repr StmtExpr where
  reprPrec r _ := s!"{Std.format r}"

instance : Repr HighType where
  reprPrec r _ := s!"{Std.format r}"

deriving instance Repr for Strata.Laurel.ConditionMode
deriving instance Repr for Strata.Laurel.Parameter
-- `Condition` and `Body` used to get their `Repr` derived implicitly, as members
-- of the same `mutual` clique as `Procedure`, when `Procedure` was derived below.
-- `Procedure` now lives outside that block, so derive them explicitly and in
-- dependency order (`Body` carries `List Condition`) before the types that use them.
deriving instance Repr for Strata.Laurel.Condition
deriving instance Repr for Strata.Laurel.Body
deriving instance Repr for Strata.Laurel.ThrowsOnBlock
deriving instance Repr for Strata.Laurel.CoroutineContracts
deriving instance Repr for Strata.Laurel.Procedure
deriving instance Repr for Strata.Laurel.Field
deriving instance Repr for Strata.Laurel.CompositeType
deriving instance Repr for Strata.Laurel.ConstrainedType
deriving instance Repr for Strata.Laurel.DatatypeConstructor
deriving instance Repr for Strata.Laurel.DatatypeDefinition
deriving instance Repr for Strata.Laurel.OpaqueTypeDefinition
deriving instance Repr for Strata.Laurel.Constant

end

end Laurel
end Strata
