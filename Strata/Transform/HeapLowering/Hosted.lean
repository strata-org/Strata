/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CoreTypeCheck
public import Strata.Transform.HeapLowering
public import Strata.Languages.Core.HeapWellFormed
public import Strata.Languages.Core.TypeDecl

/-! # Hosting the heap API in Core

The concrete source elaboration gives the API its definitional meaning; this file
keeps the shared client detection, the implementation-prefix renames and the
factory-stability check (`checkLayoutFactory`), the flag-off hint for failures that
mention the heap vocabulary (`withHostedHint`), and the model-validation recognizer for
layout-generated names (`touchesLayout`). -/

namespace Core.Heap.Hosting

public section

open Lambda Imperative Core Core.Heap

/-! ## Detection -/

/-- Find hosted type references in signatures, locals, binders and type definitions. -/
private def mentionsHostedType (names : List String) (d : Decl) : Bool :=
  let uses (t : LMonoTy) := t.mentionsTyCon names
  let allFree := fun t => !uses t
  mentionsTyAmong names d || (match d with
    | .proc q _ => !(Procedure.allBodyTys allFree q.body)
    | .recFuncBlock fs _ => fs.any fun f => (f.output :: f.inputs.values).any uses
    | .type (.syn s) _ => uses s.type
    | .type (.data ds) _ => ds.any fun dt => dt.constrs.any fun k => k.args.any fun a => uses a.2
    | _ => false) || d.ownExprs.any (fun e => !(allExprTys allFree e))

/-- Does `p` mention the heap API's vocabulary anywhere: an API operation (the
    private witnesses included), an API type, or a call to `Heap.new`? Under
    `--heap-api` every API name is reserved for the API whether the program uses
    it or not, so there is no self-declaration carve-out here: `elaborate`
    refuses declarations bearing API names before this scan matters. -/
def hostedDetect (p : Program) : Bool :=
  !(Program.allExprs
      (fun e => (Lambda.LExpr.getOps e).all fun o => !apiOpNames.contains o.name) p)
    || p.decls.any (mentionsHostedType apiTypeNames)
    || p.callSites.any (·.procName == heapNewProc.header.name.name)

/-- The name of the API's `Heap.new`. -/
def heapNewName : String := heapNewProc.header.name.name

/-- `line` without its `file:line:col:` location prefix, when it starts with one.
    A file's path is not program text — a path may contain spaces — so a component
    named like the vocabulary (`…/Ref/bad.core.st`) must never count as a use. Only
    a leading prefix is dropped: a `digits:digits:` run later in the line is the
    diagnostic's own text, and the words before it still count. -/
private def dropLocPrefix (line : String) : String :=
  let parts := line.splitOn ":"
  let isNum (s : String) := !s.isEmpty && s.toList.all Char.isDigit
  if 2 < parts.length && isNum parts[1]! && isNum parts[2]! then
    String.intercalate ":" (parts.drop 3)
  else line

/-- Append the `--heap-api` hint to a failure naming public hosted vocabulary the
    program does not declare. Without the flag the names are the program's to
    declare, so an unresolved one is either a missing declaration or a program
    written for the hosted API; the hint names both ways out. On a parse error
    (`parsing`) nothing counts as declared and the text may well declare the name —
    the parse fails because the spelling is a grammar token — so the way out the
    hint names is quoting the name, not declaring it. The `file:line:col:` prefix
    of a diagnostic line is dropped before matching. -/
def withHostedHint (p : Program) (err : Strata.Message) (parsing : Bool := false) :
    Strata.Message :=
  let declared : Std.HashSet String := .ofList
    (p.decls.flatMap fun d => (d.names.map (·.name)) ++ (d.funcNames.map (·.name)))
  let msgText := toString err.message
  let body := String.intercalate "\n" ((msgText.splitOn "\n").map dropLocPrefix)
  -- Whole identifiers only: `Ref` inside `Reference` is not a hosted-vocabulary use.
  let tokens := (body.split fun c =>
    !(c.isAlphanum || c == '_' || c == '.' || c == '$')).toList.map (·.toString)
  let publicNames := (apiOpNames.filter (!isPrivateAllocOp ·)) ++ apiTypeNames ++ [heapNewName]
  match publicNames.find? fun n => !declared.contains n && tokens.contains n with
  | some n =>
    let fix := if parsing then s!"write |{n}| to use it as your own name"
      else "declare it"
    { err with message := s!"{err.message}\n{n} is hosted heap vocabulary: \
      {fix}, or verify with --heap-api on." }
  | none => err

/-! ## Detecting factory rows that mention the API vocabulary

Nothing is ever renamed: `renFunc` maps a function's API names under `implPrefix` and
`checkLayoutFactory` compares the result with the original. A row the map changes
mentions vocabulary a layout reinterprets, so the run refuses it. -/

/-- Concrete API names share the prefix reserved for heap-generated declarations. -/
@[expose] def implPrefix : String := "$__heap.impl."

@[expose] def implName (n : String) : String := implPrefix ++ n

/-- The type names the rename maps: the API's. -/
def renamedTypeNames : List String := apiTypeNames

def renTyName (n : String) : String :=
  if renamedTypeNames.contains n then implName n else n

/-- The function-shaped names the rename maps: the API's
    functions (`Ref.null` included) and `Heap.new`. -/
def renamedFnNames : List String := apiOpNames ++ [heapNewName]

/-- API operations get the implementation prefix. A datatype eliminator is named
    after its entire type, which may itself contain `..`. Accessors of renamed types
    follow their type through the separate `T..field` convention. -/
def renOpName (n : String) : String :=
  if renamedFnNames.contains n then implName n
  else if let some ty := n.dropSuffix? "$Elim" then renTyName ty.toString ++ "$Elim"
  else match n.splitOn destructorSeparator with
    | [d, rest] =>
      if renamedTypeNames.contains d then renTyName d ++ destructorSeparator ++ rest else n
    | _ => n

mutual
/-- Rename a monomorphic type's constructor names. TOTAL, with an explicit
    list walk (`renTys` is the pointwise `map`), so a proof could recurse over
    its equations. Top-level mutual
    (not `where`): module `where`-aux names are not importable. -/
def renTy : LMonoTy → LMonoTy
  | .ftvar a => .ftvar a
  | .bitvec n => .bitvec n
  | .tcons n args => .tcons (renTyName n) (renTys args)

/-- The list walk of `renTy`. -/
def renTys : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => renTy t :: renTys ts
end

private def renSort : LSort → LSort
  | .tcons n args => .tcons (renTyName n) (args.map renSort)
  | .bitvec n => .bitvec n

/-- Rename constructors and ground sorts throughout datatype and collection literals. -/
private def renConst : LConst → LConst
  | .mapConst k v d ⟨entries⟩ =>
    .mapConst (renSort k) (renSort v) (renConst d) (renEntries entries).toArray
  | .sequenceConst a ⟨elems⟩ => .sequenceConst (renSort a) (renElems elems).toArray
  | .dataConst n tys ty ⟨args⟩ =>
    .dataConst (renOpName n) (tys.map renSort) (renSort ty) (renElems args).toArray
  | c => c
where
  renEntries : List (LConst × LConst) → List (LConst × LConst)
    | [] => []
    | (key, value) :: rest => (renConst key, renConst value) :: renEntries rest
  renElems : List LConst → List LConst
    | [] => []
    | elem :: rest => renConst elem :: renElems rest

/-- Rename an expression's operation names and type annotations. TOTAL:
    plain structural recursion. -/
def renExpr : Expr → Expr
  | .const m c => .const m (renConst c)
  | .bvar m i => .bvar m i
  | .read m x ty => .read m x (ty.map renTy)
  | .op m o ty => .op m { o with name := renOpName o.name } (ty.map renTy)
  | .abs m n ty e => .abs m n (ty.map renTy) (renExpr e)
  | .quant m k n ty tr e => .quant m k n (ty.map renTy) (renExpr tr) (renExpr e)
  | .app m f a => .app m (renExpr f) (renExpr a)
  | .ite m c t e => .ite m (renExpr c) (renExpr t) (renExpr e)
  | .eq m a b => .eq m (renExpr a) (renExpr b)

def renFunc (f : Function) : Function :=
  { f with
      name := { f.name with name := renOpName f.name.name },
      inputs := f.inputs.map (fun (x, t) => (x, renTy t)),
      output := renTy f.output,
      body := f.body.map renExpr,
      axioms := f.axioms.map renExpr,
      preconditions := f.preconditions.map (fun c => { c with expr := renExpr c.expr }),
      measure := f.measure.map renExpr }

/-! ## Factory stability across a heap representation change -/

/-- The verifier keeps the caller's factory across a heap representation change. Its
    rows must still denote the same functions on the layout's output, so a row may not
    mention vocabulary the layout reinterprets. Built-in evaluators come from
    `Core.Factory.addFactory`, which prohibits overriding an existing Core function. -/
def checkLayoutFactory (factory : Lambda.Factory CoreLParams) (out : Program) :
    Except String Unit := do
  let outputFns : Std.HashSet String :=
    .ofList (out.decls.flatMap fun d => d.funcNames.map (·.name))
  for row in factory.toArray do
    let n := row.name.name
    if outputFns.contains n then
      throw s!"heap lowering: the output would shadow factory function {n}"
    if n ∉ Core.Factory then
      let f := row.toFunc
      if renFunc f != f ||
          f.exprs.any (fun e => e.getOps.any fun op => outputFns.contains op.name) then
        throw s!"heap lowering: factory function {n} refers to vocabulary changed by the lowering"
      if row.concreteEval.isSome then
        throw s!"heap lowering: factory function {n} has an external evaluator that can \
          inspect lowered expressions"
      if !f.typeArgs.isEmpty && (!f.axioms.isEmpty || f.isRecursive) then
        throw s!"heap lowering: the polymorphic axioms or recursion of factory function {n} \
          can constrain the lowered footprint domain"
      if let some base := Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr then
        if renOpName base != base || outputFns.contains base then
          throw s!"heap lowering: factory function {n} is a copy of {base}, \
            which the lowering changes"

/-! ## Model validation after a heap representation change

An obligation containing generated heap vocabulary needs a source witness for a SAT result.
The verifier skips validation on runs where the phase left the program and factory unchanged. -/

/-- Recognize output operations, types and generated variables throughout a solver obligation. -/
def touchesLayout (isOutputOp : String → Bool) (tys : List String)
    (ob : ProofObligation Expression) : Bool :=
  -- A component or temporary can acquire an old/SSA prefix or suffix. Its `#`
  -- separator distinguishes it from another layout's private declarations.
  let varPrefix := genName [""]
  -- The layout's concrete declaration rows identify its own operators (the
  -- `isOutputOp` callback).
  let outputName (n : String) := n.contains varPrefix || isOutputOp n
  let nameHit (n : String) := outputName n ||
    (NameMangling.demangleFuncNameAnyPrefix n).any fun (base, args) =>
      outputName base || (args.splitOn NameMangling.monoDelim).any fun token =>
        tys.contains (NameMangling.decName token)
  let tyHit (t : Option LMonoTy) : Bool := t.any (·.mentionsTyCon tys)
  let exprHit (e : Expr) : Bool :=
    (LExpr.Traversal.visitDFS .preorder (fun (n : Expr) => match n with
      | .op _ f ty => [nameHit f.name || tyHit ty]
      | .const _ c => [c.sort.toMonoTy.mentionsTyCon tys || c.dataOps.any fun (name, sort) =>
          nameHit name || sort.toMonoTy.mentionsTyCon tys]
      | .read _ x ty => [nameHit x.name || tyHit ty]
      | .quant _ _ _ ty _ _ => [tyHit ty]
      | .abs _ _ ty _ => [tyHit ty]
      | _ => []) e).any id
  exprHit ob.obligation || ob.assumptions.any fun pc => pc.any fun
    | .assumption _ e _ => exprHit e
    | .varDecl x ty v =>
      nameHit x.name || ty.toMonoType?.any (·.mentionsTyCon tys)
        || (match v with | .det e => exprHit e | .nondet => false)
    | .distinct _ es => es.any exprHit

end -- public section

end Core.Heap.Hosting
