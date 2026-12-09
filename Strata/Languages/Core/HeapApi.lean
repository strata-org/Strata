/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.HeapSignatures
meta import Strata.Languages.Core.HeapSignatures -- the `#guard` below evaluates the signatures
import Strata.DL.Lambda.LExprTraversal
public import StrataDDM.AST
import StrataDDM.SourcedProgram
import Strata.Languages.Core.DDMTransform.Translate
-- the probe `#guard` below evaluates `translateEmbedded`
meta import Strata.Languages.Core.DDMTransform.Translate
import Strata.Languages.Core.NameMangling
import all Strata.DL.Lambda.FactoryProps -- `getLFuncCall_smaller` (termination)
import StrataDDM.Integration.Lean.HashCommands -- shake: keep
import Strata.Languages.Core.DDMTransform.Grammar

/-! # The heap API

An opted-in frontend threads a single `Heap` through its Core procedures. Fields are
named tokens (`const Account.balance : Field int`). `Heap.read` and `Heap.write`
access the token's typed slot at one reference. `Heap.onlyModifies` limits a call's
write footprint. Allocation chooses a fresh non-null reference of the requested tag.

The Core grammar parses the heap vocabulary natively; `HeapSignatures` supplies the
matching typed declarations (`publicApiDecls`). `ConcreteSource` elaborates those
signatures and the client's schema to the datatype and function bodies in
`ConcreteHeap` and `ConcreteHeapSupport`. Core interprets that program directly.
`ConcretePerField` optionally splits its procedure state into separate field tables.

`apiDecls` lists the API's canonical declarations — the public signatures and the two
private allocation witnesses: the source of the operation signatures (`Op.params`), of
the reserved-name inventory, and of the collision check under `elaborate`.
No axiom ships with the API: the vocabulary's documented laws live as
specification in `StrataTest/Transform/HeapModel.lean`, proved there against a small
concrete model. This module also defines the field schema and recognizes heap
expressions.
-/

namespace Core.Heap

public section

open Lambda Imperative Strata

abbrev Expr := Expression.Expr

/-- Location of the expressions the heap API and the heap models build. -/
def heapLoc : ExpressionMetadata := ExprSourceLoc.synthesized "heap"

/-- The metadata of a checked clause the heap API ships (`Heap.new`'s two ensures).
    Coverage accounting and the trace-relation layer identify a check by label and
    metadata, and the per-field split restores the source allocator's metadata onto
    its own allocator's postconditions, so this identity is deliberately stable:
    synthesized from the check's name alone — never empty, and never derived from
    file layout, which shifts with unrelated edits. -/
def apiCheckMd (check : String) : MetaData Expression :=
  #[{ fld := .label "heapApiCheck", value := .msg check }]

/-- The translation of a Core program embedded in the library, and its errors: compile-time guards
    check that each embedded program has none. -/
def translateEmbedded (p : StrataDDM.Program) : Program × Array String :=
  TransM.run Inhabited.default (translateProgram p) (heapApi := true)

/-- The API's declarations, `Heap.new` included: the public signatures and the two
    private allocation witnesses. -/
def apiDecls : List Decl := publicApiDecls ++ privateApiFuncs.map (.func · #[])

/-- The API's operation names (its functions, `Ref.null` included). -/
def apiOpNames : List String := apiDecls.filterMap fun d => match d with
  | .func f _ => some f.name.name
  | _ => none

/-- Private witnesses in the body of `Heap.new`. -/
abbrev freshOpName : String := freshFunc.name.name
abbrev allocateOpName : String := allocateFunc.name.name

def isPrivateAllocOp (n : String) : Bool := n == freshOpName || n == allocateOpName

/-- The API's type names. -/
def apiTypeNames : List String := apiDecls.filterMap fun d => match d with
  | .type t _ => some t.name.name
  | _ => none

/-- Is `q` (a declaration of) `Heap.new`? -/
def isHeapNew (q : Procedure) : Bool := q.header.name == heapNewProc.header.name

/-- Is `d` a declaration of a name the API declares? -/
def isApiDecl (d : Decl) : Bool := apiDecls.any (·.name == d.name)

/-! ## API operations -/

/-- The API's functions that the heap models and the checks inspect. -/
inductive Op where
  | fieldId | read | write | allocated | allocatesExactly | grows | onlyModifies
  | locsNone | locsAt | locsObjs | locsUnallocated | locsUnallocatedAt | locsUnion
  deriving DecidableEq, Repr

/-- `Op` carries only the operations `opApp?` dispatches on. The spellings it
    omits (`Locs.object`, `Locs.mem`, `Locs.subset`, `Ref.null`, `Ref.tag`) are
    deliberately matched by name at their points of use, which need a name test
    rather than the arity-checked argument dispatch `opApp?` provides. -/
private def Op.all : List Op :=
  [.fieldId, .read, .write, .allocated, .allocatesExactly, .grows, .onlyModifies,
   .locsNone, .locsAt, .locsObjs, .locsUnallocated, .locsUnallocatedAt, .locsUnion]

/-- Each operation's canonical spelling. The guard below checks that they are
    functions `apiDecls` declares. -/
def Op.name : Op → String
  | .fieldId => "Field.id" | .read => "Heap.read" | .write => "Heap.write"
  | .allocated => "Heap.allocated" | .allocatesExactly => "Heap.allocatesExactly"
  | .grows => "Heap.grows" | .onlyModifies => "Heap.onlyModifies"
  | .locsNone => "Locs.none" | .locsAt => "Locs.at" | .locsObjs => "Locs.objs"
  | .locsUnallocated => "Locs.unallocated" | .locsUnallocatedAt => "Locs.unallocatedAt"
  | .locsUnion => "Locs.union"

#guard Op.all.all fun o => apiOpNames.contains o.name

/-- One application of every heap row the grammar hosts, through the surface syntax
    the rows define. The guard below translates it: each translation arm must accept
    its application and produce the operation the API declares. -/
private def appliedApiProbe : StrataDDM.SourcedProgram :=
#strata
program Core;

function heapApiProbe(h : Heap, o : Ref, f : Field int, v : int, A : Locs, B : Locs,
    s : Map Ref bool, t : Tag) : bool {
  Heap.allocated(h, o) &&
  Heap.grows(h, Heap.write(h, o, f, v)) &&
  Heap.allocatesExactly(h, h, o) &&
  Heap.onlyModifies(h, h, A) &&
  Heap.read(h, o, f) == v &&
  Ref.tag(o) == t &&
  o == Ref.null &&
  Locs.mem(A, o, Field.id(f)) &&
  Locs.subset(Locs.none(), Locs.union(A, B)) &&
  Locs.at(o, Field.id(f)) == Locs.objs(s, Field.id(f)) &&
  Locs.object(o) == Locs.unallocated(h) &&
  Locs.unallocatedAt(h, Field.id(f)) == B
}
#end

-- Every public operation the grammar rows can spell appears applied in the probe's
-- translation; only the private allocation witnesses, which have no row, are exempt.
#guard
  let (p, errs) := translateEmbedded appliedApiProbe.program
  let ops := p.decls.flatMap fun d => d.ownExprs.flatMap fun e =>
    (Lambda.LExpr.getOps e).map (·.name)
  errs.isEmpty && (apiOpNames.filter (!isPrivateAllocOp ·)).all ops.contains

/-- The parameter types of the function `f` that `ds` declares. -/
def funcParams (ds : List Decl) (f : String) : List LMonoTy :=
  (ds.findSome? fun d => match d with
    | .func g _ => if g.name.name == f then some g.inputs.values else none
    | _ => none).getD []

/-- The parameter types of an operation, as `apiDecls` declares them. -/
def Op.params (op : Op) : List LMonoTy := funcParams apiDecls op.name

/-- `e` applies the API operation `op` to all its arguments. (`Op` carries the
    admission checker's operations; the rewriter in `HeapLowering/Footprint.lean`
    additionally matches the `Locs` set vocabulary by name.) -/
def opApp? (e : Expr) : Option (Op × List Expr) :=
  match getLFuncCall e with
  | (.op _ id _, args) =>
    (Op.all.find? (·.name == id.name)).bind fun op =>
      if args.length == op.params.length then some (op, args) else none
  | _ => none

/-- The arguments `opApp?` finds are smaller than the expression: a recursion over
    them terminates. -/
theorem opApp?_smaller {e : Expr} {op : Op} {args : List Expr}
    (h : opApp? e = some (op, args)) :
    ∀ a ∈ args, a.sizeOf < e.sizeOf := by
  unfold opApp? at h
  split at h
  · rename_i heq
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; exact getLFuncCall_smaller heq
    · cases h
  · cases h

/-! The API's types live in `HeapSignatures` (`heapTy`, `refTy`, `locsTy`,
    `fieldIdTy`, `fieldTyName`). -/

def tyName : LMonoTy → String | .tcons n _ => n | _ => ""
def isHeapTy (t : LMonoTy) : Bool := t == heapTy

/-- The private allocation-table operations shared by the generated heap theory
    (`ConcreteHeapSupport`), the allocator body (`Allocation.chooseFresh`), the
    footprint rewriter, and the test copy of the allocation laws
    (`Allocation.allocationDDM`). -/
abbrev allocAllocated : String := "$__heap.Alloc.allocated"

/-- The allocation table's unallocated mask. -/
@[match_pattern] abbrev allocUnallocated : String := "$__heap.Alloc.unallocated"

abbrev allocGrows : String := "$__heap.Alloc.grows"
abbrev allocAllocatesExactly : String := "$__heap.Alloc.allocatesExactly"
@[match_pattern] abbrev allocUnallocatedAt : String := "$__heap.Alloc.unallocatedAt"
abbrev allocFreshFor : String := "$__heap.Alloc.freshFor"
abbrev allocMark : String := "$__heap.Alloc.mark"

/-- The private allocation component's type name, and the residual row slot's. -/
abbrev allocTyName : String := "$__heapAlloc"
abbrev restTyName : String := "$__heapRest"

/-- The type of the private allocation component of each heap layout
    (`ConcreteHeapSupport.supportSource` declares the production datatype;
    `Allocation.allocationDDM` carries the test copy). -/
def allocTy : LMonoTy := .tcons allocTyName []

/-! ## Closed formulas -/

/-- A leading `∀` binder of a formula: its name, type and trigger, and the free variable
    that stands for it once the formula is opened. -/
structure Binder where
  name : String
  ty : LMonoTy
  trigger : Expr
  var : CoreIdent

/-- The leading `∀` binders of a formula, outermost first, as (name, type, trigger), and the
    rest. -/
private def peelForalls : Expr → List (String × LMonoTy × Expr) × Expr
  | .quant _ .all n (some ty) tr b => let (bs, core) := peelForalls b; ((n, ty, tr) :: bs, core)
  | e => ([], e)

/-- A name a heap model generates: `$__heap` and `parts`, joined by `#`, as
    `NameMangling` builds names. Heap and field components exclude `#` from client parts.
    The allocation and residual components use reserved `$__` names. -/
def genName (parts : List String) : String :=
  NameMangling.monoDelim.intercalate ("$__heap" :: parts)

/-- The name of a declaration a heap model adds: `genName`'s parts, joined by `.` instead.
    `MonomorphizeFunctions` reserves `#` in a declared function's or type's name for its
    copies and rejects a program that uses it there; a variable's name it does not check, so
    the components keep `genName`. A field's name may contain `.`, so the parts of such a name
    are not recoverable in general; the per-field declarations put a distinct literal part
    before the field (`$__heap.read.<f>`, `$__heap.write.<f>`, `$__heap.field.<f>`), so
    declarations of different kinds or fields never share a name. -/
def genDeclName (parts : List String) : String :=
  ".".intercalate ("$__heap" :: parts)

/-- The leading `∀` binders of a formula and the rest, with binder `i` opened as the free
    variable `genName [i]` in the triggers and the rest. -/
def openForalls (e : Expr) : List Binder × Expr :=
  let (bs, core) := peelForalls e
  let var (i : Nat) : CoreIdent := ⟨genName [toString i], ()⟩
  let openAll (depth : Nat) (e : Expr) : Expr := (List.range (depth + 1)).foldl
    (fun e j => LExpr.varOpen (depth - j) (var j, (none : Option LMonoTy)) e) e
  (bs.zipIdx.map fun ((n, ty, tr), i) =>
    { name := n, ty, trigger := if tr matches .bvar _ 0 then tr else openAll i tr, var := var i },
   if bs.isEmpty then core else openAll (bs.length - 1) core)

/-! ## The API's declarations -/

/-- Does `d` mention one of `tys` in a signature or binder type? -/
def mentionsTyAmong (tys : List String) : Decl → Bool
  | .func f _ => (f.output :: f.inputs.values).any (·.mentionsTyCon tys)
  | .ax a _ => (openForalls a.e).1.any (·.ty.mentionsTyCon tys)
  | .proc q _ =>
    (q.header.inputs.values ++ q.header.outputs.values).any
      (·.mentionsTyCon tys)
  | _ => false

/-- The statements of `ss` with the metadata of their commands cleared, at any depth
    (`Block.mapExpr` with the identity on expressions and `clearOne` on commands);
    `Stmt.stripMetaData` clears only the statements' own. -/
private def clearCmdMd (ss : List Statement) : List Statement :=
  Block.mapExpr id clearOne ss
where
  /-- One command with its metadata cleared. -/
  clearOne : Command → Command
    | .cmd (.init v ty e _) => .cmd (.init v ty e #[])
    | .cmd (.set v e _) => .cmd (.set v e #[])
    | .cmd (.assert l b _) => .cmd (.assert l b #[])
    | .cmd (.assume l b _) => .cmd (.assume l b #[])
    | .cmd (.cover l b _) => .cmd (.cover l b #[])
    | .call q tys args _ => .call q tys args #[]

/-- `d` without metadata, type annotations and expression source locations, its spec's
    included: the form in which a program's declaration is compared with a canonical API
    or generated declaration. -/
def normDecl (d : Decl) : Decl :=
  let clear (cs : ListMap CoreLabel Procedure.Check) :=
    cs.map fun (l, c) => (l, { c.eraseTypes with md := #[] })
  match d.stripMetaData.eraseTypes with
  | .proc q md =>
    let q := { q with body := match q.body with
      | .structured ss o => .structured (clearCmdMd ss) o
      | b => b }
    .proc (Procedure.mapExprs eraseLocs
      { q with spec := { q.spec with preconditions := clear q.spec.preconditions,
                                     postconditions := clear q.spec.postconditions } }) md
  | .ax a md => .ax { a with e := eraseLocs a.e } md
  | .lemma l md => .lemma { l with e := eraseLocs l.e } md
  | .func f md => .func { f with body := f.body.map eraseLocs,
                                 axioms := f.axioms.map eraseLocs } md
  | .distinct n es md => .distinct n (es.map fun e => eraseLocs e.eraseTypes) md
  | d => d

/-- Explicit quantifier and lambda domains remain semantic when a checker erases
    inferred annotations to compare a parsed declaration with a type-checked one. -/
def binderDomains (e : Expr) : List (Option LMonoTy) :=
  LExpr.Traversal.visitDFS .preorder (fun n => match n with
    | .quant _ _ _ ty _ _ | .abs _ _ ty _ => [ty]
    | _ => []) e

def matchesApiDecl (expected actual : Decl) : Bool :=
  normDecl expected == normDecl actual &&
    expected.ownExprs.flatMap binderDomains == actual.ownExprs.flatMap binderDomains

/-! ## Expressions -/

def mkCall (f : String) (args : List Expr) : Expr :=
  LExpr.mkApp heapLoc (.op heapLoc ⟨f, ()⟩ none) args

/-- The conjunction of `es`; `true` if there are none. -/
def allOf : List Expr → Expr
  | [] => LExpr.boolConst heapLoc true
  | e :: es => es.foldl (fun a b => LExpr.mkApp heapLoc boolAndOp [a, b]) e

/-- The disjunction of `es`; `false` if there are none. -/
def anyOf : List Expr → Expr
  | [] => LExpr.boolConst heapLoc false
  | e :: es => es.foldl (fun a b => LExpr.mkApp heapLoc boolOrOp [a, b]) e

/-- `Field.id(f)`, the identity of the field constant `f`. -/
def fieldIdOf (f : String) : Expr := mkCall Op.fieldId.name [.op heapLoc ⟨f, ()⟩ none]

/-- The names of the heaps among typed variables. -/
def heapNames (xs : List (CoreIdent × LMonoTy)) : List String :=
  xs.filterMap fun (x, t) => if isHeapTy t then some x.name else none

/-! ## Heap expressions -/

/-- A heap-valued expression: a heap variable, its `old` value, or a write on one. -/
inductive HeapExpr where
  | var (n : String)
  | old (n : String)
  | write (base : HeapExpr) (o : Expr) (f : String) (v : Expr)
  deriving Inhabited

/-- Is the heap expression the variable `v` itself, or writes on `v`? The admission
    checker and the per-field lowering agree through this one definition. -/
def HeapExpr.writesOn (v : String) : HeapExpr → Bool
  | .var n => n == v
  | .old _ => false
  | .write base _ _ _ => writesOn v base

/-- Recognize a heap expression over the heap variables `hs`. -/
def parseHeap (hs : List String) (isField : String → Bool) (e : Expr) : Option HeapExpr :=
  match _h : opApp? e with
  | some (.write, [b, o, .op _ f _, v]) =>
    if isField f.name then (parseHeap hs isField b).map (.write · o f.name v) else none
  | _ => match e with
    | .fvar _ id _ =>
      if hs.contains id.name then some (.var id.name)
      else (hs.find? (CoreIdent.mkOld · == id)).map .old
    | _ => none
termination_by e.sizeOf
decreasing_by exact opApp?_smaller _h b (by simp)

/-! ## Per-program facts -/

structure FieldInfo where
  name : String
  ty : LMonoTy
  deriving Inhabited

/-- A field constant `const C.f : Field T`: monomorphic, so that `T` is one type. A polymorphic
    `function C.f<T>() : Field T` is not a field; a model could not box its values. -/
private def fieldOfDecl? : Decl → Option FieldInfo
  | .func f _ =>
    match f.output with
    | .tcons n [t] =>
      if n == fieldTyName && f.typeArgs.isEmpty && f.inputs.isEmpty && f.body.isNone
          && f.axioms.isEmpty && f.preconditions.isEmpty && !f.isConstr then
        some { name := f.name.name, ty := t }
      else none
    | _ => none
  | _ => none

/-- What a heap model or check needs to know about a program besides the declaration at hand. -/
structure HeapInfo where
  fields : List FieldInfo
  procs : List Procedure
  funcs : List Function
  deriving Inhabited

def HeapInfo.ofDecls (ds : List Decl) : HeapInfo :=
  { fields := ds.filterMap fieldOfDecl?,
    procs := ds.filterMap Decl.getProc?,
    funcs := (ds.filter (!isApiDecl ·)).flatMap fun d => match d with
      | .func f _ => [f] | .recFuncBlock fs _ => fs | _ => [] }

def HeapInfo.isField (i : HeapInfo) (n : String) : Bool := i.fields.any (·.name == n)
def HeapInfo.proc? (i : HeapInfo) (n : String) : Option Procedure :=
  i.procs.find? (·.header.name.name == n)

/-- `e` applies a user function with heap parameters to all its arguments: the
    arguments, each with its parameter's type. -/
def HeapInfo.heapCall? (i : HeapInfo) (e : Expr) : Option (String × List (Expr × LMonoTy)) :=
  match getLFuncCall e with
  | (.op _ fid _, args) =>
    (i.funcs.find? (·.name == fid)).bind fun f =>
      let tys := f.inputs.values
      if tys.any isHeapTy && args.length == tys.length then some (fid.name, args.zip tys) else none
  | _ => none

/-- The heap variables a CFG body declares: every block-level `init` at type `Heap`,
    across all blocks. The flat set recognizes the body's heap uses exactly: a CFG
    local has one type across the body (the CFG type checker's `checkInitTypesAgree`),
    and `heapWellFormed` rule 6 keeps a heap variable's name at type `Heap` in every
    declaration of the procedure. Defensive for admitted clients: rule 9 refuses
    every heap local, CFG ones included, so the consumers (`currentHeapWF`, the
    per-field lowering) see an empty list on programs that pass admission. -/
def cfgHeapLocals (g : DetCFG) : List String :=
  g.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun c => match c with
    | .cmd (.init v ty _ _) => if ty.toMonoType?.any isHeapTy then some v.name else none
    | _ => none

/-- A field's id axiom `Field.id(C.f) == k` (either orientation): the field and `k`. -/
def idAxiom? (info : HeapInfo) : Axiom → Option (String × String)
  | { e := .eq _ a b, .. } =>
    let side := fun (lhs rhs : Expr) => match rhs, opApp? lhs with
      | .op _ k _, some (.fieldId, [.op _ f _]) =>
        if info.isField f.name then some (f.name, k.name) else none
      | _, _ => none
    side a b <|> side b a
  | _ => none

/-- The heap variables in scope after statement `s`, given those in scope before it: a
    declaration of a heap adds its variable. What a nested block declares stays in it, and
    Core rejects a declaration of a name in scope, so no declaration hides a heap. -/
def heapsAfter (hs : List String) : Statement → List String
  | .cmd (.cmd (.init v ty _ _)) => if ty.toMonoType?.any isHeapTy then v.name :: hs else hs
  | _ => hs

end -- public section

end Core.Heap
