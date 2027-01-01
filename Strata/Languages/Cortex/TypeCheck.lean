/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module
public import Strata.Languages.Cortex.Ordering
public import Strata.Languages.Core.Factory
public import Strata.Languages.Cortex.FloatFactory
public import Strata.DL.Lambda.LExprT
public import Strata.Languages.Cortex.Semantics
public import Strata.Languages.Cortex.TimeElab
public import Strata.DL.Lambda.FactorySigCheck

namespace Cortex.TypeCheck

open Lambda
open Imperative (Cmd)

public section

abbrev Ctx := LContext Core.CoreLParams
abbrev Env := TEnv Unit
abbrev Gamma := List (Core.Expression.Ident × LMonoTy)

/-- The form of the program that the checker reads, which fixes how it types references. -/
structure Form where
  /-- The type that every class, every `$Any…` type and every array type erases to: the type the
  checker writes for the relation's `$Composite` (`Sem.eraseMono`). -/
  ref : LMonoTy
  /-- The type of the reference that a command reads: the receiver of a field, an array, the
  object of a type test, a thrown value and the binder of a handler. -/
  handle : LMonoTy
  /-- Whether the context declares `ref` when the program does not. -/
  declareRef : Bool := false
  /-- Whether the context erases the types of the program's datatypes and functions, which
  may mention classes and constrained types. -/
  eraseDecls : Bool := false
  /-- Whether the checker types a free variable annotated `LaurelResolutionErrorPlaceholder` by
  its declaration, ignoring that annotation. The Laurel translation annotates each occurrence of
  the binder of a constrained type with that type. -/
  dropPlaceholderVarTys : Bool := false
  /-- Whether a constraint may read the globals, as the interpreter evaluates a constraint where
  they are defined. -/
  globalsInConstraints : Bool := false

/-- The program as the interpreter evaluates it (`Interp.eraseIRCmd`), and the lowered program of
the routes to Core: every reference type is `$Composite`, and a command reads a reference as a
value of that type. -/
def Form.lowered : Form := { ref := .tcons "$Composite" [], handle := .tcons "$Composite" [] }

/-- Cortex before `LowerCompositesRef`: every reference type erases to `$AnyComposite`, a `$Any…`
type, which the relational semantics reads as `$Composite`, the type `LowerCompositesRef` lowers
it to, and a command reads a reference as a value of that type. The program declares no
such type, and its datatypes and functions may mention classes and constrained types. -/
def Form.source : Form :=
  { ref := .tcons "$AnyComposite" [], handle := .tcons "$AnyComposite" [], declareRef := true,
    eraseDecls := true, dropPlaceholderVarTys := true }

mutual
/-- `t` with every class, `$Any…` type and `$Composite`, the relation's type of objects, read
as `F.ref`. -/
def refsTo (F : Form) (prog : UnorderedProgram) : LMonoTy → LMonoTy
  | .tcons n args =>
    if args.isEmpty && (Sem.isRefName prog n || n == "$Composite") then F.ref
    else .tcons n (refsToList F prog args)
  | t => t

/-- `refsTo` on each type of a list. -/
def refsToList (F : Form) (prog : UnorderedProgram) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => refsTo F prog t :: refsToList F prog ts
end

/-- The type `t` as the checker reads it: as the relation reads it (`Sem.eraseMono`), each
constrained type as its base and each array type through its constrained type
(`Sem.constrainedValueTy`), with the types the relation reads as `$Composite` written `F.ref`. -/
def eraseMono (F : Form) (prog : UnorderedProgram) (t : LMonoTy) : LMonoTy :=
  refsTo F prog (Sem.constrainedValueTy prog.constrained t)

mutual
/-- The type `t` names no constrained type of `cs` and no array type: the relation reads it as
itself (`Sem.constrainedValueTy`). -/
def plainTy (cs : List ConstrainedDecl) : LMonoTy → Bool
  | .tcons n [] => !cs.any (·.name == n)
  | .tcons n (a :: as) => (arrayElem? (.tcons n (a :: as))).isNone && plainTyList cs (a :: as)
  | _ => true

/-- `plainTy` on each type of a list. -/
def plainTyList (cs : List ConstrainedDecl) : List LMonoTy → Bool
  | [] => true
  | t :: ts => plainTy cs t && plainTyList cs ts
end

/-- The chain of constrained types from `n` that `Sem.constrainedBase cs n fuel` follows ends,
within `fuel` steps, at a type that is no constrained type, at an array type, or at a base with
arguments that `plainTy` accepts. -/
def chainOk (cs : List ConstrainedDecl) (n : String) : Nat → Bool
  | 0 => !cs.any (·.name == n)
  | fuel + 1 =>
    match cs.find? (·.name == n) with
    | none => true
    | some c =>
      match c.base with
      | .forAll _ (.tcons b []) => chainOk cs b fuel
      | .forAll _ t => (arrayElem? t).isSome || plainTy cs t

/-- The relation reads the constrained type `c` of `cs` in one step: it is not named
`$Composite`, `$AnyComposite` or with the prefix `Array$` of the constrained types of array types,
and its chain of bases ends, within the 32 steps the relation follows, at a type that is no
constrained type, at an array type, or at a type that names no constrained type and no array
type (`chainOk`). -/
def constrainedDeclOk (cs : List ConstrainedDecl) (c : ConstrainedDecl) : Bool :=
  c.name != "$Composite" && c.name != "$AnyComposite" && !"Array$".isPrefixOf c.name &&
    chainOk cs c.name 32

/-- The relation reads every constrained type of `prog` in one step (`constrainedDeclOk`). -/
def constrainedOk (prog : UnorderedProgram) : Bool :=
  prog.constrained.all (constrainedDeclOk prog.constrained)

mutual
/-- Every operator and binder of `e` has a type annotation, in the receivers, arrays and indices
of the locations it reads too. -/
@[expose] def annotsPresent : Expr → Bool
  | .op _ _ ty => ty.isSome
  | .read _ l _ => annotsPresentLoc l
  | .abs _ _ ty b => ty.isSome && annotsPresent b
  | .quant _ _ _ ty tr b => ty.isSome && annotsPresent tr && annotsPresent b
  | .app _ a b | .eq _ a b => annotsPresent a && annotsPresent b
  | .ite _ c t e => annotsPresent c && annotsPresent t && annotsPresent e
  | _ => true

/-- `annotsPresent` on the receiver, the array and the index of a location. -/
@[expose] def annotsPresentLoc : Location → Bool
  | .var _ => true
  | .field r _ => annotsPresent r
  | .elem a i => annotsPresent a && annotsPresent i
  | .stateAt e _ => annotsPresent e
end

/-- The name of the operator that stands for the read of the field `r` while an expression is
typed. -/
def readOpName (r : FieldRef) : String := s!"$read.{r.owner}.{r.field}"

/-- The declared type `t` has no type variable once the checker reads it (`eraseMono .source`). -/
def closedTy (prog : UnorderedProgram) (t : Core.Expression.Ty) : Bool :=
  match LTy.toMonoType? (t : LTy) with
  | some m => (eraseMono .source prog m).freeVars.isEmpty
  | none => true

/-- Every operator and binder of `e` is annotated (`annotsPresent`), with a type that has no type
variable once the checker reads it (`eraseMono .source`), so that the checker keeps it; no
operator is named with the prefix `$read.` of the operators that stand for field reads
(`readOpName`); two fields that `e` reads have distinct such operators, and each field it reads
is declared at a type that has no type variable once the checker reads it. -/
def annotsGround (prog : UnorderedProgram) (e : Expr) : Bool :=
  annotsPresent e &&
    e.opAnnots.all (fun (o, t) => !"$read.".isPrefixOf o.name &&
      (eraseMono .source prog t).freeVars.isEmpty) &&
    e.binderAnnotations.all (fun t => (eraseMono .source prog t).freeVars.isEmpty) &&
    e.fieldRefs.all fun r => (prog.findField? r).all (closedTy prog ·.ty) &&
      e.fieldRefs.all fun r' => r' == r || readOpName r' != readOpName r

/-- Every expression the checker annotates satisfies `annotsGround`: the constraints and
witnesses of the constrained types, the global initialization, the function bodies, the
contracts, the commands and branch conditions of the bodies, and the loop invariants. -/
def programAnnotsGround (prog : UnorderedProgram) : Bool :=
  let g := annotsGround prog
  prog.constrained.all (fun c => g c.constraint && c.witness.all g) &&
    prog.globalInit.all (fun c => (IRCmd.cmd c).exprs.all g) &&
    prog.functions.all (fun f => f.body.all (g <| LocExpr.ofCore ·)) &&
    prog.procedures.all fun p => p.requires.all (g ·.cond) && p.ensures.all (g ·.cond) &&
      p.body.all fun b => (b.cfg.blocks.all fun (_, blk) => blk.cmds.all (·.exprs.all g) &&
        match blk.transfer with
        | .condGoto c _ _ _ => g c
        | .finish _ | .nondetGoto .. => true) &&
        b.invariants.all fun inv => inv.invariants.all (g ·.2)

def eraseTy (F : Form) (prog : UnorderedProgram) (t : Core.Expression.Ty) : Except String LMonoTy :=
  match LTy.toMonoType? (t : LTy) with
  | some m => .ok (eraseMono F prog m)
  | none => .error s!"polymorphic type {Std.format (t : LTy)} in Cortex"

/-- The function `f` with its input and output types erased. -/
def eraseFunc (F : Form) (prog : UnorderedProgram) (f : LFunc Core.CoreLParams) :
    LFunc Core.CoreLParams :=
  { f with inputs := f.inputs.map fun (x, t) => (x, eraseMono F prog t),
           output := eraseMono F prog f.output }

/-- `C` with the nullary type `n` known, when it is not known already. -/
def addTypeIfAbsent (C : Ctx) (n : String) : Except String Ctx :=
  if C.knownTypes.containsName n then pure C else
  (C.addKnownTypeWithError { name := n, metadata := 0 }
    (Strata.Message.fromString s!"type {n} is already known")).mapError (·.message)

/-- The signature of the state-reading function `f` as the checker reads it: its inputs and its
output at their erased types. A call passes neither the heap nor the globals. -/
def stateFuncSig (F : Form) (prog : UnorderedProgram) (f : StateFunc) : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨f.name, ()⟩ (inputs := f.inputs.map fun (x, t) => (⟨x.name, ()⟩, eraseMono F prog t))
    (output := eraseMono F prog f.output)

def context (F : Form) (prog : UnorderedProgram) : Except String Ctx := do
  let C : Ctx := { LContext.default with functions := Core.Factory, knownTypes := Core.KnownTypes }
  let C := FloatFactory.functions.foldl (init := C) fun C f => C.addFactoryFunction f
  let C ← prog.opaqueTypes.foldlM (init := C) fun C tc =>
    (C.addKnownTypeWithError { name := tc.name, metadata := tc.numargs }
      (Strata.Message.fromString s!"type {tc.name} is already known")).mapError (·.message)
  let C ← prog.composites.foldlM (init := C) fun C c => addTypeIfAbsent C c.name
  -- `declareRef` declares `ref` only when it is a nullary type, as the forms' `ref` types are.
  let C ← match F.declareRef, F.ref with
    | true, .tcons n [] => addTypeIfAbsent C n
    | _, _ => pure C
  let dts := if F.eraseDecls then prog.datatypes.map (mapDatatypeTys (eraseMono F prog))
    else prog.datatypes
  let C ← (← Ordering.checkedDatatypeGroups dts).foldlM (init := C) fun C g =>
    (C.addMutualBlock g).mapError (·.message)
  let C := prog.functions.foldl (init := C) fun C f =>
    C.addFactoryFunction (if F.eraseDecls then eraseFunc F prog f else f)
  for f in prog.stateFunctions do
    if f.name ∈ C.functions then
      throw s!"function {f.name}: a function or an operator of the context has its name"
  return prog.stateFunctions.foldl (init := C) fun C f =>
    C.addFactoryFunction (stateFuncSig F prog f)

def eraseExpr (F : Form) (prog : UnorderedProgram) : Expr → Expr :=
  mapExprMonoTys (eraseMono F prog)

/-- The declared types of the variables of a frame, by name. -/
abbrev Tys := Std.HashMap String LMonoTy

/-- The types of the variables of `Γ`: the first binding of a name in `Γ`, as `List.lookup`. -/
def tysOf (Γ : Gamma) : Tys := Γ.foldr (fun (x, t) m => m.insert x.name t) {}

/-- The type environment of the variables of `Γ`. -/
def envOf (Γ : Gamma) : Env :=
  (TEnv.default.pushEmptyContext).addInNewestContext (T := Core.CoreLParams)
    (Strata.Util.HMap.ofList (Γ.map fun (x, t) => ((x : Core.CoreLParams.Identifier), LTy.forAll [] t)))

/-- `e` without the annotation `LaurelResolutionErrorPlaceholder` of its free variables that
`tys` declares: the Laurel translation gives that type to each occurrence of the binder of a
constrained type, which `tys` types by the constrained type's base. Every other annotation is
kept, so a variable annotated at a type other than its declared one is refused. -/
def dropPlaceholderVarTys (tys : Tys) : Expr → Expr :=
  mapExpr fun
    | .read m (.var x) (some (.tcons "LaurelResolutionErrorPlaceholder" [])) =>
      if tys.contains x.name then some (.read m (.var x) none) else none
    | _ => none

mutual
/-- The free variables of `e` with their type annotations. -/
@[expose] def annotatedVars : Expr → List (Core.Expression.Ident × LMonoTy)
  | .read _ l ty => annotatedVarsLoc ty l
  | .abs _ _ _ b => annotatedVars b
  | .quant _ _ _ _ tr b => annotatedVars tr ++ annotatedVars b
  | .app _ a b | .eq _ a b => annotatedVars a ++ annotatedVars b
  | .ite _ c t e => annotatedVars c ++ annotatedVars t ++ annotatedVars e
  | _ => []

/-- `annotatedVars` of a read of the location `l` annotated `ty`: the variable with `ty`, or the
annotated variables of the receiver, array and index. -/
@[expose] def annotatedVarsLoc (ty : Option LMonoTy) :
    Location → List (Core.Expression.Ident × LMonoTy)
  | .var x => match ty with | some t => [(x, t)] | none => []
  | .field o _ => annotatedVars o
  | .elem a i => annotatedVars a ++ annotatedVars i
  | .stateAt e _ => annotatedVars e
end

/-- Refuses an occurrence of a declared variable annotated at a ground type other than its
declared one: the resolution of `e` would replace the annotation by the declared type. An
annotation with type variables is not compared, since it may be an instance of the declared
type. -/
def checkVarTys (tys : Tys) (e : Expr) : Except String Unit := do
  for (x, t) in annotatedVars e do
    if let some t' := tys[x.name]? then
      unless t == t' || !t.freeVars.isEmpty do
        throw s!"variable {x.name} is declared with the type {Std.format t'} and annotated \
          {Std.format t}"

/-- The operator that stands for the read of a field of type `t`, from the receiver's type. -/
def readOpFunc (F : Form) (r : FieldRef) (t : LMonoTy) : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨readOpName r, ()⟩ (inputs := [(⟨"o", ()⟩, F.handle)]) (output := t)

/-- What an operator of the checker's encoding of reads (`encodeLocs`) stands for: the read of
the field `f` of type `t`, the read of an element of type `t` of an array, or a time binder with
the stamp `s`. -/
inductive ReadOp where
  | field (f : FieldRef) (t : LMonoTy)
  | elem (t : LMonoTy)
  | at (s : StateLabel)
  deriving DecidableEq, Inhabited

/-- The name of the operator that stands for the read of an element of type `t`. -/
def elemOpName (t : LMonoTy) : String := "$read." ++ ("$elem." ++ toString t)

/-- The name of the operator that stands for a time binder with the stamp `s`. -/
def atOpName (s : StateLabel) : String :=
  "$read." ++ match s with
    | .entry => "$at.entry"
    | .current => "$at.current"
    | .custom l => "$at.custom." ++ l

/-- The name of the operator that stands for `o`. -/
def ReadOp.name : ReadOp → String
  | .field f _ => readOpName f
  | .elem t => elemOpName t
  | .at s => atOpName s

/-- The function that the operator of `o` is typed as: a field read and an element read from the
reference that a command reads, at the field's type and at the element's type as the checker
reads it (`eraseMono`); a time binder as the identity, at any type. -/
def ReadOp.func (F : Form) (prog : UnorderedProgram) : ReadOp → LFunc Core.CoreLParams
  | .field f t => readOpFunc F f t
  | .elem t => LFuncG.mk ⟨elemOpName t, ()⟩
      (inputs := [(⟨"o", ()⟩, F.handle), (⟨"i", ()⟩, .int)]) (output := eraseMono F prog t)
  | .at s => LFuncG.mk ⟨atOpName s, ()⟩ (typeArgs := ["a"])
      (inputs := [(⟨"x", ()⟩, .ftvar "a")]) (output := .ftvar "a")

mutual
/-- The annotations of the reads of array elements of `e`, the element types they are read at. -/
@[expose] def elemAnnots : Expr → List LMonoTy
  | .read _ l ty => elemAnnotsLoc ty l
  | .abs _ _ _ b => elemAnnots b
  | .quant _ _ _ _ tr b => elemAnnots tr ++ elemAnnots b
  | .app _ a b | .eq _ a b => elemAnnots a ++ elemAnnots b
  | .ite _ c t e => elemAnnots c ++ elemAnnots t ++ elemAnnots e
  | _ => []

/-- `elemAnnots` of a read of the location `l` annotated `ty`. -/
@[expose] def elemAnnotsLoc (ty : Option LMonoTy) : Location → List LMonoTy
  | .var _ => []
  | .field r _ => elemAnnots r
  | .elem a i => ty.toList ++ elemAnnots a ++ elemAnnots i
  | .stateAt e _ => elemAnnots e
end

mutual
/-- The stamps of the time binders of `e`. -/
@[expose] def stamps : Expr → List StateLabel
  | .read _ l _ => stampsLoc l
  | .abs _ _ _ b => stamps b
  | .quant _ _ _ _ tr b => stamps tr ++ stamps b
  | .app _ a b | .eq _ a b => stamps a ++ stamps b
  | .ite _ c t e => stamps c ++ stamps t ++ stamps e
  | _ => []

/-- `stamps` of a location. -/
@[expose] def stampsLoc : Location → List StateLabel
  | .var _ => []
  | .field r _ => stamps r
  | .elem a i => stamps a ++ stamps i
  | .stateAt e s => s :: stamps e
end

mutual
/-- The expression with each read of a field, of an array element and each time binder replaced
by the application of an operator (`ReadOp.name`) to the receiver, the array and the index, or
the expression under the binder, which a type checker types as a function (`ReadOp.func`). A
read of an element without an annotation is refused. -/
@[expose] def encodeLocs : Expr → Except String Expr
  | .const m c => .ok (.const m c)
  | .op m o ty => .ok (.op m o ty)
  | .bvar m i => .ok (.bvar m i)
  | .read m l ty => encodeLoc m ty l
  | .abs m n ty e => do return .abs m n ty (← encodeLocs e)
  | .quant m k n ty tr e => do return .quant m k n ty (← encodeLocs tr) (← encodeLocs e)
  | .app m f e => do return .app m (← encodeLocs f) (← encodeLocs e)
  | .ite m c t e => do return .ite m (← encodeLocs c) (← encodeLocs t) (← encodeLocs e)
  | .eq m a b => do return .eq m (← encodeLocs a) (← encodeLocs b)

/-- The encoding of the read of a location, annotated `ty`, in an expression with metadata `m`. -/
@[expose] def encodeLoc (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    Location → Except String Expr
  | .var x => .ok (.read m (.var x) ty)
  | .field r f => do return .app m (.op m ⟨readOpName f, ()⟩ none) (← encodeLocs r)
  | .elem a i => match ty with
    | some t => do
      return .app m (.app m (.op m ⟨elemOpName t, ()⟩ none) (← encodeLocs a)) (← encodeLocs i)
    | none => .error "a read of an array element has no element type"
  | .stateAt e s => do return .app m (.op m ⟨atOpName s, ()⟩ none) (← encodeLocs e)
end

/-- The decoding of the application of the operator `o` to the decoded `e`: the read of a field
or a time binder when `tbl` names `o` so. -/
@[expose] def decodeUnary (tbl : String → Option ReadOp) (m m' : Core.ExpressionMetadata)
    (o : Core.CoreIdent) (ty : Option LMonoTy) (e : Expr) : Expr :=
  match tbl o.name with
  | some (.field f t) => .read m (.field e f) (some t)
  | some (.at s) => .read m (.stateAt e s) none
  | _ => .app m (.op m' o ty) e

/-- The expression with each application of an operator that `tbl` names a read decoded to the
read (`encodeLocs` inverted). -/
@[expose] def decodeLocs (tbl : String → Option ReadOp) : Expr → Expr
  | .app m (.op m' o ty) e => decodeUnary tbl m m' o ty (decodeLocs tbl e)
  | .app m (.app m1 (.op m' o ty) a) i =>
    match tbl o.name with
    | some (.elem t) => .read m (.elem (decodeLocs tbl a) (decodeLocs tbl i)) (some t)
    | _ => .app m (decodeUnary tbl m1 m' o ty (decodeLocs tbl a)) (decodeLocs tbl i)
  | .app m f e => .app m (decodeLocs tbl f) (decodeLocs tbl e)
  | .abs m n ty e => .abs m n ty (decodeLocs tbl e)
  | .quant m k n ty tr e => .quant m k n ty (decodeLocs tbl tr) (decodeLocs tbl e)
  | .ite m c t e => .ite m (decodeLocs tbl c) (decodeLocs tbl t) (decodeLocs tbl e)
  | .eq m a b => .eq m (decodeLocs tbl a) (decodeLocs tbl b)
  | e => e

mutual
/-- The checker's annotation `e` of the expression `e₀`, which has the shape of `e₀`, with the
binder annotation of each quantifier of `e₀`: the checker checks a quantifier at
the erased type of its binder, and the output keeps the binder's type, which the semantics reads
(`binderTags`). -/
@[expose] def restoreBinders : Expr → Expr → Expr
  | .read _ l₀ _, .read m l ty => .read m (restoreBindersLoc l₀ l) ty
  | .abs _ _ _ b₀, .abs m n ty b => .abs m n ty (restoreBinders b₀ b)
  | .quant _ _ _ ty₀ tr₀ b₀, .quant m k n ty tr b =>
    .quant m k n (ty₀ <|> ty) (restoreBinders tr₀ tr) (restoreBinders b₀ b)
  | .app _ a₀ b₀, .app m a b => .app m (restoreBinders a₀ a) (restoreBinders b₀ b)
  | .ite _ c₀ t₀ e₀, .ite m c t e =>
    .ite m (restoreBinders c₀ c) (restoreBinders t₀ t) (restoreBinders e₀ e)
  | .eq _ a₀ b₀, .eq m a b => .eq m (restoreBinders a₀ a) (restoreBinders b₀ b)
  | _, e => e

/-- `restoreBinders` on the receiver, array and index of a location and of its annotation. -/
@[expose] def restoreBindersLoc : Location → Location → Location
  | .field o₀ _, .field o f => .field (restoreBinders o₀ o) f
  | .elem a₀ i₀, .elem a i => .elem (restoreBinders a₀ a) (restoreBinders i₀ i)
  | .stateAt e₀ _, .stateAt e s => .stateAt (restoreBinders e₀ e) s
  | _, l => l
end

/-- `e` with its operators annotated by their types, its variables typed by `tys`, at the type
`expected` when it is given. The type environment holds only the variables of `e`, so that the
cost of an annotation does not grow with the frame. Unification binds a type variable of the
first side of a pair first: with `expectedFirst`, the expected type comes first, so that the type
variables of a callee's input type are bound to the caller's types and not the reverse. -/
def annotateIn (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (e : Expr)
    (expected : Option LMonoTy) (expectedFirst : Bool := false) : Except String Expr := do
  let e₀ := e
  let rs := (e.fieldRefs).eraseDups
  let fs ← rs.mapM fun r => do
    match prog.findField? r with
    | some d => return ReadOp.field r (← eraseTy F prog d.ty)
    | none => throw s!"unknown field {r.owner}.{r.field}"
  let tbl := fs ++ (elemAnnots e).eraseDups.map .elem ++ (stamps e).eraseDups.map .at
  unless tbl.all (fun p => tbl.all fun q => p == q || p.name != q.name) do
    throw "two reads of the expression have operators of the same name"
  unless (elemAnnots e).all (fun t => (eraseMono F prog t).freeVars.isEmpty) do
    throw "an array element is read at a type with type variables"
  let C := tbl.foldl (init := C) fun C o => C.addFactoryFunction (o.func F prog)
  let e ← encodeLocs e
  let e := eraseExpr F prog e
  let e := if F.dropPlaceholderVarTys then dropPlaceholderVarTys tys e else e
  if F.dropPlaceholderVarTys then checkVarTys tys e
  let e ← LocExpr.toCore e
  let env := envOf ((Imperative.HasFvars.getFvars (P := Core.Expression) e).filterMap fun x =>
    (tys[x.name]?).map (x, ·))
  let (et, env) ← (LExpr.resolve C env e).mapError fun f => s!"{f}"
  let S ← match expected with
    | some t =>
      let c := if expectedFirst then (t, et.toLMonoTy) else (et.toLMonoTy, t)
      (Constraints.unify [c] env.stateSubstInfo).mapError fun f =>
        s!"expression {Std.format e} has type {Std.format et.toLMonoTy}, expected {Std.format t}: {Std.format f}"
    | none => pure env.stateSubstInfo
  return restoreBinders e₀ (decodeLocs (fun n => tbl.find? (·.name == n))
    (LocExpr.ofCore (LExpr.applySubstT et S.subst).unresolved))

/-- `annotateIn` in the type environment of the variables of `Γ`. -/
def annotate (F : Form) (prog : UnorderedProgram) (C : Ctx) (Γ : Gamma) (e : Expr)
    (expected : Option LMonoTy) : Except String Expr :=
  annotateIn F prog C (tysOf Γ) e expected

/-- `tys` with `x` declared at `t`, refused when `tys` declares `x` at another type. -/
def bindTys (tys : Tys) (x : Core.Expression.Ident) (t : LMonoTy) : Except String Tys :=
  match tys[x.name]? with
  | some t' => if t' == t then .ok tys else
      .error s!"variable {x.name} is declared with the types {Std.format t'} and {Std.format t}"
  | none => .ok (tys.insert x.name t)

def boolTy : LMonoTy := .bool

mutual
/-- `t` with each type variable `a` renamed to `$callee.a`, a name no caller's type variable has, so
that unifying a callee's input type with an argument binds none of the caller's type variables. -/
@[expose] def calleeTyVars : LMonoTy → LMonoTy
  | .ftvar a => .ftvar s!"$callee.{a}"
  | .tcons n args => .tcons n (calleeTyVarsList args)
  | t => t

/-- `calleeTyVars` on each type of a list. -/
@[expose] def calleeTyVarsList : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => calleeTyVars t :: calleeTyVarsList ts
end

def calleeInputs (F : Form) (prog : UnorderedProgram) (n : ProcName) : Except String (Option (List LMonoTy)) :=
  match prog.findProcedure? n with
  | some p => do return some (← p.inputs.mapM fun (_, t) => return calleeTyVars (← eraseTy F prog t))
  | none => return none

def annotateArgs (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys)
    (inTys : Option (List LMonoTy)) (args : List Expr) : Except String (List Expr) :=
  match inTys with
  | some ts =>
    if ts.length == args.length then
      (args.zip ts).mapM fun (a, t) => annotateIn F prog C tys a (some t) (expectedFirst := true)
    else args.mapM fun a => annotateIn F prog C tys a none
  | none => args.mapM fun a => annotateIn F prog C tys a none

/-- Refuses a call of `n` whose target is not declared, or is declared at a ground type other than
the erased type of the callee's output in its position, as Core's typing of a call requires. An
output type with type variables is not compared, since the call may instantiate them. -/
def checkTargets (F : Form) (prog : UnorderedProgram) (tys : Tys) (n : ProcName)
    (lhs : List Core.Expression.Ident) : Except String Unit :=
  match prog.findProcedure? n with
  | none => pure ()
  | some c => do
    for (x, (_, t)) in lhs.zip c.outputs do
      let t ← eraseTy F prog t
      match tys[x.name]? with
      | some t' =>
        unless t' == t || !t.freeVars.isEmpty do
          throw s!"the target {x.name} of the call of {n} is declared with the type \
            {Std.format t'}, the output has the type {Std.format t}"
      | none => throw s!"the target {x.name} of the call of {n} is not declared"

def checkBaseCmd (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) :
    Cmd CortexExpression → Except String (Cmd CortexExpression)
  | .init x ty (.det e) md => do return .init x ty (.det (← annotateIn F prog C tys e (some (← eraseTy F prog ty)))) md
  | .init x ty .nondet md => return .init x ty .nondet md
  | .set (.field o f) (.det e) md => do
    let fty ← match prog.findField? f with
      | some d => pure (some (← eraseTy F prog d.ty))
      | none => pure none
    return .set (.field (← annotateIn F prog C tys o (some F.handle)) f)
      (.det (← annotateIn F prog C tys e fty)) md
  | .set (.stateAt ..) _ _ => throw "an assignment target has a time binder"
  | .set x (.det e) md => do
      return .set x (.det (← annotateIn F prog C tys e (x.toIdent?.bind fun v => tys[v.name]?))) md
  | .set x .nondet md => return .set x .nondet md
  | .assert l e md => do return .assert l (← annotateIn F prog C tys e (some boolTy)) md
  | .check l e md => do return .check l (← annotateIn F prog C tys e (some boolTy)) md
  | .assume l e md => do return .assume l (← annotateIn F prog C tys e (some boolTy)) md
  | .cover l e md => do return .cover l (← annotateIn F prog C tys e (some boolTy)) md

def checkCmd (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) : IRCmd → Except String IRCmd
  | .cmd c => do return .cmd (← checkBaseCmd F prog C tys c)
  | .cast x t e mode md => do return .cast x t (← annotateIn F prog C tys e (tys[x.name]?)) mode md
  | .new x t is md => do
    let is ← is.mapM fun (r, e) => do
      let fty ← match prog.findField? r with
        | some d => pure (some (← eraseTy F prog d.ty))
        | none => pure none
      return (r, ← annotateIn F prog C tys e fty)
    return .new x t is md
  | .instanceOf x o t md => do
    -- A test against a constrained type over a type other than a reference reads a value of
    -- that base type, which `LowerCTE` tests against the constraint.
    let ot := match LTy.toMonoType? (t : LTy) with
      | some m => let e := eraseMono F prog m; if e == F.ref then F.handle else e
      | none => F.handle
    return .instanceOf x (← annotateIn F prog C tys o (some ot)) t md
  | .newArray x t len md => do return .newArray x t (← annotateIn F prog C tys len (some .int)) md
  | .readElem x a i ty md => do
    return .readElem x (← annotateIn F prog C tys a (some F.handle)) (← annotateIn F prog C tys i (some .int)) ty md
  | .writeElem a i v ty md => do
    return .writeElem (← annotateIn F prog C tys a (some F.handle)) (← annotateIn F prog C tys i (some .int))
      (← annotateIn F prog C tys v (some (← eraseTy F prog ty))) ty md
  | .arrayLength x a md => do return .arrayLength x (← annotateIn F prog C tys a (some F.handle)) md
  | .instanceOfComponent x o a md => do
    return .instanceOfComponent x (← annotateIn F prog C tys o (some F.handle)) (← annotateIn F prog C tys a (some F.handle)) md
  | .call lhs n args md => do
    checkTargets F prog tys n lhs
    return .call lhs n (← annotateArgs F prog C tys (← calleeInputs F prog n) args) md
  | .virtualCall lhs owner meth args md => do
    for q in prog.virtualTargets owner meth do checkTargets F prog tys q lhs
    return .virtualCall lhs owner meth (← annotateArgs F prog C tys (← calleeInputs F prog (implName owner meth)) args) md
  | .throw e md => do return .throw (← annotateIn F prog C tys e (some F.handle)) md
  | .snapshot l md => return .snapshot l md

def checkTransfer (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) :
    Imperative.TransferCmd Label CortexExpression → Except String (Imperative.TransferCmd Label CortexExpression)
  | .condGoto e lt lf md => do return .condGoto (← annotateIn F prog C tys e (some boolTy)) lt lf md
  | .finish md => return .finish md
  | .nondetGoto lt lf md => return .nondetGoto lt lf md

/-- The declared types of the variables of `p`: its parameters, the globals, the variables its
body declares and the binders of its handlers, refused when a name has two types. -/
def frameTys (F : Form) (prog : UnorderedProgram) (p : Procedure) : Except String Tys := do
  let acc ← (p.inputs ++ p.outputs ++ prog.globals).foldlM (init := {}) fun acc (x, t) => do
    bindTys acc x (← eraseTy F prog t)
  match p.body with
  | none => return acc
  | some b =>
    let acc ← b.cfg.blocks.foldlM (init := acc) fun acc (_, blk) =>
      blk.cmds.foldlM (init := acc) fun acc c => match c with
        | .cmd (.init x ty _ _) => do bindTys acc x (← eraseTy F prog ty)
        | _ => pure acc
    b.handlers.foldlM (init := acc) fun acc h => bindTys acc h.binder F.handle

def checkProcedure (F : Form) (prog : UnorderedProgram) (C : Ctx) (p : Procedure) : Except String Procedure := do
  let tys ← frameTys F prog p
  let requires ← p.requires.mapM fun pre => do
    return { pre with cond := ← annotateIn F prog C tys pre.cond (some boolTy) }
  -- A postcondition also reads `old x`, the entry value of a parameter or a global `x`.
  let oldTys ← (p.inputs ++ p.outputs ++ prog.globals).foldlM (init := tys) fun acc (x, t) => do
    bindTys acc ⟨(Core.CoreIdent.mkOld x.name).name, ()⟩ (← eraseTy F prog t)
  let ensures ← p.ensures.mapM fun post => do
    return { post with cond := ← annotateIn F prog C oldTys post.cond (some boolTy) }
  let body ← match p.body with
    | none => pure none
    | some b => do
      let blocks ← b.cfg.blocks.mapM fun (l, blk) => do
        let cmds ← blk.cmds.mapM (checkCmd F prog C tys)
        let transfer ← checkTransfer F prog C tys blk.transfer
        return (l, { cmds, transfer : LBlock })
      -- A loop invariant, like a postcondition, may read `old x`.
      let invariants ← b.invariants.mapM fun inv => do
        return { inv with invariants := ← inv.invariants.mapM fun ne => do
          return (ne.1, ← annotateIn F prog C oldTys ne.2 (some boolTy)) }
      pure (some { b with cfg := { b.cfg with blocks }, invariants })
  return { p with requires, ensures, body }

/-- The globals of `prog` with their types, as a constraint reads them when `F` lets it
(`Form.globalsInConstraints`). -/
def constraintGlobals (F : Form) (prog : UnorderedProgram) : Gamma :=
  if F.globalsInConstraints then
    prog.globals.filterMap fun (x, t) => (LTy.toMonoType? (t : LTy)).map fun m => (x, eraseMono F prog m)
  else []

def checkConstrained (F : Form) (prog : UnorderedProgram) (C : Ctx) (c : ConstrainedDecl)
    (globals : Gamma := []) : Except String ConstrainedDecl := do
  let base ← eraseTy F prog c.base
  let Γ := (c.binder, base) :: globals
  let constraint ← annotate F prog C Γ c.constraint (some boolTy)
  let witness ← c.witness.mapM fun w => annotate F prog C [] w (some base)
  return { c with constraint, witness }

/-- Every type the checker declares a variable at has no type variable once it reads it: the
globals, the parameters and the declared variables of the procedures, the bases of the
constrained types and the inputs of the functions. -/
def frameTysClosed (prog : UnorderedProgram) : Bool :=
  prog.globals.all (closedTy prog ·.2) &&
    prog.constrained.all (closedTy prog ·.base) &&
    prog.functions.all (fun f => f.inputs.values.all fun t =>
      (eraseMono .source prog t).freeVars.isEmpty) &&
    prog.procedures.all fun p => (p.inputs ++ p.outputs).all (closedTy prog ·.2) &&
      p.body.all fun b => b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
        | .cmd (.init _ ty _ _) => closedTy prog ty
        | _ => true

mutual
/-- The constants of `e`, in the receivers, arrays and indices of the locations it reads too. -/
@[expose] def constsOf : Expr → List LConst
  | .const _ c => [c]
  | .read _ l _ => constsOfLoc l
  | .abs _ _ _ b => constsOf b
  | .quant _ _ _ _ tr b => constsOf tr ++ constsOf b
  | .app _ a b | .eq _ a b => constsOf a ++ constsOf b
  | .ite _ c t e => constsOf c ++ constsOf t ++ constsOf e
  | _ => []

/-- `constsOf` on the receiver, the array and the index of a location. -/
@[expose] def constsOfLoc : Location → List LConst
  | .var _ => []
  | .field r _ => constsOf r
  | .elem a i => constsOf a ++ constsOf i
  | .stateAt e _ => constsOf e
end

/-- Every constant of `e` keeps its sorts when the checker reads its types (`eraseMono .source`),
as the relation reads constants unchanged. -/
def constSortsFixed (prog : UnorderedProgram) (e : Expr) : Bool :=
  (constsOf e).all fun c => decide (mapConstSorts (mapSort (eraseMono .source prog)) c = c)

/-- Every expression the checker annotates (as `programAnnotsGround` lists them) satisfies
`constSortsFixed`. -/
def programConstSortsFixed (prog : UnorderedProgram) : Bool :=
  let g := constSortsFixed prog
  prog.constrained.all (fun c => g c.constraint && c.witness.all g) &&
    prog.globalInit.all (fun c => (IRCmd.cmd c).exprs.all g) &&
    prog.functions.all (fun f => f.body.all (g <| LocExpr.ofCore ·)) &&
    prog.procedures.all fun p => p.requires.all (g ·.cond) && p.ensures.all (g ·.cond) &&
      p.body.all fun b => (b.cfg.blocks.all fun (_, blk) => blk.cmds.all (·.exprs.all g) &&
        match blk.transfer with
        | .condGoto c _ _ _ => g c
        | .finish _ | .nondetGoto .. => true) &&
        b.invariants.all fun inv => inv.invariants.all (g ·.2)

/-- The checker's inputs are well formed: its frame types are closed (`frameTysClosed`), its
constants keep their sorts (`programConstSortsFixed`) and the functions of its context have
well-formed signatures (`FactoryG.sigWFb`). -/
def inputsOk (prog : UnorderedProgram) : Bool :=
  frameTysClosed prog && programConstSortsFixed prog && match context .source prog with
    | .ok C => C.functions.sigWFb
    | .error _ => true

/-! ## Time binders and calls of state-reading functions -/

mutual
/-- The reads of `e` at the ambient stamp `s`, each with the stamp it is bound to: the variables
it reads, the heap variable of each read of a field or an element and of each call of a
state-reading function of `prog`, and the globals each such call reads. -/
def stampedReads (prog : UnorderedProgram) : Expr → StateLabel →
    List (StateLabel × Core.CoreIdent)
  | .const _ _, _ | .bvar _ _, _ => []
  | .op _ o _, s => match prog.findStateFunc? o.name with
    | some f => (heapIdent :: f.globals.map (·.1)).map (s, ·)
    | none => []
  | .read _ l _, s => stampedReadsLoc prog l s
  | .abs _ _ _ e, s => stampedReads prog e s
  | .quant _ _ _ ty a b, s =>
    stampedReads prog a s ++ (prog.sfReads (.binder ty)).map (s, ·) ++ stampedReads prog b s
  | .app _ a b, s | .eq _ a b, s => stampedReads prog a s ++ stampedReads prog b s
  | .ite _ c t e, s => stampedReads prog c s ++ stampedReads prog t s ++ stampedReads prog e s
/-- `stampedReads` of the read of a location. -/
def stampedReadsLoc (prog : UnorderedProgram) : Location → StateLabel →
    List (StateLabel × Core.CoreIdent)
  | .var x, s => [(s, x)]
  | .field r _, s => (s, heapIdent) :: stampedReads prog r s
  | .elem a i, s => (s, heapIdent) :: (stampedReads prog a s ++ stampedReads prog i s)
  | .stateAt e t, _ => stampedReads prog e t
end

mutual
/-- The calls of state-reading functions of `prog` in `e`, applied to `n` more arguments, are
applied to as many arguments as the function has inputs, and `e` names no Core function
`f$heap` of a state-reading function `f`. -/
def callsOk (prog : UnorderedProgram) : Expr → Nat → Bool
  | .op _ o _, n => match prog.findStateFunc? o.name with
    | some f => n == f.inputs.length
    | none => !prog.stateFunctions.any (·.heapName == o.name)
  | .app _ f a, n => callsOk prog f (n + 1) && callsOk prog a 0
  | .const _ _, _ | .bvar _ _, _ => true
  | .read _ l _, _ => callsOkLoc prog l
  | .abs _ _ _ e, _ => callsOk prog e 0
  | .quant _ _ _ _ a b, _ | .eq _ a b, _ => callsOk prog a 0 && callsOk prog b 0
  | .ite _ c t e, _ => callsOk prog c 0 && callsOk prog t 0 && callsOk prog e 0
/-- `callsOk` of the expressions of a location. -/
def callsOkLoc (prog : UnorderedProgram) : Location → Bool
  | .var _ => true
  | .field r _ => callsOk prog r 0
  | .elem a i => callsOk prog a 0 && callsOk prog i 0
  | .stateAt e _ => callsOk prog e 0
end

/-! ## Typing through the elaboration -/

/-- The form of the elaborated terms (`Sem.LocExpr.elabC`): every reference type is `$Composite`,
as the relation reads it (`Sem.eraseMono`), and the declarations are erased. -/
def Form.elab : Form :=
  { ref := Sem.compositeTy, handle := Sem.compositeTy, eraseDecls := true }

/-- An opaque function of the context of the elaborated terms. -/
def elabFunc (n : String) (typeArgs : List String) (inputs : List LMonoTy) (output : LMonoTy) :
    LFunc Core.CoreLParams :=
  LFuncG.mk ⟨n, ()⟩ (typeArgs := typeArgs)
    (inputs := inputs.zipIdx.map fun (t, i) => (⟨s!"$a{i}", ()⟩, t)) (output := output)

/-- The context of the elaborated terms of `prog`: its context in the form `Form.elab`, with the
types `$Composite` (declared before the datatypes, unless one of them is `$Composite`),
`Heap`, `Tag` and `Field` when it lacks them, the datatype `$Stamp` of the stamps
(`Sem.stampDatatype`, whose constructors are the operators of the stamp literals), `Heap.read`, the operators of the guard of a quantifier over objects
(`Sem.guardObj`: `Heap.allocated`, `Composite.tag` and the tags of the classes and
of the array types `Sem.arrayTys`), and for each state-reading function `f` the Core function
`f$heap` at its type `StateFunc.heapFnTy`, refused when a function of the context already has
that name. -/
def elabContext (prog : UnorderedProgram) : Except String Ctx := do
  let C ← context { Form.elab with
    declareRef := !prog.datatypes.any (·.name == "$Composite") } prog
  let C ← ["$Composite", "Heap", "Tag"].foldlM addTypeIfAbsent C
  let C ← (C.addMutualBlock [Sem.stampDatatype]).mapError (·.message)
  let C ← if C.knownTypes.containsName "Field" then pure C else
    (C.addKnownTypeWithError { name := "Field", metadata := 1 }
      (Strata.Message.fromString "type Field is already known")).mapError (·.message)
  if let some f := prog.stateFunctions.find? (fun f => f.heapName ∈ C.functions) then
    throw s!"function {f.name}: a function of the context of the elaborations has the name \
      {f.heapName}"
  let T : LMonoTy := .ftvar "T"
  let tags := (prog.composites.map (s!"{·.name}$Tag") ++
    (Sem.arrayTys prog).filterMap fun a => (arrayElem? a).map Sem.arrayTagName).eraseDups
  let fs := [elabFunc "Heap.read" ["T"] [Sem.heapTy, Sem.compositeTy, Sem.fieldTy T] T,
    elabFunc "Heap.allocated" [] [Sem.heapTy, Sem.compositeTy] .bool,
    elabFunc "Composite.tag" [] [Sem.compositeTy] Sem.tagTy] ++
    tags.map (elabFunc · [] [] Sem.tagTy) ++
    prog.stateFunctions.map fun f =>
      elabFunc f.heapName [] ((f.formals prog).map (·.2)) (Sem.eraseMono prog f.output)
  return fs.foldl (init := C) fun C f => C.addFactoryFunction f

/-- The elaborated term `t` as the checker types it: every free variable unannotated, since the
type environment types it. -/
def elabTerm : Sem.CExpr → Sem.CExpr
  | .read m x _ => .read m x none
  | .app m f a => .app m (elabTerm f) (elabTerm a)
  | .abs m n ty b => .abs m n ty (elabTerm b)
  | .quant m k n ty tr b => .quant m k n ty (elabTerm tr) (elabTerm b)
  | .ite m c t e => .ite m (elabTerm c) (elabTerm t) (elabTerm e)
  | .eq m a b => .eq m (elabTerm a) (elabTerm b)
  | e => e

/-- Whether a node of a typed elaborated term has a type that mentions `$Stamp`, other than an
operator, a free variable and a stamp literal: a node of type `T A` or `M A` that is not a read
of the state, so a time binder. -/
def stampTyped : LExprTM Core.CoreLParams → Bool
  | .const .. | .op .. | .read .. => false
  | .bvar m _ => m.type.getTyConstructors.contains Sem.stampTy
  | .app m f a => (!(f matches .op _ ⟨"$stamp.label", _⟩ _) &&
      m.type.getTyConstructors.contains Sem.stampTy) || stampTyped f || stampTyped a
  | .abs m _ _ b => m.type.getTyConstructors.contains Sem.stampTy || stampTyped b
  | .quant _ _ _ _ tr b => stampTyped tr || stampTyped b
  | .ite m c t e => m.type.getTyConstructors.contains Sem.stampTy || stampTyped c ||
      stampTyped t || stampTyped e
  | .eq _ a b => stampTyped a || stampTyped b

/-- The type of the elaborated term `t` of the expression `e` of `prog` by Lambda's type checker,
in the context `C` (`elabContext`) with the field constants that `e` and the constraints of
`prog` read, which the ranges of the quantifiers of `e` read (`Sem.quantRange`), the element fields
`e` reads, the variables of `tys` at `T A` and the heap at `T Heap`; or the message of its
refusal. -/
def typeElab (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (e : Expr) (t : Sem.CExpr) :
    Except String (LExprTM Core.CoreLParams) := do
  let fs := (e.fieldRefs ++ prog.constrained.flatMap (·.constraint.fieldRefs)).eraseDups.filterMap
    fun r => (prog.findField? r).map fun d =>
    elabFunc (Sem.fieldConstName r) [] [] (Sem.fieldTy (Sem.fieldMonoTy prog d))
  let es := (elemAnnots e).eraseDups.map fun t =>
    let t := Sem.eraseMono prog t
    elabFunc (Sem.elemsName t) [] [] (Sem.fieldTy (Sem.elemMapTy t))
  let C := (fs ++ es).foldl (init := C) fun C f => C.addFactoryFunction f
  let t := elabTerm t
  let env := envOf ((heapIdent, Sem.hatTy Sem.heapTy) ::
    (Imperative.HasFvars.getFvars (P := Core.Expression) t).filterMap fun x =>
      (tys[x.name]?).map fun ty => (x, Sem.hatTy ty))
  return (← (LExpr.resolve C env t).mapError fun f => s!"{f}").1

/-- The type `M Bool` of the elaborated checks. -/
def mBoolTy : LMonoTy := .arrow (Sem.hatTy Sem.heapTy) (Sem.hatTy .bool)

/-- The label of the snapshot a command takes, if it takes one. -/
def snapLabel? : IRCmd → Option String
  | .snapshot l _ => some l
  | _ => none

/-- What holds at a point of a body on every path that reaches it: the variables declared, and
for each label that a snapshot took, the variables declared when it took the last one. -/
structure TimeFacts where
  decl : List String
  snaps : List (String × List String)
  deriving BEq, Inhabited

/-- The facts that hold on two paths: the declared names that both have, and the labels that
both have, each with the names that both its lists have; names and labels in `a`'s order.
Each list of `b` is put in a hash set first, so a meet takes time linear in the lengths of the
lists (expected), not their product; `TimeFacts.meet_eq` (in `TypeCheckProps`) states the
meet by list membership. -/
def TimeFacts.meet (a b : TimeFacts) : TimeFacts :=
  let keep (vs ws : List String) : List String :=
    let s := Std.HashSet.ofList ws
    vs.filter s.contains
  { decl := keep a.decl b.decl,
    snaps := a.snaps.filterMap fun (l, vs) =>
      (b.snaps.lookup l).map fun ws => (l, keep vs ws) }

/-- The facts after the command `c`. -/
def TimeFacts.step (st : TimeFacts) (c : IRCmd) : TimeFacts :=
  match c, snapLabel? c with
  | .cmd (.init x _ _ _), _ => { st with decl := x.name :: st.decl }
  | _, some l => { st with snaps := (l, st.decl) :: st.snaps.filter (·.1 != l) }
  | _, none => st

/-- The facts at the entry of the blocks of `b` (`none` for a block no path reaches), from the
facts `init` at the entry of its CFG, by `fuel` rounds over its blocks, or `none` when they do
not settle. A handler's target holds the facts at the entry of each block it covers. -/
def blockFacts (b : Body) (init : TimeFacts) : Nat →
    List (Label × Option TimeFacts) → Option (List (Label × Option TimeFacts))
  | 0, _ => none
  | fuel + 1, ins =>
    let join (ins : List (Label × Option TimeFacts)) (l : Label) (st : TimeFacts) :=
      ins.map fun (l', o) => if l' == l then (l', some (o.elim st (·.meet st))) else (l', o)
    let ins' := b.cfg.blocks.foldl (init := ins) fun ins (l, blk) =>
      match (ins.lookup l).join with
      | none => ins
      | some st =>
        let out := blk.cmds.foldl TimeFacts.step st
        let ins := match blk.transfer with
          | .goto _ lt lf _ => join (join ins lt out) lf out
          | .finish _ => ins
        b.handlers.foldl (init := ins) fun ins h =>
          if h.covered.contains l then join ins h.target st else ins
    if ins' == ins then some ins else blockFacts b init fuel ins'

/-- The refusal of a read bound to a stamp it cannot read at a point with the facts `st`:
`entry` reads only the variables of `ent` (the inputs, the globals and the heap), and a custom
label `l` only the heap and the variables declared when the last snapshot labeled `l` on
every path was taken, for a label without `$`, which the name of a read at a label (`labelIdent`)
separates from the variable's name. -/
def stampRefusal? (ent : List String) (st : TimeFacts) :
    StateLabel × Core.CoreIdent → Option String
  | (.current, _) => none
  | (.entry, x) => if x.name ∈ ent then none else
    some s!"{x.name} is read at entry but has no entry value (a local, or an output that is \
      not an input)"
  | (.custom l, x) => if l.contains '$' then
      some s!"the label {l} is read, and it has the character $" else match st.snaps.lookup l with
    | none => some s!"the label {l} is read where no snapshot labeled {l} is taken on every path"
    | some vs => if x.name == heapIdent.name || x.name ∈ vs then none else
      some s!"{x.name} is read at {l} but is declared after the snapshot labeled {l}"

/-- The refusal of the check `e` of the procedure `p` at a point with the facts `st`
(`stampRefusal?` on the reads of its named normal form, `annotReads`), or of a call in `e`
(`callsOk`), with the position `pos`. -/
def checkRefusal? (prog : UnorderedProgram) (ent : List String) (st : TimeFacts) (pos : String)
    (e : Expr) : Option String :=
  if !callsOk prog e 0 then some s!"{pos}: a call of a state-reading function has the wrong \
    number of arguments, or names its function f$heap"
  else ((annotReads prog e).findSome? (stampRefusal? ent st)).map (s!"{pos}: " ++ ·)

/-- The name of the kind of a command, for messages. -/
def cmdKindName : IRCmd → String
  | .cmd (.init x ..) => s!"the initialization of {x.name}"
  | .cmd (.set ..) => "an assignment"
  -- A frontend's `assert` reaches Cortex as a `check` (`Wire.Cmd.toCortex`), so a check is named
  -- as the source writes it.
  | .cmd (.assert l ..) | .cmd (.check l ..) => s!"assert {l}"
  | .cmd (.assume l ..) => s!"assume {l}"
  | .cmd (.cover l ..) => s!"cover {l}"
  | .cast x .. => s!"the cast to {x.name}"
  | .new x .. => s!"the initializers of new {x.name}"
  | .call _ n .. => s!"the arguments of the call of {n}"
  | .virtualCall _ o m .. => s!"the arguments of the call of {o}.{m}"
  | _ => "a command"

/-- The check `e` of a command, if the command is a check. -/
def checkOf? : IRCmd → Option Expr
  | .cmd (.assert _ e _) | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) =>
    some e
  | _ => none

/-- The refusal of a body of the procedure `p` of `prog`: a read in a check or a loop invariant
of a reachable block of a stamp it cannot read there (`stampRefusal?`, from the facts at the
entry of the CFG `init`), a wrong call of a state-reading function, two snapshots with one label,
or a snapshot labeled `entry` or `current`. A block that no path reaches holds
every fact, so its reads are not refused. -/
def bodyRefusal? (prog : UnorderedProgram) (p : Procedure) (ent : List String) (init : TimeFacts)
    (b : Body) : Option String :=
  let at_ (l : Label) := s!"procedure {p.name}, block {l}"
  let labels := b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap snapLabel?
  let nNames := 1 + init.decl.length + (b.cfg.blocks.map (·.2.cmds.length)).sum
  let fuel := (b.cfg.blocks.length + 1) * (nNames + 1) * (labels.length + 1) + 1
  let ins0 := b.cfg.blocks.map fun (l, _) => (l, if l == b.cfg.entry then some init else none)
  if labels.any (fun l => l == "entry" || l == "current") then
    some s!"procedure {p.name}: a snapshot is labeled entry or current"
  else if labels.eraseDups.length != labels.length then
    some s!"procedure {p.name}: two snapshots have the same label"
  else match blockFacts b init fuel ins0 with
  | none => some s!"procedure {p.name}: the facts about snapshots do not settle"
  | some ins =>
    let callRef (pos : String) (e : Expr) : Option String :=
      if callsOk prog e 0 then none
      else some s!"{pos}: a call of a state-reading function has the wrong number of arguments, \
        or names its function f$heap"
    let checkAt (st : Option TimeFacts) (pos : String) (e : Expr) : Option String :=
      match st with
      | some st => checkRefusal? prog ent st pos e
      | none => callRef pos e
    let blockRef := b.cfg.blocks.findSome? fun (l, blk) =>
      let init := ((ins.lookup l).join, (none : Option String))
      let r := blk.cmds.foldl (init := init) fun (st, r) c =>
        let r := r <|> match checkOf? c with
          | some e => checkAt st s!"{at_ l}, {cmdKindName c}" e
          | none => c.exprs.findSome? (callRef s!"{at_ l}, {cmdKindName c}")
        (st.map (·.step c), r)
      r.2 <|> blk.transfer.guards.findSome? fun e =>
        if !callsOk prog e 0 then
          some s!"{at_ l}: the condition of the jump has a wrong call of a state-reading function"
        else none
    blockRef <|> b.invariants.findSome? fun inv => inv.invariants.findSome? fun (n, e) =>
      checkAt (ins.lookup inv.header).join s!"{at_ inv.header}, invariant {n}" e

/-- The expressions of the procedure `p`: its pre- and postconditions, and the expressions of
the commands, the conditions of the jumps and the loop invariants of its body. -/
def procExprs (p : Procedure) : List Expr :=
  p.requires.map (·.cond) ++ p.ensures.map (·.cond) ++ match p.body with
  | none => []
  | some b => b.cfg.blocks.flatMap (fun (_, blk) =>
      blk.cmds.flatMap (·.exprs) ++ blk.transfer.guards) ++
    b.invariants.flatMap fun inv => inv.invariants.map (·.2)

/-- The refusal of a binder of `prog` whose type erases to `$Stamp` (`Sem.LocExpr.noStampBinder`,
the premise under which the named normal form is the erasure), with the position of its
expression. -/
def stampBinderRefusal? (prog : UnorderedProgram) : Option String :=
  let ok := Sem.LocExpr.noStampBinder prog
  let msg (pos : String) := s!"{pos}: a binder has the type $Stamp of time stamps"
  (prog.stateFunctions.find? (!ok ·.body)).map (msg s!"function {·.name}") <|>
  (prog.constrained.find? fun c => !(ok c.constraint && c.witness.all ok)).map
    (msg s!"constrained type {·.name}") <|>
  (if prog.globalInit.all fun c => (IRCmd.cmd c).exprs.all ok then none
    else some (msg "a global initialization")) <|>
  (prog.procedures.find? fun p => !(procExprs p).all ok).map (msg s!"procedure {·.name}")

/-- The refusal of a read or a call that `prog` cannot read: a read bound to `entry` of a variable
without an entry value; a custom label in a pre- or postcondition, or one not taken by a
snapshot before the read on every path (`bodyRefusal?`), checked on the named normal form of the
elaboration (`annotReads`); a binder whose type erases to `$Stamp` (`stampBinderRefusal?`); a
call of a state-reading function with the wrong number of arguments; and two functions with one
name among the functions, the state-reading functions and their Core functions `f$heap`, a
global a state-reading function reads that is no global of `prog`, and a body of a state-reading
function that reads a variable other than its inputs and globals. -/
def timeBindCheck (prog : UnorderedProgram) : Except String Unit := do
  let names := prog.functions.map (·.name.name) ++ prog.stateFunctions.map (·.name) ++
    prog.stateFunctions.map (·.heapName)
  unless names.eraseDups.length == names.length do
    throw "two functions have the same name (a function, a state-reading function or its f$heap)"
  let gs := prog.globals.map (·.1.name)
  for f in prog.stateFunctions do
    unless f.globals.all (fun (g, t) => prog.globals.any fun (g', t') =>
        g'.name == g.name && LTy.toMonoType? (t' : LTy) == some t) do
      throw s!"function {f.name}: a global it reads is not a global of the program at its type"
    unless callsOk prog f.body 0 do
      throw s!"function {f.name}: a call of a state-reading function has the wrong number of \
        arguments, or names its function f$heap"
    let vs := heapIdent.name :: (f.inputs ++ f.globals).map (·.1.name)
    unless (stampedReads prog f.body .current).all (·.2.name ∈ vs) do
      throw s!"function {f.name}: the body reads a variable that is not an input or a global \
        it declares"
  for c in prog.constrained do
    unless callsOk prog c.constraint 0 && c.witness.all (callsOk prog · 0) do
      throw s!"constrained type {c.name}: a wrong call of a state-reading function"
  for c in prog.globalInit do
    unless (IRCmd.cmd c).exprs.all (callsOk prog · 0) do
      throw "a global initialization has a time binder or a wrong call of a state-reading function"
  if let some r := stampBinderRefusal? prog then throw r
  for p in prog.procedures do
    let ent := heapIdent.name :: p.inputs.map (·.1.name) ++ gs
    for pre in p.requires do
      unless callsOk prog pre.cond 0 do
        throw s!"procedure {p.name}: a precondition has a wrong call of a state-reading function"
    for post in p.ensures do
      let pos := s!"procedure {p.name}, postcondition {post.label}"
      let custom := (annotReads prog post.cond).findSome? fun
        | (.custom l, _) => some l
        | _ => none
      if let some l := custom then
        throw s!"{pos}: reads the label {l}, which only a check in a body can read"
      if let some r := checkRefusal? prog ent { decl := [], snaps := [] } pos post.cond then
        throw r
    if let some b := p.body then
      let init : TimeFacts := { decl := (p.inputs ++ p.outputs).map (·.1.name) ++ gs, snaps := [] }
      if let some r := bodyRefusal? prog p ent init b then throw r

/-- The check of the computation `e` at the position `pos` through its elaboration
(`Sem.LocExpr.elabPure`, typed by `typeElab`): a computation has no `T` or `M` type, so no time
binder, refused with `msg`. -/
def compCheck (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (pos msg : String) (e : Expr) :
    Except String Unit := do
  let et ← (typeElab prog C tys e (Sem.LocExpr.elabPure prog e)).mapError
    fun f => s!"{pos}: the elaboration does not type: {f}"
  if stampTyped et then throw msg

/-- The check of the check `e` at the position `pos` through its elaboration
(`Sem.LocExpr.elabM`, typed by `typeElab`): a check has the type `M Bool`. -/
def annotCheck (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (pos : String) (e : Expr) :
    Except String Unit := do
  let et ← (typeElab prog C tys e (Sem.LocExpr.elabM prog (fun _ => true) e)).mapError
    fun f => s!"{pos}: the elaboration does not type: {f}"
  let S := (TEnv.default : Env).stateSubstInfo
  if (Constraints.unify [(et.toLMonoTy, mBoolTy)] S).isOk then pure ()
  else throw s!"{pos}: the check does not have the type M Bool"

/-- The typing of the expressions of `prog` through their elaboration: a computation (the
body of a state-reading function, a constraint or a witness of a constrained type, a global
initialization, a precondition, the expressions of a command other than a check and the
condition of a jump) has no `T` or `M` type (`compCheck`), so no time binder; a check (a
postcondition, an `assert`, an `assume`, a `cover` and a loop invariant) has the type `M Bool`
(`annotCheck`). The functions of the context of the elaborations must have well-formed
signatures (`FactoryG.sigWFb`), the erased type of each field must have no type variable, and so
must the type `StateFunc.heapFnTy` of each state-reading function and the erased type of each
global it reads. -/
def timeTypeCheck (prog : UnorderedProgram) : Except String Unit := do
  let C ← elabContext prog
  (if C.functions.sigWFb then pure () else
    throw "a function of the context of the elaborations has an ill-formed signature" :
    Except String Unit)
  (match (prog.composites.flatMap fun c => c.fields.map (c.name, ·)).find?
      (fun p => !(Sem.fieldMonoTy prog p.2).freeVars.isEmpty) with
    | some (c, d) => throw s!"the type of the field {c}.{d.name} has a type variable"
    | none => pure () : Except String Unit)
  (match prog.stateFunctions.find? (fun f => !(f.heapFnTy prog).freeVars.isEmpty ||
      f.globals.any fun g => !(Sem.eraseMono prog g.2).freeVars.isEmpty) with
    | some f => throw s!"the type of the function {f.heapName} or of a global it reads has a type \
        variable"
    | none => pure () : Except String Unit)
  let F := Form.elab
  for f in prog.stateFunctions do
    let tys ← (f.inputs ++ f.globals).foldlM (init := ({} : Tys)) fun acc (x, t) =>
      bindTys acc ⟨x.name, ()⟩ (eraseMono F prog t)
    compCheck prog C tys s!"function {f.name}" s!"function {f.name}: the body has a time binder"
      f.body
  for c in prog.constrained do
    let pos := s!"constrained type {c.name}"
    let msg := s!"{pos}: the constraint or the witness has a time binder"
    compCheck prog C (tysOf [(c.binder, ← eraseTy F prog c.base)]) pos msg c.constraint
    for w in c.witness do compCheck prog C {} pos msg w
  let tysG ← prog.globals.foldlM (init := ({} : Tys)) fun acc (x, t) => do
    bindTys acc x (← eraseTy F prog t)
  for c in prog.globalInit do
    for e in (IRCmd.cmd c).exprs do
      compCheck prog C tysG "a global initialization"
        "a global initialization has a time binder or a wrong call of a state-reading function" e
  for p in prog.procedures do
    let tys ← frameTys F prog p
    for pre in p.requires do
      compCheck prog C tys s!"procedure {p.name}"
        s!"procedure {p.name}: a precondition has a time binder" pre.cond
    let oldTys ← (p.inputs ++ p.outputs ++ prog.globals).foldlM (init := tys) fun acc (x, t) => do
      bindTys acc ⟨(Core.CoreIdent.mkOld x.name).name, ()⟩ (← eraseTy F prog t)
    for post in p.ensures do
      annotCheck prog C oldTys s!"procedure {p.name}, postcondition {post.label}" post.cond
    if let some b := p.body then
      let at_ (l : Label) := s!"procedure {p.name}, block {l}"
      for (l, blk) in b.cfg.blocks do
        for c in blk.cmds do
          let pos := s!"{at_ l}, {cmdKindName c}"
          match checkOf? c with
          | some e => annotCheck prog C tys pos e
          | none => for e in c.exprs do
              compCheck prog C tys pos s!"{pos}: a computation has a time binder" e
        for e in blk.transfer.guards do
          compCheck prog C tys (at_ l) s!"{at_ l}: the condition of the jump has a time binder" e
      for inv in b.invariants do
        for (n, e) in inv.invariants do
          annotCheck prog C tys s!"{at_ inv.header}, invariant {n}" e

/-- The checks of time binders and of calls of state-reading functions: `timeBindCheck`, then
`timeTypeCheck`. -/
def timeCheck (prog : UnorderedProgram) : Except String Unit := do
  timeBindCheck prog
  timeTypeCheck prog

/-- The check of the bodies of the state-reading functions of `prog` in the context `C`: each
body has the function's output type, its inputs and the globals it declares at their types. -/
def checkStateFuncs (F : Form) (prog : UnorderedProgram) (C : Ctx) : Except String Unit := do
  for f in prog.stateFunctions do
    let tys ← (f.inputs ++ f.globals).foldlM (init := ({} : Tys)) fun acc (x, t) =>
      bindTys acc ⟨x.name, ()⟩ (eraseMono F prog t)
    discard <| (annotateIn F prog C tys f.body (some (eraseMono F prog f.output))).mapError
      fun e => s!"function {f.name}: {e}"

def run (F : Form) (prog : UnorderedProgram) : Except String UnorderedProgram := do
  timeBindCheck prog
  let C ← context F prog
  checkStateFuncs F prog C
  let tysG ← prog.globals.foldlM (init := ({} : Tys)) fun acc (x, t) => do
    bindTys acc x (← eraseTy F prog t)
  let globalInit ← prog.globalInit.mapM (checkBaseCmd F prog C tysG)
  let constrained ← prog.constrained.mapM (checkConstrained F prog C (globals := constraintGlobals F prog))
  let functions ← prog.functions.mapM fun f => do
    let Γ := f.inputs.map fun (x, t) => ((⟨x.name, ()⟩ : Core.Expression.Ident), eraseMono F prog t)
    let body ← f.body.mapM fun b => ((annotate F prog C Γ (LocExpr.ofCore b)
      (some (eraseMono F prog f.output))).bind LocExpr.toCore).mapError
      fun e => s!"function {f.name.name}: {e}"
    return { f with body }
  let procedures ← prog.procedures.mapM fun p =>
    (checkProcedure F prog C p).mapError fun e => s!"procedure {p.name}: {e}"
  timeTypeCheck prog
  return { prog with globalInit, constrained, functions, procedures }

/-! ## Annotating operators -/

mutual
/-- `e` with each operator and binder that has no annotation annotated as in `e'`, the checker's
annotation of `e` (`run`), which has the shape of `e`. -/
def fillAnnots : Expr → Expr → Expr
  | .op m o none, .op _ _ ty => .op m o ty
  | .read m l ty, .read _ l' _ => .read m (fillAnnotsLoc l l') ty
  | .abs m n ty b, .abs _ _ ty' b' => .abs m n (ty <|> ty') (fillAnnots b b')
  | .quant m k n ty tr b, .quant _ _ _ ty' tr' b' =>
    .quant m k n (ty <|> ty') (fillAnnots tr tr') (fillAnnots b b')
  | .app m a b, .app _ a' b' => .app m (fillAnnots a a') (fillAnnots b b')
  | .ite m c t e, .ite _ c' t' e' => .ite m (fillAnnots c c') (fillAnnots t t') (fillAnnots e e')
  | .eq m a b, .eq _ a' b' => .eq m (fillAnnots a a') (fillAnnots b b')
  | e, _ => e

/-- `fillAnnots` on the receiver, array and index of a location and of its annotation. -/
def fillAnnotsLoc : Location → Location → Location
  | .field o f, .field o' _ => .field (fillAnnots o o') f
  | .elem a i, .elem a' i' => .elem (fillAnnots a a') (fillAnnots i i')
  | .stateAt e s, .stateAt e' _ => .stateAt (fillAnnots e e') s
  | l, _ => l
end

/-- `fillAnnots` on the expressions of a base command and of its annotation. -/
def fillBaseCmd : Cmd CortexExpression → Cmd CortexExpression → Cmd CortexExpression
  | .init x ty (.det e) md, .init _ _ (.det e') _ => .init x ty (.det (fillAnnots e e')) md
  | .set (.field o f) (.det e) md, .set (.field o' _) (.det e') _ =>
    .set (.field (fillAnnots o o') f) (.det (fillAnnots e e')) md
  | .set x (.det e) md, .set _ (.det e') _ => .set x (.det (fillAnnots e e')) md
  | .assert l e md, .assert _ e' _ => .assert l (fillAnnots e e') md
  | .check l e md, .check _ e' _ => .check l (fillAnnots e e') md
  | .assume l e md, .assume _ e' _ => .assume l (fillAnnots e e') md
  | .cover l e md, .cover _ e' _ => .cover l (fillAnnots e e') md
  | c, _ => c

/-- `fillAnnots` on two lists of expressions, position by position. -/
def fillList (es es' : List Expr) : List Expr :=
  if es.length == es'.length then (es.zip es').map fun (e, e') => fillAnnots e e' else es

/-- `fillAnnots` on the expressions of a command and of its annotation. -/
def fillCmd : IRCmd → IRCmd → IRCmd
  | .cmd c, .cmd c' => .cmd (fillBaseCmd c c')
  | .cast x t e m md, .cast _ _ e' _ _ => .cast x t (fillAnnots e e') m md
  | .new x t is md, .new _ _ is' _ =>
    .new x t (if is.length == is'.length then (is.zip is').map fun ((r, e), (_, e')) =>
      (r, fillAnnots e e') else is) md
  | .instanceOf x o t md, .instanceOf _ o' _ _ => .instanceOf x (fillAnnots o o') t md
  | .newArray x t l md, .newArray _ _ l' _ => .newArray x t (fillAnnots l l') md
  | .readElem x a i t md, .readElem _ a' i' _ _ =>
    .readElem x (fillAnnots a a') (fillAnnots i i') t md
  | .writeElem a i v t md, .writeElem a' i' v' _ _ =>
    .writeElem (fillAnnots a a') (fillAnnots i i') (fillAnnots v v') t md
  | .arrayLength x a md, .arrayLength _ a' _ => .arrayLength x (fillAnnots a a') md
  | .instanceOfComponent x o a md, .instanceOfComponent _ o' a' _ =>
    .instanceOfComponent x (fillAnnots o o') (fillAnnots a a') md
  | .call lhs n args md, .call _ _ args' _ => .call lhs n (fillList args args') md
  | .virtualCall lhs o m args md, .virtualCall _ _ _ args' _ =>
    .virtualCall lhs o m (fillList args args') md
  | .throw e md, .throw e' _ => .throw (fillAnnots e e') md
  | c, _ => c

/-- `f` on two lists, position by position, or the first list when their lengths differ. -/
def zipFill {α : Type} (f : α → α → α) (xs ys : List α) : List α :=
  if xs.length == ys.length then (xs.zip ys).map fun (x, y) => f x y else xs

/-- `fillAnnots` on an optional expression and its annotation. -/
def fillOpt : Option Expr → Option Expr → Option Expr
  | some e, some e' => some (fillAnnots e e')
  | e, _ => e

/-- `fillAnnots` on the expressions of a block and of its annotation. -/
def fillBlock (blk blk' : LBlock) : LBlock :=
  { cmds := zipFill fillCmd blk.cmds blk'.cmds
    transfer := match blk.transfer, blk'.transfer with
      | .condGoto c lt lf md, .condGoto c' _ _ _ => .condGoto (fillAnnots c c') lt lf md
      | tr, _ => tr }

/-- `fillAnnots` on the expressions of a body and of its annotation. -/
def fillBody (b b' : Body) : Body :=
  let blocks := zipFill (fun (l, blk) (_, blk') => (l, fillBlock blk blk')) b.cfg.blocks
    b'.cfg.blocks
  let fillInv (inv inv' : LoopInvariants) : LoopInvariants :=
    let invariants := zipFill (fun ne ne' => (ne.1, fillAnnots ne.2 ne'.2)) inv.invariants
      inv'.invariants
    { inv with invariants }
  let invariants := zipFill fillInv b.invariants b'.invariants
  { b with cfg := { b.cfg with blocks }, invariants }

/-- `fillAnnots` on the expressions of a procedure and of its annotation. -/
def fillProcedure (p p' : Procedure) : Procedure :=
  { p with
    requires := zipFill (fun a b => { a with cond := fillAnnots a.cond b.cond }) p.requires p'.requires
    ensures := zipFill (fun a b => { a with cond := fillAnnots a.cond b.cond }) p.ensures p'.ensures
    body := match p.body, p'.body with
      | some b, some b' => some (fillBody b b')
      | b, _ => b }

/-- `prog` with each operator and binder that has no annotation annotated as the checker annotates
it (`run .source`), at a type of the checker's reading of types; `prog` when the checker refuses
it. The other annotations are kept. -/
def annotateOps (prog : UnorderedProgram) : UnorderedProgram :=
  match run .source prog with
  | .error _ => prog
  | .ok p' =>
    let fillC (c c' : ConstrainedDecl) : ConstrainedDecl :=
      { c with constraint := fillAnnots c.constraint c'.constraint
               witness := fillOpt c.witness c'.witness }
    let functions := zipFill (fun f f' => { f with body := match f.body, f'.body with
        | some b, some b' => some (viaLoc (fillAnnots · (LocExpr.ofCore b')) b)
        | b, _ => b })
      prog.functions p'.functions
    { prog with
      globalInit := zipFill fillBaseCmd prog.globalInit p'.globalInit
      constrained := zipFill fillC prog.constrained p'.constrained
      functions
      procedures := zipFill fillProcedure prog.procedures p'.procedures }
end

end Cortex.TypeCheck
