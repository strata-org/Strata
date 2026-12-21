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

/-- The program of the interpreter after its lowering (`Interp.lower`): every reference type is
`$Composite`, and a command reads a reference as a value of that type. -/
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
contracts, and the commands and branch conditions of the bodies. -/
def programAnnotsGround (prog : UnorderedProgram) : Bool :=
  let g := annotsGround prog
  prog.constrained.all (fun c => g c.constraint && c.witness.all g) &&
    prog.globalInit.all (fun c => (IRCmd.cmd c).exprs.all g) &&
    prog.functions.all (fun f => f.body.all (g <| LocExpr.ofCore ·)) &&
    prog.procedures.all fun p => p.requires.all (g ·.cond) && p.ensures.all (g ·.cond) &&
      p.body.all fun b => b.cfg.blocks.all fun (_, blk) => blk.cmds.all (·.exprs.all g) &&
        match blk.transfer with
        | .condGoto c _ _ _ => g c
        | .finish _ | .nondetGoto .. => true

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
  return prog.functions.foldl (init := C) fun C f =>
    C.addFactoryFunction (if F.eraseDecls then eraseFunc F prog f else f)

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

/-- `e` with its operators annotated by their types, its variables typed by `tys`, at the type
`expected` when it is given. The type environment holds only the variables of `e`, so that the
cost of an annotation does not grow with the frame. Unification binds a type variable of the
first side of a pair first: with `expectedFirst`, the expected type comes first, so that the type
variables of a callee's input type are bound to the caller's types and not the reverse. -/
def annotateIn (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (e : Expr)
    (expected : Option LMonoTy) (expectedFirst : Bool := false) : Except String Expr := do
  let rs := (e.fieldRefs).eraseDups
  let tbl ← rs.mapM fun r => do
    match prog.findField? r with
    | some d => return (r, ← eraseTy F prog d.ty)
    | none => throw s!"unknown field {r.owner}.{r.field}"
  let C := tbl.foldl (init := C) fun C (r, t) => C.addFactoryFunction (readOpFunc F r t)
  let e ← LocExpr.encodeReads readOpName e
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
  return LocExpr.decodeReads (fun n => (tbl.find? fun (r, _) => readOpName r == n))
    (LocExpr.ofCore (LExpr.applySubstT et S.subst).unresolved)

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
  | .set x (.det e) md => do
      return .set x (.det (← annotateIn F prog C tys e (x.toIdent?.bind fun v => tys[v.name]?))) md
  | .set x .nondet md => return .set x .nondet md
  | .assert l e md => do return .assert l (← annotateIn F prog C tys e (some boolTy)) md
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
  | .opaque x ty tag keys md => do
    let keys ← keys.mapM fun (k, t) => do return (← annotateIn F prog C tys k (some (← eraseTy F prog t)), t)
    return .opaque x ty tag keys md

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
      pure (some { b with cfg := { b.cfg with blocks } })
  return { p with requires, ensures, body }

def checkConstrained (F : Form) (prog : UnorderedProgram) (C : Ctx) (c : ConstrainedDecl) : Except String ConstrainedDecl := do
  let base ← eraseTy F prog c.base
  let Γ := [(c.binder, base)]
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
      p.body.all fun b => b.cfg.blocks.all fun (_, blk) => blk.cmds.all (·.exprs.all g) &&
        match blk.transfer with
        | .condGoto c _ _ _ => g c
        | .finish _ | .nondetGoto .. => true

/-- The checker's inputs are well formed: its frame types are closed (`frameTysClosed`), its
constants keep their sorts (`programConstSortsFixed`) and the functions of its context have
well-formed signatures (`FactoryG.sigWFb`). -/
def inputsOk (prog : UnorderedProgram) : Bool :=
  frameTysClosed prog && programConstSortsFixed prog && match context .source prog with
    | .ok C => C.functions.sigWFb
    | .error _ => true

def run (F : Form) (prog : UnorderedProgram) : Except String UnorderedProgram := do
  let C ← context F prog
  let tysG ← prog.globals.foldlM (init := ({} : Tys)) fun acc (x, t) => do
    bindTys acc x (← eraseTy F prog t)
  let globalInit ← prog.globalInit.mapM (checkBaseCmd F prog C tysG)
  let constrained ← prog.constrained.mapM (checkConstrained F prog C)
  let functions ← prog.functions.mapM fun f => do
    let Γ := f.inputs.map fun (x, t) => ((⟨x.name, ()⟩ : Core.Expression.Ident), eraseMono F prog t)
    let body ← f.body.mapM fun b => ((annotate F prog C Γ (LocExpr.ofCore b)
      (some (eraseMono F prog f.output))).bind LocExpr.toCore).mapError
      fun e => s!"function {f.name.name}: {e}"
    return { f with body }
  let procedures ← prog.procedures.mapM fun p =>
    (checkProcedure F prog C p).mapError fun e => s!"procedure {p.name}: {e}"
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
  | l, _ => l
end

/-- `fillAnnots` on the expressions of a base command and of its annotation. -/
def fillBaseCmd : Cmd CortexExpression → Cmd CortexExpression → Cmd CortexExpression
  | .init x ty (.det e) md, .init _ _ (.det e') _ => .init x ty (.det (fillAnnots e e')) md
  | .set (.field o f) (.det e) md, .set (.field o' _) (.det e') _ =>
    .set (.field (fillAnnots o o') f) (.det (fillAnnots e e')) md
  | .set x (.det e) md, .set _ (.det e') _ => .set x (.det (fillAnnots e e')) md
  | .assert l e md, .assert _ e' _ => .assert l (fillAnnots e e') md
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
  | .opaque x ty tag keys md, .opaque _ _ _ keys' _ =>
    .opaque x ty tag (if keys.length == keys'.length then (keys.zip keys').map fun ((k, t), (k', _)) =>
      (fillAnnots k k', t) else keys) md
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
  { b with cfg := { b.cfg with blocks } }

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
