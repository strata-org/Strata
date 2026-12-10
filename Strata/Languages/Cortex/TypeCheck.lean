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

namespace Cortex.TypeCheck

open Lambda
open Imperative (Cmd)

public section

abbrev Ctx := LContext Core.CoreLParams
abbrev Env := TEnv Unit
abbrev Gamma := List (Core.Expression.Ident × LMonoTy)

/-- The form of the program that the checker reads, which fixes how it types references. -/
structure Form where
  /-- The type that every class, every `$Any…` type and every array type erases to. -/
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

/-- Cortex before `LowerCompositesRef`, as the route to Core checks it after `PruneUnreachable`
(exceptions lowered, unreachable blocks dropped): every reference type erases to `$AnyComposite`,
a `$Any…` type, which the relational semantics reads as `Ref` and `LowerCompositesRef` lowers
to `$Ref`, and a command reads a reference as a value of that type. The program declares no
such type, and its datatypes and functions may mention classes and constrained types. -/
def Form.source : Form :=
  { ref := .tcons "$AnyComposite" [], handle := .tcons "$AnyComposite" [], declareRef := true,
    eraseDecls := true, dropPlaceholderVarTys := true }

partial def eraseMono (F : Form) (prog : UnorderedProgram) : LMonoTy → LMonoTy
  | .tcons "Array" [_] => F.ref
  | .tcons n [] =>
    if n.startsWith "$Any" || (prog.findComposite? n).isSome then F.ref
    else match prog.constrained.find? (·.name == n) with
      | some c =>
        match LTy.toMonoType? (c.base : LTy) with
        | some b => eraseMono F prog b
        | none => .tcons n []
      | none => .tcons n []
  | .tcons n args => .tcons n (args.map (eraseMono F prog))
  | t => t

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
    | .fvar m x (some (.tcons "LaurelResolutionErrorPlaceholder" [])) =>
      if tys.contains x.name then some (.fvar m x none) else none
    | _ => none

/-- The free variables of `e` with their type annotations. -/
partial def annotatedVars : Expr → List (Core.Expression.Ident × LMonoTy)
  | .fvar _ x (some t) => [(x, t)]
  | .abs _ _ _ b => annotatedVars b
  | .quant _ _ _ _ tr b => annotatedVars tr ++ annotatedVars b
  | .app _ a b | .eq _ a b => annotatedVars a ++ annotatedVars b
  | .ite _ c t e => annotatedVars c ++ annotatedVars t ++ annotatedVars e
  | _ => []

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

/-- `e` with its operators annotated by their types, its variables typed by `tys`, at the type
`expected` when it is given. The type environment holds only the variables of `e`, so that the
cost of an annotation does not grow with the frame. Unification binds a type variable of the
first side of a pair first: with `expectedFirst`, the expected type comes first, so that the type
variables of a callee's input type are bound to the caller's types and not the reverse. -/
def annotateIn (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (e : Expr)
    (expected : Option LMonoTy) (expectedFirst : Bool := false) : Except String Expr := do
  let e := eraseExpr F prog e
  let e := if F.dropPlaceholderVarTys then dropPlaceholderVarTys tys e else e
  if F.dropPlaceholderVarTys then checkVarTys tys e
  let env := envOf ((Imperative.HasFvars.getFvars (P := Core.Expression) e).filterMap fun x =>
    (tys[x.name]?).map (x, ·))
  let (et, env) ← (LExpr.resolve C env e).mapError fun f => s!"{f}"
  let S ← match expected with
    | some t =>
      let c := if expectedFirst then (t, et.toLMonoTy) else (et.toLMonoTy, t)
      (Constraints.unify [c] env.stateSubstInfo).mapError fun f =>
        s!"expression {Std.format e} has type {Std.format et.toLMonoTy}, expected {Std.format t}: {Std.format f}"
    | none => pure env.stateSubstInfo
  return (LExpr.applySubstT et S.subst).unresolved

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

/-- `t` with each type variable `a` renamed to `$callee.a`, a name no caller's type variable has, so
that unifying a callee's input type with an argument binds none of the caller's type variables. -/
partial def calleeTyVars : LMonoTy → LMonoTy
  | .ftvar a => .ftvar s!"$callee.{a}"
  | .tcons n args => .tcons n (args.map calleeTyVars)
  | t => t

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

def checkBaseCmd (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) :
    Cmd Core.Expression → Except String (Cmd Core.Expression)
  | .init x ty (.det e) md => do return .init x ty (.det (← annotateIn F prog C tys e (some (← eraseTy F prog ty)))) md
  | .init x ty .nondet md => return .init x ty .nondet md
  | .set x (.det e) md => do return .set x (.det (← annotateIn F prog C tys e (tys[x.name]?))) md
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
  | .readField x o f md => do return .readField x (← annotateIn F prog C tys o (some F.handle)) f md
  | .writeField o f v md => do
    let fty ← match prog.findField? f with
      | some d => pure (some (← eraseTy F prog d.ty))
      | none => pure none
    return .writeField (← annotateIn F prog C tys o (some F.handle)) f (← annotateIn F prog C tys v fty) md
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
    return .call lhs n (← annotateArgs F prog C tys (← calleeInputs F prog n) args) md
  | .virtualCall lhs owner meth args md => do
    return .virtualCall lhs owner meth (← annotateArgs F prog C tys (← calleeInputs F prog (implName owner meth)) args) md
  | .throw e md => do return .throw (← annotateIn F prog C tys e (some F.handle)) md
  | .opaque x ty tag keys md => do
    let keys ← keys.mapM fun (k, t) => do return (← annotateIn F prog C tys k (some (← eraseTy F prog t)), t)
    return .opaque x ty tag keys md

def checkTransfer (F : Form) (prog : UnorderedProgram) (C : Ctx) (tys : Tys) :
    Imperative.DetTransferCmd Label Core.Expression → Except String (Imperative.DetTransferCmd Label Core.Expression)
  | .condGoto e lt lf md => do return .condGoto (← annotateIn F prog C tys e (some boolTy)) lt lf md
  | .finish md => return .finish md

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

def run (F : Form) (prog : UnorderedProgram) : Except String UnorderedProgram := do
  let C ← context F prog
  let tysG ← prog.globals.foldlM (init := ({} : Tys)) fun acc (x, t) => do
    bindTys acc x (← eraseTy F prog t)
  let globalInit ← prog.globalInit.mapM (checkBaseCmd F prog C tysG)
  let constrained ← prog.constrained.mapM (checkConstrained F prog C)
  let functions ← prog.functions.mapM fun f => do
    let Γ := f.inputs.map fun (x, t) => ((⟨x.name, ()⟩ : Core.Expression.Ident), eraseMono F prog t)
    let body ← f.body.mapM fun b => (annotate F prog C Γ b (some (eraseMono F prog f.output))).mapError
      fun e => s!"function {f.name.name}: {e}"
    return { f with body }
  let procedures ← prog.procedures.mapM fun p =>
    (checkProcedure F prog C p).mapError fun e => s!"procedure {p.name}: {e}"
  return { prog with globalInit, constrained, functions, procedures }

end

end Cortex.TypeCheck
