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

partial def eraseMono (prog : UnorderedProgram) : LMonoTy → LMonoTy
  | .tcons "Array" [_] => .tcons "$Composite" []
  | .tcons n [] =>
    if n.startsWith "$Any" || (prog.findComposite? n).isSome then .tcons "$Composite" []
    else match prog.constrained.find? (·.name == n) with
      | some c =>
        match LTy.toMonoType? (c.base : LTy) with
        | some b => eraseMono prog b
        | none => .tcons n []
      | none => .tcons n []
  | .tcons n args => .tcons n (args.map (eraseMono prog))
  | t => t

def eraseTy (prog : UnorderedProgram) (t : Core.Expression.Ty) : Except String LMonoTy :=
  match LTy.toMonoType? (t : LTy) with
  | some m => .ok (eraseMono prog m)
  | none => .error s!"polymorphic type {Std.format (t : LTy)} in Cortex"

def context (prog : UnorderedProgram) : Except String Ctx := do
  let C : Ctx := { LContext.default with functions := Core.Factory, knownTypes := Core.KnownTypes }
  let C := FloatFactory.functions.foldl (init := C) fun C f => C.addFactoryFunction f
  let C ← prog.opaqueTypes.foldlM (init := C) fun C tc =>
    (C.addKnownTypeWithError { name := tc.name, metadata := tc.numargs }
      (Strata.Message.fromString s!"type {tc.name} is already known")).mapError (·.message)
  let C ← prog.composites.foldlM (init := C) fun C c =>
    if C.knownTypes.containsName c.name then pure C else
    (C.addKnownTypeWithError { name := c.name, metadata := 0 }
      (Strata.Message.fromString s!"type {c.name} is already known")).mapError (·.message)
  let C ← (← Ordering.checkedDatatypeGroups prog.datatypes).foldlM (init := C) fun C g =>
    (C.addMutualBlock g).mapError (·.message)
  return prog.functions.foldl (init := C) fun C f => C.addFactoryFunction f

def eraseExpr (prog : UnorderedProgram) : Expr → Expr :=
  mapExprMonoTys (eraseMono prog)

/-- The declared types of the variables of a frame, by name. -/
abbrev Tys := Std.HashMap String LMonoTy

/-- The types of the variables of `Γ`: the first binding of a name in `Γ`, as `List.lookup`. -/
def tysOf (Γ : Gamma) : Tys := Γ.foldr (fun (x, t) m => m.insert x.name t) {}

/-- The type environment of the variables of `Γ`. -/
def envOf (Γ : Gamma) : Env :=
  (TEnv.default.pushEmptyContext).addInNewestContext (T := Core.CoreLParams)
    (Strata.Util.HMap.ofList (Γ.map fun (x, t) => ((x : Core.CoreLParams.Identifier), LTy.forAll [] t)))

/-- `e` with its operators annotated by their types, its variables typed by `tys`, at the type
`expected` when it is given. The type environment holds only the variables of `e`, so that the
cost of an annotation does not grow with the frame. Unification binds a type variable of the
first side of a pair first: with `expectedFirst`, the expected type comes first, so that the type
variables of a callee's input type are bound to the caller's types and not the reverse. -/
def annotateIn (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (e : Expr)
    (expected : Option LMonoTy) (expectedFirst : Bool := false) : Except String Expr := do
  let e := eraseExpr prog e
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
def annotate (prog : UnorderedProgram) (C : Ctx) (Γ : Gamma) (e : Expr) (expected : Option LMonoTy) :
    Except String Expr :=
  annotateIn prog C (tysOf Γ) e expected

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

def calleeInputs (prog : UnorderedProgram) (n : ProcName) : Except String (Option (List LMonoTy)) :=
  match prog.findProcedure? n with
  | some p => do return some (← p.inputs.mapM fun (_, t) => return calleeTyVars (← eraseTy prog t))
  | none => return none

def annotateArgs (prog : UnorderedProgram) (C : Ctx) (tys : Tys) (inTys : Option (List LMonoTy))
    (args : List Expr) : Except String (List Expr) :=
  match inTys with
  | some ts =>
    if ts.length == args.length then
      (args.zip ts).mapM fun (a, t) => annotateIn prog C tys a (some t) (expectedFirst := true)
    else args.mapM fun a => annotateIn prog C tys a none
  | none => args.mapM fun a => annotateIn prog C tys a none

def checkBaseCmd (prog : UnorderedProgram) (C : Ctx) (tys : Tys) :
    Cmd Core.Expression → Except String (Cmd Core.Expression)
  | .init x ty (.det e) md => do return .init x ty (.det (← annotateIn prog C tys e (some (← eraseTy prog ty)))) md
  | .init x ty .nondet md => return .init x ty .nondet md
  | .set x (.det e) md => do return .set x (.det (← annotateIn prog C tys e (tys[x.name]?))) md
  | .set x .nondet md => return .set x .nondet md
  | .assert l e md => do return .assert l (← annotateIn prog C tys e (some boolTy)) md
  | .assume l e md => do return .assume l (← annotateIn prog C tys e (some boolTy)) md
  | .cover l e md => do return .cover l (← annotateIn prog C tys e (some boolTy)) md

def checkCmd (prog : UnorderedProgram) (C : Ctx) (tys : Tys) : IRCmd → Except String IRCmd
  | .cmd c => do return .cmd (← checkBaseCmd prog C tys c)
  | .cast x t e mode md => do return .cast x t (← annotateIn prog C tys e (tys[x.name]?)) mode md
  | .new x t md => return .new x t md
  | .readField x o f md => do return .readField x (← annotateIn prog C tys o (some .int)) f md
  | .writeField o f v md => do
    let fty ← match prog.findField? f with
      | some d => pure (some (← eraseTy prog d.ty))
      | none => pure none
    return .writeField (← annotateIn prog C tys o (some .int)) f (← annotateIn prog C tys v fty) md
  | .instanceOf x o t md => do return .instanceOf x (← annotateIn prog C tys o (some .int)) t md
  | .newArray x t len md => do return .newArray x t (← annotateIn prog C tys len (some .int)) md
  | .readElem x a i ty md => do
    return .readElem x (← annotateIn prog C tys a (some .int)) (← annotateIn prog C tys i (some .int)) ty md
  | .writeElem a i v ty md => do
    return .writeElem (← annotateIn prog C tys a (some .int)) (← annotateIn prog C tys i (some .int))
      (← annotateIn prog C tys v (some (← eraseTy prog ty))) ty md
  | .arrayLength x a md => do return .arrayLength x (← annotateIn prog C tys a (some .int)) md
  | .instanceOfComponent x o a md => do
    return .instanceOfComponent x (← annotateIn prog C tys o (some .int)) (← annotateIn prog C tys a (some .int)) md
  | .call lhs n args md => do
    return .call lhs n (← annotateArgs prog C tys (← calleeInputs prog n) args) md
  | .virtualCall lhs owner meth args md => do
    return .virtualCall lhs owner meth (← annotateArgs prog C tys (← calleeInputs prog (implName owner meth)) args) md
  | .throw e md => do return .throw (← annotateIn prog C tys e (some .int)) md

def checkTransfer (prog : UnorderedProgram) (C : Ctx) (tys : Tys) :
    Imperative.DetTransferCmd Label Core.Expression → Except String (Imperative.DetTransferCmd Label Core.Expression)
  | .condGoto e lt lf md => do return .condGoto (← annotateIn prog C tys e (some boolTy)) lt lf md
  | .finish md => return .finish md

/-- The declared types of the variables of `p`: its parameters, the globals, the variables its
body declares and the binders of its handlers, refused when a name has two types. -/
def frameTys (prog : UnorderedProgram) (p : Procedure) : Except String Tys := do
  let acc ← (p.inputs ++ p.outputs ++ prog.globals).foldlM (init := {}) fun acc (x, t) => do
    bindTys acc x (← eraseTy prog t)
  match p.body with
  | none => return acc
  | some b =>
    let acc ← b.cfg.blocks.foldlM (init := acc) fun acc (_, blk) =>
      blk.cmds.foldlM (init := acc) fun acc c => match c with
        | .cmd (.init x ty _ _) => do bindTys acc x (← eraseTy prog ty)
        | _ => pure acc
    b.handlers.foldlM (init := acc) fun acc h => bindTys acc h.binder .int

def checkProcedure (prog : UnorderedProgram) (C : Ctx) (p : Procedure) : Except String Procedure := do
  let tys ← frameTys prog p
  let requires ← p.requires.mapM fun pre => do
    return { pre with cond := ← annotateIn prog C tys pre.cond (some boolTy) }
  -- A postcondition also reads `old x`, the entry value of a parameter or a global `x`.
  let oldTys ← (p.inputs ++ p.outputs ++ prog.globals).foldlM (init := tys) fun acc (x, t) => do
    bindTys acc ⟨(Core.CoreIdent.mkOld x.name).name, ()⟩ (← eraseTy prog t)
  let ensures ← p.ensures.mapM fun post => do
    return { post with cond := ← annotateIn prog C oldTys post.cond (some boolTy) }
  let body ← match p.body with
    | none => pure none
    | some b => do
      let blocks ← b.cfg.blocks.mapM fun (l, blk) => do
        let cmds ← blk.cmds.mapM (checkCmd prog C tys)
        let transfer ← checkTransfer prog C tys blk.transfer
        return (l, { cmds, transfer : LBlock })
      pure (some { b with cfg := { b.cfg with blocks } })
  return { p with requires, ensures, body }

def checkConstrained (prog : UnorderedProgram) (C : Ctx) (c : ConstrainedDecl) : Except String ConstrainedDecl := do
  let base ← eraseTy prog c.base
  let Γ := [(c.binder, base)]
  let constraint ← annotate prog C Γ c.constraint (some boolTy)
  let witness ← c.witness.mapM fun w => annotate prog C [] w (some base)
  return { c with constraint, witness }

def run (prog : UnorderedProgram) : Except String UnorderedProgram := do
  let C ← context prog
  let tysG ← prog.globals.foldlM (init := ({} : Tys)) fun acc (x, t) => do
    bindTys acc x (← eraseTy prog t)
  let globalInit ← prog.globalInit.mapM (checkBaseCmd prog C tysG)
  let constrained ← prog.constrained.mapM (checkConstrained prog C)
  let functions ← prog.functions.mapM fun f => do
    let Γ := f.inputs.map fun (x, t) => ((⟨x.name, ()⟩ : Core.Expression.Ident), eraseMono prog t)
    let body ← f.body.mapM fun b => (annotate prog C Γ b (some (eraseMono prog f.output))).mapError
      fun e => s!"function {f.name.name}: {e}"
    return { f with body }
  let procedures ← prog.procedures.mapM fun p =>
    (checkProcedure prog C p).mapError fun e => s!"procedure {p.name}: {e}"
  return { prog with globalInit, constrained, functions, procedures }

end

end Cortex.TypeCheck
