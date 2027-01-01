/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.Program
public import Strata.DL.Imperative.EvalContext
public import Strata.DL.Lambda.LExprEval
public import Strata.Languages.Core.Factory
public import Strata.Util.OrderedSet

public section

namespace Core
abbrev envLoc : ExprSourceLoc := ExprSourceLoc.synthesized "env"
open Std (ToFormat Format format)
open Imperative
open Strata
open Strata.Util (OrderedSet)

instance : ToFormat ExpressionMetadata :=
  show ToFormat ExprSourceLoc from inferInstance

-- ToFormat instance for Expression.Expr
instance : ToFormat Expression.Expr := by
  show ToFormat (Core.CoreExpr)
  infer_instance

-- Custom ToFormat instance for our specific Scope type to get the desired formatting
def formatScope (m : Map CoreIdent (Option Lambda.LMonoTy × Expression.Expr)) : Std.Format :=
  match m with
  | [] => ""
  | [(k, (ty, v))] => go k ty v
  | (k, (ty, v)) :: rest =>
    go k ty v ++ Format.line ++ formatScope rest
  where go k ty v :=
    match ty with
    | some ty => f!"({k} : {ty}) → {v}"
    | none => f!"{k} → {v}"

instance : ToFormat (Map CoreIdent (Option Lambda.LMonoTy × Expression.Expr)) where
  format := formatScope

instance : Inhabited ExpressionMetadata :=
  show Inhabited ExprSourceLoc from inferInstance

instance : Inhabited (Lambda.LExprId ⟨⟨ExpressionMetadata, CoreIdent⟩, LMonoTy⟩) :=
  show Inhabited (Lambda.LExprId ⟨⟨ExprSourceLoc, CoreIdent⟩, LMonoTy⟩) from inferInstance

---------------------------------------------------------------------

private def formatCoreEntry : PathConditionEntry Expression → Format
  | .assumption label expr _ => f!"({label}, {expr.eraseTypes})"
  | .varDecl name ty (.det e) => f!"(init {name} : {ty} := {e.eraseTypes})"
  | .varDecl name ty .nondet => f!"(init {name} : {ty})"
  | .distinct label exprs => f!"(distinct {label}: {exprs.map (·.eraseTypes)})"

def PathCondition.format (p : PathCondition Expression) : Format :=
  match p with
  | [] => ""
  | [e] => formatCoreEntry e
  | e :: rest =>
    (f!"{formatCoreEntry e}{Format.line}") ++ PathCondition.format rest

def PathConditions.format (ps : PathConditions Expression) : Format :=
  match ps with
  | [] => f!""
  | p :: prest =>
    f!"{PathCondition.format p}{Format.line}" ++ PathConditions.format prest

/-- The expressions a path-condition entry reads: an assumption's body, a `.det` varDecl's
    right-hand side, the operands of a `distinct`; a `.nondet` varDecl reads none. -/
@[expose] def entryExprs : PathConditionEntry Expression → List Expression.Expr
  | .assumption _ e _ => [e]
  | .varDecl _ _ (.det e) => [e]
  | .varDecl _ _ .nondet => []
  | .distinct _ exprs => exprs

def PathCondition.getVars (p : PathCondition Expression)
    : List (Lambda.IdentT Lambda.LMonoTy Unit) :=
  p.flatMap (fun e => (entryExprs e).flatMap Lambda.LExpr.freeVars) |> OrderedSet.eraseDups

def PathConditions.getVars (ps : PathConditions Expression)
    : List (Lambda.IdentT Lambda.LMonoTy Unit) :=
  let exprs := ps.flatMap (fun p => p.flatMap entryExprs)
  OrderedSet.eraseDups (exprs.flatMap Lambda.LExpr.freeVars)

/-- The expressions the obligation `d` reads: its goal, then those of the entries of its path
    condition (`entryExprs`). -/
@[expose] def ProofObligation.exprs (d : ProofObligation Expression) : List Expression.Expr :=
  d.obligation :: d.assumptions.flatMap (fun p => p.flatMap entryExprs)

def ProofObligation.getVars (d : ProofObligation Expression)
    : List (Lambda.IdentT Lambda.LMonoTy Unit) :=
  OrderedSet.eraseDups ((ProofObligation.exprs d).flatMap Lambda.LExpr.freeVars)

def ProofObligation.eraseTypes (d : ProofObligation Expression) : ProofObligation Expression :=
  { label := d.label,
    property := d.property,
    assumptions := d.assumptions.map (fun m => m.map (fun
      | .assumption label expr md => .assumption label expr.eraseTypes md
      | .varDecl name ty (.det e) => .varDecl name ty (.det e.eraseTypes)
      | .varDecl name ty .nondet => .varDecl name ty .nondet
      | .distinct label exprs => .distinct label (exprs.map (·.eraseTypes)))),
    obligation := d.obligation.eraseTypes,
    metadata := d.metadata
    }

def ProofObligations.eraseTypes (ds : ProofObligations Expression) : ProofObligations Expression :=
  ds.map ProofObligation.eraseTypes

instance : ToFormat (ProofObligation Expression) where
  format o :=
    let assumptions := PathConditions.format o.assumptions
    f!"Label: {o.label}{Format.line}\
       Property: {o.property}{Format.line}\
       Assumptions:{Format.line}{assumptions}\
       Proof Obligation:{Format.line}{format o.obligation}{Format.line}"

instance : ToFormat (ProofObligations Expression) where
  format os := Std.Format.joinSep (Array.map format os).toList Format.line

-- (FIXME) Parameterize by EvalContext typeclass.
def ProofObligation.create
  (label : String) (propertyType : PropertyType)
  (assumptions : PathConditions Expression) (obligation : Procedure.Check):
  Option (ProofObligation Expression) :=
  open Lambda.LExpr.SyntaxMono in
  if obligation.attr == .Free then
    dbg_trace f!"{Format.line}Obligation {label} is free!{Format.line}"
    none
  else
    some (ProofObligation.mk label propertyType assumptions obligation.expr obligation.md)

def ProofObligations.createAssertions
  (assumptions : PathConditions Expression)
  (obligations : ListMap String Procedure.Check)
  : ProofObligations Expression :=
  match obligations with
  | [] => #[]
  | o :: orest =>
    let orest' := ProofObligations.createAssertions assumptions orest
    let o' :=
      match (ProofObligation.create o.fst .assert assumptions o.snd) with
      | none => #[]
      | some o' => #[o']
    o' ++ orest'

structure Env where
  error : Option (Imperative.EvalError Expression)
  program : Program
  exprEnv : Lambda.LState ⟨ExpressionMetadata, Unit⟩
  datatypes : @Lambda.TypeFactory Unit
  distinct : List (List Expression.Expr)
  pathConditions : Imperative.RevPathConditions Expression
  warnings : List (Imperative.EvalWarning Expression)
  deferred : Imperative.ProofObligations Expression
  pathCap : Option Nat := .none
  /-- When `true`, concrete execution records a failed assertion and keeps
      going instead of halting on the first failure, so multiple assertion
      failures can be collected in a single run. See `assertFailures`. -/
  collectAllAssertFailures : Bool := false
  /-- Assertion failures collected during concrete execution when
      `collectAllAssertFailures` is set, most recent first. Each entry carries the
      assert's label, its evaluated (false) condition, and the statement's
      metadata — the last of which resolves the failure's source location and
      property summary without consulting the label. -/
  assertFailures : List (String × Expression.Expr × Imperative.MetaData Expression) := []
  /-- When `true`, concrete execution treats `assume` statements as no-ops
      instead of enforcing them. See `Statement.Command.runCall`. -/
  ignoreAssumes : Bool := false
  /-- Calls run as their contract whose outputs got fresh values, with the kind of the
      procedure, the procedure and the output. Concrete execution (`Statement.Command.runCall`)
      does not write it. -/
  havocOrigins : List (CoreIdent × String × String × String) := []
  /-- When `true`, concrete execution gives a value the program leaves unspecified (a
      nondeterministic choice, an integer division by zero, a destructor of another constructor)
      the default of its type and goes on; when `false`, it stops before it reads one. See
      `Statement.Command.runCall`. -/
  pickDefaults : Bool := false

def Env.init (empty_factory:=false): Env :=
  let σ := Lambda.LState.init
  let σ := if empty_factory then σ else σ.setFactory Core.Factory
  { error := none,
    program := Program.init,
    exprEnv := σ,
    datatypes := #[],
    distinct := [],
    pathConditions := ⟨[]⟩,
    warnings := []
    deferred := ∅
    pathCap := .none
    collectAllAssertFailures := false
    assertFailures := []
    ignoreAssumes := false }

instance : EmptyCollection Env where
  emptyCollection := Env.init (empty_factory := true)

instance : Inhabited Env where
  default := Env.init

instance : ToFormat Env where
  format s :=
    let { error, program := _, exprEnv, datatypes, distinct := _, pathConditions, warnings,
          deferred, pathCap := _, collectAllAssertFailures := _, assertFailures := _,
          ignoreAssumes := _, havocOrigins := _, pickDefaults := _ } := s
    format f!"Error:{Format.line}{error}{Format.line}\
              Expression Env:{Format.line}{exprEnv}{Format.line}\
              Datatypes:{Format.line}{datatypes}{Format.line}\
              Path Conditions:{Format.line}{PathConditions.format pathConditions.consume}{Format.line}{Format.line}\
              Warnings:{Format.line}{warnings}{Format.line}\
              Deferred Proof Obligations:{Format.line}{deferred}{Format.line}"

def Env.exprEval (E : Env) (e : Expression.Expr) : Expression.Expr :=
  (Lambda.LExpr.evalWithLState E.exprEnv.config.fuel E.exprEnv e).fst

def Env.pushScope (E : Env) (scope : (Lambda.Scope CoreLParams)) : Env :=
  { E with exprEnv.state := E.exprEnv.state.push scope }

def Env.pushEmptyScope (E : Env) : Env :=
  Env.pushScope E []

def Env.popScope (E : Env) : Env :=
  { E with exprEnv.state := E.exprEnv.state.pop }

def Env.factory (E : Env) : (@Lambda.Factory CoreLParams) :=
  E.exprEnv.config.factory

/-- Update `E.exprEnv` with `f`, taking it out of `E` first, so that `f` holds the only
    reference and updates it in place. While `E` still holds it, every update would copy the
    factory. -/
@[inline] def Env.updateExprEnvM (E : Env)
    (f : Lambda.LState ⟨ExpressionMetadata, Unit⟩ →
      Except Message (Lambda.LState ⟨ExpressionMetadata, Unit⟩)) :
    Except Message Env := do
  let exprEnv := E.exprEnv
  let E := { E with exprEnv := {} }
  let exprEnv ← f exprEnv
  .ok { E with exprEnv := exprEnv }

def Env.addFactory (E : Env) (f : (@Lambda.Factory CoreLParams)) : Except Message Env :=
  E.updateExprEnvM (·.addFactory f)

/-- Validate that all `@[cases]` parameters in a recursive function block
    reference known datatypes. This is checked at evaluation time because
    it is an SMT backend limitation, not a type system constraint. -/
def validateCasesTypes (funcs : List Function) (tf : @Lambda.TypeFactory Unit) :
    Except Message Unit := do
  for func in funcs do
    match Strata.DL.Util.FuncAttr.findInlineIfConstr func.attr with
    | none => pure ()
    | some recIdx =>
      let recTy ← func.inputs.values[recIdx]?.elim
        (.error (.fromFormat f!"'{func.name}': @[cases] index {recIdx} out of bounds")) .ok
      match recTy with
      | .tcons n _ =>
        if (tf.getBlock? n).isNone then
          .error (.fromFormat f!"'{func.name}': @[cases] type '{n}' is not a known datatype")
      | _ => .error (.fromFormat f!"'{func.name}': @[cases] type is not a datatype")

/-- Add a function to the environment. For recursive functions, checks that
    the `@[cases]` attribute was provided (which sets `inlineIfConstr`), and
    rejects cases not yet supported for SMT verification (polymorphic recursive
    functions, missing `@[cases]` attribute). An `unverified` function needs
    no `@[cases]` attribute or measure, since its termination is trusted. -/
def Env.addFactoryFunc (E : Env) (func : (Lambda.LFunc CoreLParams)) : Except Message Env := do
  if func.isRecursive && !func.typeArgs.isEmpty then
    .error (.fromFormat f!"Polymorphic recursive functions are not yet supported for SMT \
      verification: '{func.name}'. SMT solvers require monomorphic axioms.")
  if func.isRecursive && (Strata.DL.Util.FuncAttr.findInlineIfConstr func.attr).isNone
      && func.measure.isNone && !Strata.DL.Util.FuncAttr.hasUnverified func.attr then
    .error (.fromFormat f!"Recursive function '{func.name}' requires a @[cases] parameter or 'decreases' clause")
  -- A function the program declares is never a copy `MonomorphizeFunctions` made of a factory
  -- function (those it adds to the factory), nor one of Core's SMT array functions, so the
  -- marks of those (`monoCopyOf`, `smtArrayOp`), which only a program built through the API
  -- could carry, are dropped: the encoder reads it from its own declaration.
  let func := { func with attr := Strata.DL.Util.FuncAttr.withoutFactoryMarks func.attr }
  E.updateExprEnvM (·.addFactoryFunc func)

def Env.insertInContext (xt : (Lambda.IdentT Lambda.LMonoTy Unit)) (e : Expression.Expr) (E : Env) : Env :=
  { E with exprEnv.state := E.exprEnv.state.insert xt.ident (xt.ty?, e) }

/--
Insert each `(x, v)` in `xs` into the context.
-/
def Env.addToContext
    (xs : Map (Lambda.IdentT Lambda.LMonoTy Unit) Expression.Expr) (E : Env)
    : Env :=
  List.foldl (fun E (x, v) => E.insertInContext x v) E xs

-- TODO: prove uniqueness
def Env.genSym (x : String) (c : Lambda.EvalConfig CoreLParams) : CoreIdent × Lambda.EvalConfig CoreLParams :=
  let (new_var, c) := c.genSym x
  (⟨new_var, ()⟩, c)

/-- A fresh name for an unknown value of variable `x`: never `x` itself, nor any name already
    used. -/
def Env.genVar' (x : String) (σ : (Lambda.LState CoreLParams)) :
    (CoreIdent × (Lambda.LState CoreLParams)) :=
  let config := { σ.config with names.usedNames := σ.config.names.usedNames.insert x }
  let (new_var, config) := Env.genSym x config
  let σ : Lambda.LState CoreLParams := { σ with config := config }
  (new_var, σ)

def Env.genVar (x : Expression.Ident) (E : Env) : Expression.Ident × Env :=
  let ⟨name ,_⟩ := x
  let (var, σ) := Env.genVar' name E.exprEnv
  (var, { E with exprEnv := σ })

/-- Fresh identifiers for the names `xs`, in order, from the state `σ` (`Env.genVar'`): the
    variables a call's results are bound to. -/
def Env.genVars (xs : List String) (σ : Lambda.LState CoreLParams) : (List CoreIdent × Lambda.LState CoreLParams) :=
  match xs with
  | [] => ([], σ)
  | x :: rest =>
    let (x', σ) := Env.genVar' x σ
    let (xrest', σ) := Env.genVars rest σ
    (x' :: xrest', σ)

/--
Generate a fresh variable using the base name and pre-existing type, if any,
from `xt`.
-/
def Env.genFVar (E : Env) (xt : (Lambda.IdentT Lambda.LMonoTy Unit)) :
  Expression.Expr × Env :=
  let (xid, E) := E.genVar xt.ident
  let xe := match xt.ty? with
            | none => .read envLoc xid none
            | some xty => .read envLoc xid (some xty)
  (xe, E)

/--
Generate fresh variables using the base names and any pre-existing types from
`xs`.
-/
def Env.genFVars (E : Env) (xs : List (Lambda.IdentT Lambda.LMonoTy Unit)) :
  List Expression.Expr × Env :=
  let rec go (acc : List Expression.Expr) (E : Env)
             (xs : List (Lambda.IdentT Lambda.LMonoTy Unit)) :
    List Expression.Expr × Env :=
    match xs with
    | [] => (acc.reverse, E)
    | xt :: xrest =>
      let (xe, E) := E.genFVar xt
      go (xe :: acc) E xrest
  go [] E xs

/--
Bind each free variable `xi` in `xs` that the store does not bind, in the _oldest_ scope,
to a fresh unknown (see `genFVar`).
-/
def Env.insertFreeVarsInOldestScope
  (xs : List (Lambda.IdentT Lambda.LMonoTy Unit)) (E : Env) : Env :=
  -- Each unbound name once, whatever annotations its occurrences carry.
  let (_, unbound) := (xs.filter fun x => (E.exprEnv.state.find? x.fst).isNone).foldl
    (fun (seen, acc) x =>
      if seen.contains x.fst.name then (seen, acc) else (seen.insert x.fst.name, x :: acc))
    ((∅ : Std.HashSet String), [])
  let unbound := unbound.reverse
  let (xis, xtyei, E) := unbound.foldl
    (fun (acc_ids, acc_pairs, E) x =>
      let (xe, E) := E.genFVar x
      (x.fst :: acc_ids, (x.snd, xe) :: acc_pairs, E))
    ([], [], E)
  let state' := Maps.addInOldest E.exprEnv.state xis xtyei
  { E with exprEnv := { E.exprEnv with state := state' }}


open Imperative Lambda in
def PathCondition.merge (cond : Expression.Expr) (pc1 pc2 : PathCondition Expression) : PathCondition Expression :=
  let wrapAssumption (ant : Expression.Expr) : PathConditionEntry Expression → PathConditionEntry Expression
    | .assumption label e md => .assumption label (mkImplies ant e) md
    | entry => entry
  let negCond := LExpr.ite envLoc cond (LExpr.false envLoc) (LExpr.true envLoc)
  let pc1' := pc1.map (wrapAssumption cond)
  let pc2' := pc2.map (wrapAssumption negCond)
  pc1' ++ pc2'
  where mkImplies (ant con : Expression.Expr) : Expression.Expr :=
  LExpr.ite envLoc ant con (LExpr.true envLoc)

def Env.performMerge (cond : Expression.Expr) (E1 E2 : Env)
    (_h1 : E1.error.isNone) (_h2 : E2.error.isNone) : Env :=
  let ss := Lambda.Scopes.merge cond E1.exprEnv.state E2.exprEnv.state
  let exprEnv := { E1.exprEnv with state := ss }
  let pcs1 := E1.pathConditions
  let pc1 := pcs1.newest
  let pc2 := E2.pathConditions.newest
  let pc_merged := PathCondition.merge cond pc1 pc2
  let pcs := pcs1.pop
  let pcs := pcs.addInNewest pc_merged
  let deferred := E1.deferred.append E2.deferred
  { E1 with exprEnv := exprEnv, pathConditions := pcs, deferred := deferred }

/-- `E` with `names` as its name supply. -/
def Env.withNames (E : Env) (names : Lambda.NameSupply) : Env :=
  { E with exprEnv.config.names := names }

/-- `E`'s name supply, and `E` with an empty one. -/
def Env.takeNames (E : Env) : Lambda.NameSupply × Env :=
  (E.exprEnv.config.names, E.withNames {})

def Env.merge (cond : Expression.Expr) (E1 E2 : Env) : Env :=
  if h1: E1.error.isSome then
    E1
  else if h2: E2.error.isSome then
    E2
  else
    Env.performMerge cond E1 E2 (by simp_all) (by simp_all)

def Env.addMutualDatatype (E: Env) (block: Lambda.MutualDatatype Unit) : Except Message Env := do
  let f ← Lambda.genBlockFactory (T:=CoreLParams) block
  -- `E` is not used after `addFactory`, so that its factory is extended in place.
  let env ← E.addFactory f
  return { env with datatypes := env.datatypes.push block }

def Env.addDatatypes (E: Env) (blocks: List (Lambda.MutualDatatype Unit)) : Except Message Env :=
  blocks.foldlM Env.addMutualDatatype E

end Core

end -- public section

---------------------------------------------------------------------
