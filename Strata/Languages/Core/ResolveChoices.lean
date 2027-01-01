/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.InterpreterEval
import Strata.Languages.Core.ShadowingBinders
import Strata.Util.Name

/-! # Resolving nondeterministic choices, stopping where a run reads a chosen value

`Program.resolveChoices` rewrites each procedure body so that a run picks a value at each
nondeterministic choice and stops where a verdict would read a value that depends on one,
instead of stopping at the choice. The result runs under `ChoicePolicy.pickDefault`: a choice
left in it takes the default of its type at the run's types, and the run stops at `stopCmd`, a
choice at a type without a default.

- `init x : τ := *` becomes `init x : τ := v`, where `v` is the default of `τ`
  (`evalDefaultChoice`), when `τ` has one; otherwise it stays, and takes the default of the
  type `τ` has in the run (whose type variables the call instantiates); `havoc x` becomes
  `x := x`;
- a call that its call mode runs as its contract (`CallMode.runsContract`), to a callee whose
  postconditions read only its input parameters, or in a run that does not evaluate the
  conditions of `assume`s, becomes a call of the same callee with a body that assumes its
  postconditions and no postconditions (`contractStubName`, `contractStubTable`): it checks the
  callee's preconditions and assumes its postconditions as the contract run does, and leaves
  its targets as they are.

An application of an operator at arguments where Core leaves its value unspecified
(`ChoiceCtx.unspec`: an integer division or remainder by zero, a destructor of another
constructor), to which the run gives a default, is a picked value too
(`ChoiceCtx.unspecOf`), for the operators a caller names (`resolveChoices`'s `unspec`).

Each rewrite picks one of the values the choice allows. A ghost Boolean `ghostOf x` holds, for
each variable `x` that may hold a picked value (`ChoiceCtx.ghosts`), whether it does: a choice
sets it, an assignment sets it to whether the expression reads a variable whose ghost is set,
and a call to a callee with a body calls its copy (`ghostedName`) that also takes the ghosts of
its input-only arguments and returns the ghosts of its outputs into the ghosts of the targets
(the copy's output-only parameters, the ghosts among them, start from the targets' values).
Before an `assert`, a `cover`, an `assume` whose condition the run evaluates, a guard, the
preconditions of a call, and the end of the body (where the postconditions are checked), a run
stops when the value it reads may depend on a picked value (`ChoiceCtx.dep`: a short-circuit
operator or a conditional depends only on the operands its other operands do not decide away,
and an equality of two variables does not depend on a picked value when they hold copies of the
same value). A ghost Boolean `sameOf x y` holds, for each pair of variables that a check compares
or that a copy leads to (`ChoiceCtx.samePairs`), whether `x` and `y` hold the same value for
every pick on the path the run takes: an assignment `x := y` sets `sameOf x z` to `sameOf y z`
(to `true` when `z` is `y`), another assignment to `x` clears it, and the copy of a callee
returns it for the pairs of an output and an input-only parameter that its calls need
(`exportsOf`). Before a call run as the contract of its callee and rewritten as above, the run
stops when its preconditions, or its postconditions in a run that evaluates the conditions of
`assume`s, may depend on a picked value. It stops before a guard `*` and before another call
that its call mode runs as the contract of its callee, whatever they read. The rewrite is
designed so that every run of the result is a run of the original program on its variables, and
no verdict it reports reads a picked value. This is not proved: `runCoreEvalWith_sound` is about
the resolved program. Core procedures have no global variables and no `modifies` clauses: a call
changes its targets only.

First, a branch on `*`, or on a Boolean variable chosen just before it, of which one side blocks
every run before it reports anything (it reaches `assume false` past `assume`s and assignments
only), runs the other side, with the choice fixed to the value that selects it
(`Program.pruneBlocked`): no run that reports anything takes the removed side, so the choice
has no other value in such a run. This is the check of the well-formedness of a Laurel loop
invariant, `havoc c; if c then { assume inv; assume false }`. In a run that ignores `assume`s
no run blocks there, so only a structured conditional whose sides are both `assume`s only is
removed: it does nothing whatever the guard, and its choice stays a choice.

The maps of a value are tracked key by key (`Records.posOf`): the value itself when it is a map,
and each map-typed field of a datatype with one constructor and no type parameters. Each variable
`x` with such maps (`ChoiceCtx.mapVars`) has, besides its ghost, one ghost map `knownOf x i` per
map, of the map's keys (nested maps flattened) with Boolean values, that marks the keys whose value
no choice decides. A choice of `x` marks none of them (and sets the ghost of `x` unless `x` is a
map); an input marks all of them. An `update` marks its key when the value written does not depend
on a picked value; a constructor, a destructor and a function with a body carry the ghost maps of
their arguments (`ChoiceCtx.mapGhost`). A `select` at a key that the ghost map does not mark reads
a picked value, and so does any other read of a variable with tracked maps
(`ChoiceCtx.mapDep`). A call that runs a body passes the ghost maps of its arguments and returns
those of its outputs, as for the ghosts. So a value picked by default for a map is a picked value
only at the keys a run reads before it writes them. The ghosts an assignment writes each take
the value computed from those before it (`ChoiceCtx.assignGhosts`).

Key definitions: `Program.resolveChoices`, `Program.pruneBlocked`, `Program.contractStubTable`,
`Program.ChoiceCtx.mapGhost`, `Program.ChoiceCtx.mapDep`. -/

namespace Core
namespace Program

open Imperative

public section

/-- A set of variables. -/
abbrev VarSet := Std.HashSet Expression.Ident

/-- The variables an expression reads. -/
def exprVars (e : Expression.Expr) : List Expression.Ident :=
  HasFvars.getFvars (P := Expression) e

/-- The variables a guard reads. -/
def ondVars : ExprOrNondet Expression → List Expression.Ident
  | .det e => exprVars e
  | .nondet => []

/-- The name of the stand-in for a call of `n` run as its contract. -/
def contractStubName (n : String) : String := "$__contractStub$" ++ n

/-- The procedure table `π` with, at `contractStubName n`, the procedure `n` of `π` with a body
    that assumes its postconditions, and no postconditions: a call of it checks the
    preconditions of `n`, assumes its postconditions as a run of its contract does, and leaves
    its targets as they are. -/
def contractStubTable (π : String → Option Procedure) (n : String) : Option Procedure :=
  match n.dropPrefix? "$__contractStub$" with
  | some m => (π m.toString).map fun p =>
    let body := p.spec.postconditions.toList.map fun (l, c) =>
      (.cmd (.cmd (.event .assume l c.expr c.md)) : Statement)
    { p with body := .structured body false, spec := { p.spec with postconditions := [] } }
  | none => π n

/-- The ghost Boolean of `x`: whether `x` may hold a value a choice picked. -/
def ghostOf (x : Expression.Ident) : Expression.Ident := ⟨"$__chosen$" ++ x.name, ()⟩

/-- The literal `b`. -/
def boolExpr (b : Bool) : Expression.Expr := Lambda.LExpr.boolConst default b

/-- The commands of a statement list, in order. -/
def stmtsCmds : List Statement → List Command
  | [] => []
  | .cmd c :: ss => c :: stmtsCmds ss
  | .block _ b _ :: ss => stmtsCmds b ++ stmtsCmds ss
  | .ite _ t e _ :: ss => stmtsCmds t ++ stmtsCmds e ++ stmtsCmds ss
  | .loop _ _ _ b _ :: ss => stmtsCmds b ++ stmtsCmds ss
  | .exit _ _ :: ss => stmtsCmds ss

/-- The commands of a body. -/
def bodyCmds : Procedure.Body → List Command
  | .structured ss _ => stmtsCmds ss
  | .cfg g _ => g.blocks.flatMap (·.2.cmds)
  | .abstract => []

/-- The type `ty` with the values of its nested maps replaced by `bool`. -/
def boolCells : Lambda.LMonoTy → Lambda.LMonoTy
  | .tcons "Map" [k, v] => .tcons "Map" [k, boolCells v]
  | _ => .bool

/-- The constant `b` of the type `boolCells ty`, as a literal. -/
def boolConstOf : Lambda.LMonoTy → Bool → Option Lambda.LConst
  | .tcons "Map" [k, v], b => do
    let c ← boolConstOf v b
    pure (.mapConst (← k.toSort?) (← (boolCells v).toSort?) c #[])
  | _, b => some (.boolConst b)

/-- The constant `b` of the type `boolCells ty`, `b` itself when it has no literal. -/
def boolMapE (ty : Lambda.LMonoTy) (b : Bool) : Expression.Expr :=
  .const default ((boolConstOf ty b).getD (.boolConst b))

/-- The datatypes with one constructor and no type parameters: by type, the constructor and the
    fields; the type of each constructor; the type and the index of the field of each destructor. -/
structure Records where
  byType : Std.HashMap String (String × List (String × Lambda.LMonoTy)) := {}
  byCtor : Std.HashMap String String := {}
  byField : Std.HashMap String (String × Nat) := {}

/-- Whether the maps of `ty` are tracked as one map: `ty` is a map whose keys have literals. -/
def isMapPos (ty : Lambda.LMonoTy) : Bool :=
  match ty with
  | .tcons "Map" _ => (boolConstOf ty true).isSome
  | _ => false

/-- The tracked maps of a value of type `ty`, by their types: `ty` itself when it is a map, the
    fields of a datatype of `R` that are maps, none otherwise. -/
def Records.posOf (R : Records) (ty : Lambda.LMonoTy) : List Lambda.LMonoTy :=
  if isMapPos ty then [ty] else match ty with
    | .tcons d [] => ((R.byType.get? d).map fun (_, fs) => (fs.map (·.2)).filter isMapPos).getD []
    | _ => []

/-- For an operator whose value Core leaves unspecified at some arguments, the condition, at the
    type of the operator in an application (its annotation at the types of the arguments,
    `instOpTy`; without one, the types of the arguments to a type variable; or `none`) and its
    arguments, under which it does
    (`none` for another operator, or at arguments the condition does not follow). -/
abbrev UnspecFn :=
  String → Option (Option Lambda.LMonoTy → List Expression.Expr → Option Expression.Expr)

/-- The parameters, the body and the type (inputs to output) of each function with a body, by
    name. -/
abbrev FnBodies :=
  String → Option (List Expression.Ident × Expression.Expr × Lambda.LMonoTy)

/-- What the rewrite of a body needs. -/
structure ChoiceCtx where
  /-- The default of a type. -/
  dflt : Expression.Ty → Option Expression.Expr
  /-- The procedures by name. -/
  callee : String → Option Procedure
  /-- The functions with a body (`FnBodies`). -/
  fns : FnBodies
  /-- The call mode, which decides which calls run as their contract. -/
  mode : CallMode
  /-- Whether the run evaluates the conditions of `assume`s. -/
  evalsAssumes : Bool
  /-- The variables with a ghost. -/
  ghosts : VarSet
  /-- The postconditions. -/
  post : List Expression.Expr
  /-- The pairs of variables with a ghost `sameOf`, each ordered by name (`samePair`). -/
  same : Std.HashSet (Expression.Ident × Expression.Ident)
  /-- For each procedure, the pairs of an output and an input-only parameter whose ghost
      `sameOf` its copy `ghostedName` returns, in the order it returns them. -/
  exports : String → List (Expression.Ident × Expression.Ident)
  /-- The datatypes with one constructor. -/
  recs : Records := {}
  /-- The types of the variables. -/
  varTy : Std.HashMap Expression.Ident Lambda.LMonoTy := {}
  /-- The variables with tracked maps (`Records.posOf`): each has the ghost maps `knownOf`. -/
  mapVars : VarSet := ∅
  /-- The conditions under which operators have values Core leaves unspecified (`UnspecFn`);
      `none` when the caller tracks none. -/
  unspec : Option UnspecFn := none
  /-- The value of a condition that reads no variable, when it can be computed before the run
      (`none` otherwise); the run computes the same value. -/
  decide : Expression.Expr → Option Bool := fun _ => none

/-- The input parameters of `p` that are not outputs. -/
def inOnly (p : Procedure) : List Expression.Ident :=
  p.header.inputs.keys.filter (!p.header.outputs.keys.contains ·)

/-- Whether a call of `n` runs as the contract of a callee whose postconditions read none of its
    outputs, or in a run that does not evaluate the conditions of `assume`s. -/
def ChoiceCtx.stubbed (C : ChoiceCtx) (n : String) : Bool :=
  match C.callee n with
  | some p =>
    C.mode.runsContract p.body && (!C.evalsAssumes || p.spec.postconditions.values.all fun c =>
      (exprVars c.expr).all (inOnly p).contains)
  | none => false

/-- Whether a call of `n` runs a body. -/
def ChoiceCtx.runsBody (C : ChoiceCtx) (n : String) : Bool :=
  match C.callee n with
  | some p => !C.mode.runsContract p.body
  | none => false

/-- The name of the copy of the procedure `n` that also returns the ghosts of its outputs. -/
def ghostedName (n : String) : String := "$__ghosted$" ++ n

/-- The disjunction of `es`, `none` when it is empty. -/
def disj : List Expression.Expr → Option Expression.Expr
  | [] => none
  | e :: es => some (es.foldl (fun acc a =>
      (.ite default acc (Lambda.LExpr.boolConst default true) a : Expression.Expr)) e)

/-- Whether some variable of `vs` holds a picked value, `none` when none of them has a ghost. -/
def ChoiceCtx.flag (C : ChoiceCtx) (vs : List Expression.Ident) : Option Expression.Expr :=
  disj ((vs.filter C.ghosts.contains).eraseDups.map fun v => HasFvar.mkFvar (ghostOf v))

/-- The assignment of `b`, or of whether a variable of `vs` holds a picked value, to the ghost of
    `x`, when `x` has one. -/
def ChoiceCtx.setGhost (C : ChoiceCtx) (x : Expression.Ident) (b : Bool)
    (vs : List Expression.Ident) : List Command :=
  if C.ghosts.contains x then
    let e : Expression.Expr := if b then Lambda.LExpr.boolConst default true else
      (C.flag vs).getD (Lambda.LExpr.boolConst default false)
    [.cmd (.set (ghostOf x) (.det e) #[])]
  else []

/-- The pair of `x` and `y` ordered by name. -/
def samePair (x y : Expression.Ident) : Expression.Ident × Expression.Ident :=
  if x.name ≤ y.name then (x, y) else (y, x)

/-- The ghost Boolean of `x` and `y`: whether they hold the same value for every pick of the
    choices on the path the run takes. -/
def sameOf (x y : Expression.Ident) : Expression.Ident :=
  let (a, b) := samePair x y
  ⟨"$__same$" ++ a.name ++ "$__and$" ++ b.name, ()⟩

/-- The variable that receives the ghost `sameOf r m` returned by a call of the copy of `n`. -/
def retOf (n : String) (r m : Expression.Ident) : Expression.Ident :=
  ⟨"$__ret$" ++ n ++ "$__of$" ++ (sameOf r m).name, ()⟩

/-- The variable `e` reads, when `e` is a variable. -/
def readOf : Expression.Expr → Option Expression.Ident
  | .read _ y _ => some y
  | _ => none

/-- Whether `x` and `y` hold the same value for every pick, `none` when it is not tracked. -/
def ChoiceCtx.sameE (C : ChoiceCtx) (x y : Expression.Ident) : Option Expression.Expr :=
  if x == y then some (Lambda.LExpr.boolConst default true)
  else if C.same.contains (samePair x y) then some (HasFvar.mkFvar (sameOf x y)) else none

/-- The variables paired with `x` in `ChoiceCtx.same`. -/
def ChoiceCtx.partners (C : ChoiceCtx) (x : Expression.Ident) : List Expression.Ident :=
  C.same.toList.filterMap fun (a, b) => if a == x then some b else if b == x then some a else none

/-- The assignments of the ghosts `sameOf x z` after `x` is assigned a copy of `src`, or another
    value when `src` is `none`. -/
def ChoiceCtx.setSame (C : ChoiceCtx) (x : Expression.Ident) (src : Option Expression.Ident) :
    List Command :=
  (C.partners x).map fun z =>
    let e := (src.bind (C.sameE · z)).getD (Lambda.LExpr.boolConst default false)
    .cmd (.set (sameOf x z) (.det e) #[])

/-- The value of `e` when it is a Boolean literal. -/
def boolOf? : Expression.Expr → Option Bool
  | .const _ (.boolConst b) => some b
  | _ => none

/-- `a ∨ b` on stop conditions, `none` standing for `false`; a literal operand is folded. -/
def orC : Option Expression.Expr → Option Expression.Expr → Option Expression.Expr
  | none, b => b
  | a, none => a
  | some a, some b => match boolOf? a, boolOf? b with
    | some true, _ | _, some false => some a
    | some false, _ | _, some true => some b
    | none, none => some (.ite default a (boolExpr true) b)

/-- `a ∧ b` on stop conditions, `none` standing for `false`; a literal operand is folded. -/
def andC : Option Expression.Expr → Option Expression.Expr → Option Expression.Expr
  | some a, some b => match boolOf? a, boolOf? b with
    | some false, _ | _, some true => some a
    | some true, _ | _, some false => some b
    | none, none => some (.ite default a b (boolExpr false))
  | _, _ => none

/-- Whether the value of `e` is not `b`. -/
def isNot (e : Expression.Expr) (b : Bool) : Expression.Expr :=
  if let some v := boolOf? e then boolExpr (v != b) else
  if b then .ite default e (boolExpr false) (boolExpr true) else e

/-- The operator and the arguments of an application of an operator. -/
def opApp : Expression.Expr → Option (String × List Expression.Expr)
  | .op _ o _ => some (o.name, [])
  | .app _ f a => (opApp f).map fun (o, as) => (o, as ++ [a])
  | _ => none

/-- The type annotation of the operator of an application of an operator. -/
def opTyOf : Expression.Expr → Option Lambda.LMonoTy
  | .op _ _ ty => ty
  | .app _ f _ => opTyOf f
  | _ => none

/-- The body of the function `o` with a body at the type `ty` of the operator in an application,
    with its parameters: its type annotations with the type variables of the type of `o` that `ty`
    fixes substituted (`LMonoTy.matchSubst`), as `EvalM` instantiates a body it inlines
    (`LFuncG.instantiateBody?`). -/
def ChoiceCtx.fnAt (C : ChoiceCtx) (o : String) (ty : Option Lambda.LMonoTy) :
    Option (List Expression.Ident × Expression.Expr) :=
  (C.fns o).map fun (ps, b, pat) => (ps, match ty.bind pat.matchSubst with
    | some S => b.applyTypeSubst S
    | none => b)

/-- For a short-circuit Boolean operator, the values of its two operands that each decide its
    value alone. -/
def shortCircuit : String → Option (Bool × Bool)
  | "Bool.And" => some (false, false)
  | "Bool.Or" => some (true, true)
  | "Bool.Implies" => some (false, true)
  | _ => none

/-- The expression `e` under the substitution `σ` of parameters by arguments, when `e` is a
    parameter or reads none. -/
def valOf (σ : List (Expression.Ident × Expression.Expr)) (e : Expression.Expr) :
    Option Expression.Expr :=
  match e with
  | .read _ x _ => (σ.lookup x).orElse fun _ => some e
  | _ => if (exprVars e).any (σ.lookup · |>.isSome) then none else some e

/-- The condition under which some variable of `e` under `σ` holds a picked value. -/
def ChoiceCtx.flagIn (C : ChoiceCtx) (σ : List (Expression.Ident × Expression.Expr))
    (e : Expression.Expr) : Option Expression.Expr :=
  C.flag ((exprVars e).flatMap fun x => ((σ.lookup x).map exprVars).getD [x])

/-- A condition under which the value of `e`, under the substitution `σ` of parameters by
    arguments, may depend on a picked value, `none` when it does not: a short-circuit operator
    or a conditional depends on an operand that its other operands do not decide away from it,
    a function with a body, up to `n` levels deep, as its body does, and another expression on
    each variable it reads (`ChoiceCtx.flag`). -/
def ChoiceCtx.depOf (C : ChoiceCtx) : Nat → List (Expression.Ident × Expression.Expr) →
    Expression.Expr → Option Expression.Expr
  | 0, σ, e => C.flagIn σ e
  | n + 1, σ, e =>
    let depFn (o : String) (as : List Expression.Expr) : Option Expression.Expr :=
      match C.fnAt o (opTyOf e), as.mapM (valOf σ) with
      | some (ps, body), some vs =>
        if ps.length == vs.length then C.depOf n (ps.zip vs) body else C.flagIn σ e
      | _, _ => C.flagIn σ e
    match e with
    | .read _ x _ => match σ.lookup x with
      | some a => C.depOf n [] a
      | none => C.flag [x]
    | .eq _ a b =>
      let d := orC (C.depOf n σ a) (C.depOf n σ b)
      match (valOf σ a).bind readOf, (valOf σ b).bind readOf with
      | some x, some y => match C.sameE x y with
        | some s => andC (some (isNot s true)) d
        | none => d
      | _, _ => d
    | .ite _ c t f =>
      match valOf σ c with
      | some vc =>
        let dt := C.depOf n σ t
        let df := C.depOf n σ f
        orC (C.depOf n σ c) (if dt.isNone && df.isNone then none else
          some (.ite default vc (dt.getD (boolExpr false)) (df.getD (boolExpr false))))
      | none => C.flagIn σ e
    | _ =>
      match opApp e with
      | some (o, [a, b]) =>
        match shortCircuit o, valOf σ a, valOf σ b with
        | some (sa, sb), some va, some vb =>
          let da := C.depOf n σ a
          let db := C.depOf n σ b
          andC (orC da db) (andC (orC da (some (isNot va sa))) (orC db (some (isNot vb sb))))
        | _, _, _ => depFn o [a, b]
      | some ("Bool.Not", [a]) => C.depOf n σ a
      | some (o, as) => depFn o as
      | none => C.flagIn σ e

/-- A substitution of parameters by arguments. -/
abbrev ArgSubst := List (Expression.Ident × Expression.Expr)

/-- The ghost map of the `i`-th tracked map of `x` (`Records.posOf`): the keys whose value no
    choice decides. -/
def knownOf (x : Expression.Ident) (i : Nat) : Expression.Ident :=
  ⟨"$__known" ++ toString i ++ "$" ++ x.name, ()⟩

/-- The ghost maps of `x` of type `ty`, as expressions. -/
def ChoiceCtx.knownsOf (C : ChoiceCtx) (x : Expression.Ident) (ty : Lambda.LMonoTy) :
    List Expression.Expr :=
  (C.recs.posOf ty).zipIdx.map fun (_, i) => HasFvar.mkFvar (knownOf x i)

/-- `select` (or `update`, with `upd`) of the ghost map `k` of a map of type `ty` at `as`. -/
def mapOp (ty : Lambda.LMonoTy) (upd : Bool) (k : Expression.Expr) (as : List Expression.Expr) :
    Expression.Expr :=
  let M := boolCells ty
  let (K, V) := match ty with
    | .tcons "Map" [k, v] => (k, boolCells v)
    | t => (t, t)
  let opTy := if upd then Lambda.LMonoTy.mkArrow' M [M, K, V] else Lambda.LMonoTy.mkArrow' V [M, K]
  Lambda.LExpr.mkApp default (.op default ⟨if upd then "update" else "select", ()⟩ (some opTy))
    (k :: as)

/-- `e` with its parameters replaced by their arguments under `σ`. -/
def subst (σ : ArgSubst) (e : Expression.Expr) : Expression.Expr :=
  HasSubstFvar.substFvars (P := Expression) e σ

/-- The body of the function `o` with a body, applied as `e` (`ChoiceCtx.fnAt`), and its
    parameters bound to the arguments `as` under `σ`. -/
def ChoiceCtx.inl (C : ChoiceCtx) (σ : ArgSubst) (e : Expression.Expr) (o : String)
    (as : List Expression.Expr) : Option (ArgSubst × Expression.Expr) :=
  (C.fnAt o (opTyOf e)).bind fun (ps, b) =>
    if ps.length == as.length then some (ps.zip (as.map (subst σ)), b) else none

/-- `true` when some variable of `e` under `σ` has tracked maps, as a stop condition. -/
def ChoiceCtx.mapsIn (C : ChoiceCtx) (σ : ArgSubst) (e : Expression.Expr) :
    Option Expression.Expr :=
  if ((exprVars e).flatMap fun x => ((σ.lookup x).map exprVars).getD [x]).any C.mapVars.contains
  then some (boolExpr true) else none

/-- `true` when `d` is `none`, else whether `d` does not hold. -/
def notDep : Option Expression.Expr → Expression.Expr
  | none => boolExpr true
  | some d => isNot d true

/-- Whether `e` reads an operator with an unspecified value (`ChoiceCtx.unspec`) or a function
    with a body, as a stop condition. -/
def ChoiceCtx.unspecIn (C : ChoiceCtx) (e : Expression.Expr) : Option Expression.Expr :=
  if (Lambda.LExpr.getOps e).any fun o => (C.unspec.bind (· o.name)).isSome || (C.fns o.name).isSome
  then some (boolExpr true) else none

/-- The first `n` argument types of the function type `ty`. -/
def arrowArgs : Nat → Lambda.LMonoTy → List Lambda.LMonoTy
  | n + 1, .tcons "arrow" [a, r] => a :: arrowArgs n r
  | _, _ => []

/-- The annotation `ty` of an operator applied to `as`, with the type variables that the types
    of the arguments (`exprTy`) fix substituted. -/
def instOpTy (exprTy : Expression.Expr → Option Lambda.LMonoTy) (ty : Lambda.LMonoTy)
    (as : List Expression.Expr) : Lambda.LMonoTy :=
  if ty.freeVars.isEmpty then ty else
  let bs := ((arrowArgs as.length ty).zip as).filterMap fun (p, a) =>
    (exprTy a).bind p.matchBindings
  let S : Lambda.Subst := [bs.flatten.foldl (fun m b => m.insert b.1 b.2) (∅ : Lambda.SubstOne)]
  ty.subst S

/-- The type of `e`, read off its annotations up to `n` levels deep: that of a variable, or its
    type in `vt`, and at an application of an operator the result type of its annotation at the
    types of its arguments (`instOpTy`). -/
def exprTyOf (vt : Expression.Ident → Option Lambda.LMonoTy) : Nat → Expression.Expr →
    Option Lambda.LMonoTy
  | 0, _ => none
  | n + 1, e => match e with
    | .read _ x ty => ty.orElse fun _ => vt x
    | .ite _ _ t f => (exprTyOf vt n t).orElse fun _ => exprTyOf vt n f
    | _ => match opApp e, opTyOf e with
      | some (_, as), some ty =>
        some ((instOpTy (exprTyOf vt n) ty as).arrowResult as.length)
      | _, _ => none

/-- The depth up to which `ChoiceCtx.unspecOf` follows an expression: deep enough for the
    nested field reads of a front end's heap through functions with bodies. -/
def unspecDepth : Nat := 64

/-- A condition under which `e` under `σ`, up to `n` levels deep, applies an operator at
    arguments where Core leaves its value unspecified (`ChoiceCtx.unspec`), so that the run reads
    a value it picked by default: at each application, its own condition and, for a function with
    a body, that of the body, which reads an argument where it reads its parameter, else those of
    its arguments; for an `if`, that of the branch its
    condition takes (the condition is not read when both branches have the same one), and for a
    short-circuit operator (`shortCircuit`), that of its second
    operand when the first does not decide it; `ChoiceCtx.unspecIn` under a binder and at the
    depth `0`; `none` without visiting `e` when the caller names no such operator (`unspec` is
    `none`). -/
def ChoiceCtx.unspecOf (C : ChoiceCtx) : Nat → ArgSubst → Expression.Expr →
    Option Expression.Expr
  | 0, _, e => if C.unspec.isNone then none else C.unspecIn e
  | n + 1, σ, e => if C.unspec.isNone then none else match e with
    | .read _ x _ => (σ.lookup x).bind (C.unspecOf n [])
    | .ite _ c t f =>
      let ct := C.unspecOf n σ t
      let cf := C.unspecOf n σ f
      orC (C.unspecOf n σ c) (match C.decide (subst σ c) with
        | some true => ct
        | some false => cf
        | none => if ct == cf then ct else
          some (.ite default (subst σ c) (ct.getD (boolExpr false)) (cf.getD (boolExpr false))))
    | .eq _ a b => orC (C.unspecOf n σ a) (C.unspecOf n σ b)
    | .const .. | .bvar .. => none
    | _ =>
      let app (o : String) (as : List Expression.Expr) :=
        let as' := as.map (subst σ)
        let argTy := exprTyOf C.varTy.get? unspecDepth
        let ty := match opTyOf e with
          | some ty => some (instOpTy argTy ty as')
          | none => (as'.mapM argTy).map (.mkArrow' (.ftvar "$result"))
        let own := (C.unspec.bind (· o)).bind (· ty as')
        match C.inl σ e o as with
        | some (σ', b) => orC own (C.unspecOf n σ' b)
        | none => orC (as.foldl (fun k a => orC k (C.unspecOf n σ a)) none) own
      match opApp e with
      | some (o, [a, b]) => match shortCircuit o with
        | some (sa, _) => orC (C.unspecOf n σ a) (match C.decide (subst σ a) with
          | some v => if v == sa then none else C.unspecOf n σ b
          | none => (C.unspecOf n σ b).map fun cb =>
            .ite default (subst σ a) (if sa then boolExpr false else cb)
              (if sa then cb else boolExpr false))
        | none => app o [a, b]
      | some (o, as) => app o as
      | none => C.unspecIn e

mutual
/-- For `e` under `σ`, up to `n` levels deep: its type, a condition under which its value outside
    the keys its ghost maps mark may depend on a picked value, and the ghost maps of its tracked
    maps (`Records.posOf`); `none` when it is not a variable, a map literal, a `select` or an
    `update` of a map this function follows, a constructor or a destructor of a datatype of
    `C.recs` over such values, or a function with a body over them. An `update` marks its key when
    the value written does not depend on a picked value; a `select` at a key that is not marked
    reads a picked value. The ghost of a variable without tracked maps is left to `depOf`. -/
def ChoiceCtx.mapGhost (C : ChoiceCtx) : Nat → ArgSubst → Expression.Expr →
    Option (Lambda.LMonoTy × Option Expression.Expr × List Expression.Expr)
  | 0, _, _ => none
  | n + 1, σ, e =>
    let dep (a : Expression.Expr) :=
      orC (C.depOf 8 σ a) (orC (C.mapDep n σ a) (C.unspecOf unspecDepth σ a))
    match e with
    | .read _ x _ => match σ.lookup x with
      | some a => C.mapGhost n [] a
      | none => (C.varTy.get? x).map fun ty =>
        (ty, if C.mapVars.contains x then C.flag [x] else none, C.knownsOf x ty)
    | .const _ (.mapConst ks vs _ _) =>
      let ty := Lambda.LMonoTy.tcons "Map" [ks.toMonoTy, vs.toMonoTy]
      some (ty, none, (C.recs.posOf ty).map (boolMapE · true))
    | _ => match opApp e with
      | some ("select", [a, i]) => do
        let (ty, w, ks) ← C.mapGhost n σ a
        let (.tcons "Map" [_, v], [k]) := (ty, ks) | none
        let sel := mapOp ty false k [subst σ i]
        if isMapPos v then pure (v, orC w (dep i), [sel])
        else pure (v, orC w (orC (dep i) (some (isNot sel true))),
          (C.recs.posOf v).map (boolMapE · true))
      | some ("update", [a, i, x]) => do
        let (ty, w, ks) ← C.mapGhost n σ a
        let (.tcons "Map" [_, v], [k]) := (ty, ks) | none
        let (wx, kx) ← if isMapPos v then (C.mapGhost n σ x).bind fun
            | (_, wx, [kx]) => some (wx, kx)
            | _ => none
          else some (none, notDep (dep x))
        pure (ty, orC w (orC (dep i) wx), [mapOp ty true k [subst σ i, kx]])
      | some (o, as) => match C.recs.byCtor.get? o, C.recs.byField.get? o, as with
        | some d, _, _ => do
          let (_, fs) ← C.recs.byType.get? d
          if fs.length != as.length then none
          let parts ← (fs.zip as).mapM fun ((_, t), a) =>
            if isMapPos t then (C.mapGhost n σ a).bind fun
              | (_, w, [k]) => some (w, [k])
              | _ => none
            else some (dep a, [])
          pure (.tcons d [], parts.foldl (fun acc p => orC acc p.1) none, parts.flatMap (·.2))
        | none, some (d, j), [a] => do
          let (ty, w, ks) ← C.mapGhost n σ a
          let (_, fs) ← C.recs.byType.get? d
          let (_, t) ← fs[j]?
          if ty != .tcons d [] then none
          if isMapPos t then
            let k ← ks[((fs.take j).filter (isMapPos ·.2)).length]?
            pure (t, w, [k])
          else if (C.recs.posOf t).isEmpty then pure (t, w, []) else none
        | _, _, _ => (C.inl σ e o as).bind fun (σ', b) => C.mapGhost n σ' b
      | none => none

/-- A condition under which the value of `e` under `σ`, up to `n` levels deep, may depend on a
    picked value read from a tracked map: what `mapGhost` gives a value without tracked maps,
    such as a `select` at a key that is not marked, through the functions with a body; `true` at
    any other read of a variable with tracked maps, and under a binder that reads one, but for an
    equality of two variables that hold the same value for every pick (`sameOf`). -/
def ChoiceCtx.mapDep (C : ChoiceCtx) : Nat → ArgSubst → Expression.Expr → Option Expression.Expr
  | 0, σ, e => C.mapsIn σ e
  | n + 1, σ, e =>
    let gen (_ : Unit) := match e with
      | .read _ x _ => match σ.lookup x with
        | some a => C.mapDep n [] a
        | none => if C.mapVars.contains x then some (boolExpr true) else none
      | .app _ f a => orC (C.mapDep n σ f) (C.mapDep n σ a)
      | .ite _ c t f => orC (C.mapDep n σ c) (orC (C.mapDep n σ t) (C.mapDep n σ f))
      | .eq _ a b => orC (C.mapDep n σ a) (C.mapDep n σ b)
      | .op .. | .const .. | .bvar .. => none
      | _ => C.mapsIn σ e
    match e with
    | .read .. => gen ()
    | .eq _ a b => match (valOf σ a).bind readOf, (valOf σ b).bind readOf with
      | some x, some y => match C.sameE x y with
        | some s => andC (some (isNot s true)) (gen ())
        | none => gen ()
      | _, _ => gen ()
    | _ => match C.mapGhost n σ e with
      | some (_, w, []) => w
      | _ => match opApp e with
        | some (o, as) => match C.inl σ e o as with
          | some (σ', b) => C.mapDep n σ' b
          | none => gen ()
        | none => gen ()
end

/-- `mapDep` to the depth 32. -/
def ChoiceCtx.cdep (C : ChoiceCtx) (σ : ArgSubst) (e : Expression.Expr) : Option Expression.Expr :=
  if C.mapVars.isEmpty then none else C.mapDep 32 σ e

/-- `depOf` to the depth 8, and `cdep`. -/
def ChoiceCtx.dep (C : ChoiceCtx) (e : Expression.Expr) : Option Expression.Expr :=
  orC (C.depOf 8 [] e) (orC (C.cdep [] e) (C.unspecOf unspecDepth [] e))

/-- A condition under which the value of a postcondition may depend on a picked value. -/
def ChoiceCtx.postDep (C : ChoiceCtx) : Option Expression.Expr :=
  C.post.foldl (fun k e => orC k (C.dep e)) none

/-- `ChoiceCtx.dep` of a guard; `true` for `*`, at which the run stops. -/
def ChoiceCtx.depG (C : ChoiceCtx) : ExprOrNondet Expression → Option Expression.Expr
  | .det e => C.dep e
  | .nondet => some (boolExpr true)

/-- The assignment `x := v`. -/
def setCmd (x : Expression.Ident) (v : Expression.Expr) : Command := .cmd (.set x (.det v) #[])

/-- The ghost and the ghost maps of a value of type `ty` from `e` (`mapGhost` at the depth 32);
    when `mapGhost` does not follow `e`, ghost maps that mark every key and, unless `e` reads a
    variable with tracked maps, whether a variable of `e` holds a picked value, else `true`. -/
def ChoiceCtx.mapVal (C : ChoiceCtx) (ty : Lambda.LMonoTy) (e : Expression.Expr) :
    Option Expression.Expr × List Expression.Expr :=
  let ps := C.recs.posOf ty
  let other := (if (C.cdep [] e).isNone then orC (C.flag (exprVars e)) (C.unspecOf unspecDepth [] e)
    else some (boolExpr true),
    ps.map (boolMapE · true))
  match C.mapGhost 32 [] e with
  | some (_, w, ks) => if ks.length == ps.length then (w, ks) else other
  | none => other

/-- What a parameter of type `ty` with tracked maps takes from its argument `e` (`mapVal`): its
    ghost and its ghost maps. -/
def ChoiceCtx.mapArg (C : ChoiceCtx) (ty : Lambda.LMonoTy) (e : Expression.Expr) :
    Expression.Expr × List Expression.Expr :=
  let (w, ks) := C.mapVal ty e
  (w.getD (boolExpr false), ks)

/-- An order of the assignments `ys[i] := ks[i]`, as indices, in which none reads a variable of
    `ys` that one before it assigns, but its own, so that in that order each reads the values
    before all of them; `none` when there is none, as when two of them read each other's. -/
def seqOrder (ys : List Expression.Ident) (ks : List Expression.Expr) : Option (List Nat) :=
  let reads := ks.map exprVars
  let free (rest : List Nat) (i : Nat) : Bool := match ys[i]? with
    | some y => rest.all fun j => j == i || !((reads[j]?.getD []).contains y)
    | none => true
  let rec go : Nat → List Nat → List Nat → Option (List Nat)
    | _, [], acc => some acc.reverse
    | 0, _, _ => none
    | n + 1, rest, acc => match rest.find? (free rest) with
      | some i => go n (rest.erase i) (i :: acc)
      | none => none
  go ys.length (List.range ys.length) []

/-- The variable that holds the new value of the ghost `y` while the ghosts of an assignment
    that no order serves (`seqOrder`) are assigned (`ChoiceCtx.assignGhosts`). -/
def nextOf (y : Expression.Ident) : Expression.Ident := ⟨"$__next$" ++ y.name, ()⟩

/-- The ghosts of `x` of type `ty` with tracked maps that `x := e` assigns, each with its new
    value (`mapVal`), its type and a value to declare it with: its ghost, when it has one, and
    its ghost maps. -/
def ChoiceCtx.mapAssigns (C : ChoiceCtx) (x : Expression.Ident) (ty : Lambda.LMonoTy)
    (e : Expression.Expr) :
    List (Expression.Ident × Expression.Expr × Lambda.LMonoTy × Expression.Expr) :=
  let (w, ks) := C.mapVal ty e
  (if C.ghosts.contains x then [(ghostOf x, w.getD (boolExpr false), .bool, boolExpr false)]
    else []) ++
  ((C.recs.posOf ty).zipIdx.zip ks).map fun ((t, i), k) => (knownOf x i, k, boolCells t, boolMapE t true)

/-- The ghosts `mapAssigns` gives `x := e` when no order serves them (`seqOrder`), else none. -/
def ChoiceCtx.unordered (C : ChoiceCtx) (x : Expression.Ident) (e : Expression.Expr) :
    List (Expression.Ident × Expression.Expr × Lambda.LMonoTy × Expression.Expr) :=
  match C.varTy.get? x, C.mapVars.contains x with
  | some ty, true =>
    let asg := C.mapAssigns x ty e
    if (seqOrder (asg.map (·.1)) (asg.map (·.2.1))).isSome then [] else asg
  | _, _ => []

/-- The assignments of the ghosts of `x` before `x := e`: for `x` with tracked maps, its ghost
    and its ghost maps from `mapVal` (`mapAssigns`), each from the values before the assignment:
    in an order in which none reads a ghost that one before it assigns (`seqOrder`), as for
    `x := x[i := f(x[i])]`, whose ghost maps read the ghost of `x`; when there is none, as for
    `x := x[x[0] := 1]` (its ghost reads its ghost map, whose update reads its ghost) or a swap of
    two maps of a datatype value, through the variables `nextOf`, which take every new value
    before any ghost is assigned. For another `x`, whether a variable of `e` holds a picked value
    or `e` reads one from a tracked map (`cdep`). -/
def ChoiceCtx.assignGhosts (C : ChoiceCtx) (x : Expression.Ident) (e : Expression.Expr) :
    List Command :=
  match C.varTy.get? x, C.mapVars.contains x with
  | some ty, true =>
    let asg := C.mapAssigns x ty e
    match seqOrder (asg.map (·.1)) (asg.map (·.2.1)) with
    | some o => o.filterMap fun i => asg[i]?.map fun (y, k, _) => setCmd y k
    | none => asg.map (fun (y, k, _) => setCmd (nextOf y) k) ++
      asg.map fun (y, _) => setCmd y (HasFvar.mkFvar (nextOf y))
  | _, _ => match orC (C.flag (exprVars e)) (orC (C.cdep [] e) (C.unspecOf unspecDepth [] e)) with
    | some d => if C.ghosts.contains x then [setCmd (ghostOf x) d] else []
    | none => C.setGhost x false []

/-- The assignments of the ghosts of `x` at a choice of `x`: for `x` with tracked maps, its ghost
    set unless `x` is a map, and none of its ghost maps marking a key; for another `x`, its ghost
    set. -/
def ChoiceCtx.choiceGhosts (C : ChoiceCtx) (x : Expression.Ident) : List Command :=
  match C.varTy.get? x, C.mapVars.contains x with
  | some ty, true =>
    C.setGhost x (!isMapPos ty) [] ++
      (C.recs.posOf ty).zipIdx.map fun (t, i) => setCmd (knownOf x i) (boolMapE t false)
  | _, _ => C.setGhost x true []

/-- The rewrite of a command: the condition under which the run stops before it, and the
    commands that replace it. -/
def ChoiceCtx.rwCmd (C : ChoiceCtx) (c : Command) : Option Expression.Expr × List Command :=
  match c with
  | .cmd (.init x ty .nondet md) =>
    let c' := match C.dflt ty with
      | some v => .cmd (.init x ty (.det v) md)
      | none => c
    (none, C.choiceGhosts x ++ [c'] ++ C.setSame x none)
  | .cmd (.init x _ (.det e) _) | .cmd (.set x (.det e) _) =>
    (none, C.assignGhosts x e ++ [c] ++ C.setSame x (readOf e))
  | .cmd (.set x .nondet md) =>
    (none, C.choiceGhosts x ++
      [.cmd (.set x (.det (HasFvar.mkFvar x)) md)] ++ C.setSame x none)
  | .cmd (.event k _ b _) =>
    if k == .assume && !C.evalsAssumes then (none, [c]) else (C.dep b, [c])
  | .call n tys args md =>
    let lhs := CallArg.getLhs args
    let clear := lhs.flatMap (C.setSame · none)
    match C.callee n with
    | some p =>
      let ins := p.header.inputs.keys.zip (CallArg.inputArgs args)
      let σ := ins.map fun (x, a) => match a with
        | .inArg e => (x, e)
        | .inoutArg y | .outArg y => (x, HasFvar.mkFvar y)
      -- `old x` of an inout parameter is the value of its target before the call.
      let σ := σ ++ ins.filterMap fun
        | (x, .inoutArg y) => some (CoreIdent.mkOld x.name, HasFvar.mkFvar y)
        | _ => none
      let conds (cs : List Procedure.Check) :=
        cs.foldl (fun k c => orC k (orC (C.depOf 8 σ c.expr)
          (orC (C.cdep σ c.expr) (C.unspecOf unspecDepth σ c.expr)))) none
      let pre := conds p.spec.preconditions.values
      if C.stubbed n then
        let post := if C.evalsAssumes then conds p.spec.postconditions.values else none
        (orC pre post, lhs.flatMap (C.setGhost · true []) ++
          [.call (contractStubName n) tys args md] ++ clear)
      else if C.runsBody n then
        let tracked (x : Expression.Ident) : Option Lambda.LMonoTy :=
          (p.header.inputs.lookup x).filter fun ty => !(C.recs.posOf ty).isEmpty
        let gin := ins.filterMap fun
          | (x, .inArg e) => some (.inArg (match tracked x with
            | some ty => (C.mapArg ty e).1
            | none => (C.dep e).getD (boolExpr false)))
          | _ => none
        let kin := ins.flatMap fun
          | (x, .inArg e) => match tracked x with
            | some ty => (C.mapArg ty e).2.map .inArg
            | none => []
          | _ => []
        let kout := (p.header.outputs.toList.zip lhs).flatMap fun ((_, ty), t) =>
          (C.recs.posOf ty).zipIdx.map fun (_, i) => CallArg.outArg (knownOf t i)
        let ex := C.exports n
        let rets := ex.map fun (r, m) => CallArg.outArg (retOf n r m)
        let argVar (m : Expression.Ident) : Option Expression.Ident :=
          match ins.lookup m with
          | some (.inArg e) => (readOf e).filter (!lhs.contains ·)
          | _ => none
        let after := (p.header.outputs.keys.zip lhs).flatMap fun (r, t) =>
          (C.partners t).map fun z =>
            let e := if lhs.contains z then none else disj (ex.filterMap fun (r', m) =>
              if r' != r then none else (argVar m).bind fun y => (C.sameE y z).map fun s =>
                .ite default (HasFvar.mkFvar (retOf n r m)) s (boolExpr false))
            .cmd (.set (sameOf t z) (.det (e.getD (boolExpr false))) #[])
        let ghostArgs := gin ++ kin ++ lhs.map (.outArg ∘ ghostOf) ++ rets ++ kout
        (pre, [.call (ghostedName n) tys (args ++ ghostArgs) md]
          ++ after)
      else (some (boolExpr true), [c])
    | none => (C.flag (CmdExt.readVars c), [c] ++ clear)

/-- The command at which a run stops: the choice of a value of a type variable bound nowhere,
    which has no default (`evalDefaultChoice`). -/
def stopCmd : Command :=
  .cmd (.init ⟨"$__stop", ()⟩ (.forAll [] (.ftvar "$__stop")) .nondet #[])

/-- `stopCmd` as a statement. -/
def stopStmt : Statement := .cmd stopCmd

/-- A stop under the condition `k`. -/
def checkStmts : Option Expression.Expr → List Statement
  | some e => [.ite (.det e) [stopStmt] [] #[]]
  | none => []

mutual
/-- The rewrite of a statement within the blocks labelled `labels`. -/
def ChoiceCtx.rwStmt (C : ChoiceCtx) (labels : List String) : Statement → List Statement
  | .cmd c => let (k, cs) := C.rwCmd c; checkStmts k ++ cs.map .cmd
  | .block l b md => [.block l (C.rwStmts (l :: labels) b) md]
  | .ite g t e md =>
    checkStmts (C.depG g) ++ [.ite g (C.rwStmts labels t) (C.rwStmts labels e) md]
  | .loop g m inv b md =>
    let k := checkStmts (C.depG g)
    k ++ [.loop g m inv (C.rwStmts labels b ++ k) md]
  | .exit l md =>
    (if labels.contains l then [] else checkStmts (C.postDep)) ++ [.exit l md]

/-- The rewrite of a statement list within the blocks labelled `labels`. -/
def ChoiceCtx.rwStmts (C : ChoiceCtx) (labels : List String) : List Statement → List Statement
  | [] => []
  | s :: ss => C.rwStmt labels s ++ C.rwStmts labels ss
end

/-- A CFG block. -/
abbrev Block := BasicBlock String Command Expression

/-- The blocks that run the groups `items` (a stop condition, then commands) from the label
    `cur` and end with `tail`: each condition ends a block with a jump to `base$stopk`, which
    stops the run (`stopCmd`), or to the next block `base$gok`. -/
def splitBlock (base : String) (md : MetaData Expression) (tail : TransferCmd String Expression) :
    Nat → String → List Command → List (Option Expression.Expr × List Command) →
    List (String × Block)
  | _, cur, acc, [] => [(cur, { cmds := acc, transfer := tail, md })]
  | k, cur, acc, (none, cs) :: rest => splitBlock base md tail k cur (acc ++ cs) rest
  | k, cur, acc, (some e, cs) :: rest =>
    let s := s!"{base}$stop{k}"
    let n := s!"{base}$go{k}"
    (cur, { cmds := acc, transfer := .goto (.det e) s n md, md }) ::
    (s, { cmds := [stopCmd], transfer := .goto (.det (boolExpr true)) n n md, md }) ::
    splitBlock base md tail (k + 1) n cs rest

/-- The rewrite of a CFG block. -/
def ChoiceCtx.rwBlock (C : ChoiceCtx) (lbl : String) (blk : Block) : List (String × Block) :=
  let chk := match blk.transfer with
    | .goto g _ _ _ => C.depG g
    | .finish _ => C.postDep
  splitBlock lbl blk.md blk.transfer 0 lbl [] (blk.cmds.map C.rwCmd ++ [(chk, [])])

/-- The variables of `cs` that may hold a picked value, from the variables `seed`: those a choice
    writes, those an assignment writes from such a variable or from an application whose value
    Core may leave unspecified (`ChoiceCtx.unspecOf`), and the targets of calls. -/
def ghostVars (C : ChoiceCtx) (cs : List Command) (seed : VarSet) : VarSet :=
  let step (G : VarSet) : VarSet := cs.foldl (fun G c => match c with
    | .cmd (.init x _ .nondet _) | .cmd (.set x .nondet _) => G.insert x
    | .cmd (.init x _ (.det e) _) | .cmd (.set x (.det e) _) =>
      if (exprVars e).any G.contains || (C.unspecOf unspecDepth [] e).isSome then G.insert x else G
    | .call _ _ args _ => G.insertMany (CallArg.getLhs args)
    | _ => G) G
  let rec go : Nat → VarSet → VarSet
    | 0, G => G
    | n + 1, G => let G' := step G; if G'.size == G.size then G else go n G'
  go (cs.length + 2) seed

/-- The datatypes of `prog` with one constructor and no type parameters (`Records`). -/
def recordsOf (prog : Program) : Records :=
  prog.decls.foldl (fun R d => match d with
    | .type (.data dts) _ => dts.foldl (fun R dt => match dt.typeArgs, dt.constrs with
      | [], [c] =>
        let fs := c.args.map fun (f, t) => (f.name, t)
        { byType := R.byType.insert dt.name (c.name.name, fs),
          byCtor := R.byCtor.insert c.name.name dt.name,
          byField := fs.zipIdx.foldl (fun m ((f, _), j) =>
            let n := dt.name ++ ".." ++ f
            (m.insert n (dt.name, j)).insert (n ++ "!") (dt.name, j)) R.byField }
      | _, _ => R) R
    | _ => R) {}

/-- `C` for the body of `p` with the datatypes `recs`: the types of the variables of `p` and
    those with tracked maps (`Records.posOf`). -/
def ChoiceCtx.withMaps (C : ChoiceCtx) (recs : Records) (p : Procedure) : ChoiceCtx :=
  let tys := p.header.inputs.toList ++ p.header.outputs.toList ++ (bodyCmds p.body).filterMap fun
    | .cmd (.init x (.forAll [] ty) _ _) => some (x, ty)
    | _ => none
  { C with recs, varTy := Std.HashMap.ofList tys,
           mapVars := Std.HashSet.ofList (tys.filterMap fun (x, ty) =>
             if (recs.posOf ty).isEmpty then none else some x) }

/-- The context of the rewrite of `p`, with no ghosts. -/
def ctxOf (dflt : Expression.Ty → Option Expression.Expr) (callee : String → Option Procedure)
    (fns : FnBodies) (mode : CallMode)
    (evalsAssumes : Bool) (exports : String → List (Expression.Ident × Expression.Ident))
    (p : Procedure) : ChoiceCtx :=
  let post := p.spec.postconditions.values.map (·.expr)
  { dflt, callee, fns, mode, evalsAssumes, ghosts := ∅, post, same := ∅, exports }

/-- The pairs of distinct variables that an equality in `e` compares, under the substitution `σ`
    of parameters by arguments, with the functions with a body inlined up to `n` levels deep, as
    `ChoiceCtx.depOf` reads them. -/
def ChoiceCtx.eqsOf (C : ChoiceCtx) : Nat → List (Expression.Ident × Expression.Expr) →
    Expression.Expr → List (Expression.Ident × Expression.Ident)
  | 0, _, _ => []
  | n + 1, σ, e =>
    match e with
    | .read _ x _ => match σ.lookup x with
      | some a => C.eqsOf n [] a
      | none => []
    | .eq _ a b =>
      let own := match (valOf σ a).bind readOf, (valOf σ b).bind readOf with
        | some x, some y => if x == y then [] else [samePair x y]
        | _, _ => []
      own ++ C.eqsOf n σ a ++ C.eqsOf n σ b
    | .ite _ c t f => C.eqsOf n σ c ++ C.eqsOf n σ t ++ C.eqsOf n σ f
    | _ => match opApp e with
      | some (o, as) =>
        let inl := match C.fnAt o (opTyOf e), as.mapM (valOf σ) with
          | some (ps, body), some vs =>
            if ps.length == vs.length then C.eqsOf n (ps.zip vs) body else []
          | _, _ => []
        inl ++ as.flatMap (C.eqsOf n σ ·)
      | none => []

/-- The pairs that the checks of `cs` and the postconditions compare (`ChoiceCtx.eqsOf`). -/
def ChoiceCtx.seeds (C : ChoiceCtx) (cs : List Command) :
    List (Expression.Ident × Expression.Ident) :=
  C.post.flatMap (C.eqsOf 8 []) ++ cs.flatMap fun
    | .cmd (.event k _ b _) => if k == .assume && !C.evalsAssumes then [] else C.eqsOf 8 [] b
    | .call n _ args _ => match C.callee n with
      | some p =>
        let σ := (p.header.inputs.keys.zip (CallArg.inputArgs args)).map fun (x, a) => match a with
          | .inArg e => (x, e)
          | .inoutArg y | .outArg y => (x, HasFvar.mkFvar y)
        p.spec.preconditions.values.flatMap fun c => C.eqsOf 8 σ c.expr
      | none => []
    | _ => []

/-- The pairs of `ChoiceCtx.same` for the commands `cs` from `seed`, closed under copies: with a
    pair of `x` and `z`, an assignment `x := y` adds the pair of `y` and `z`, and a call that runs
    a body with the target `x` of its output `r` adds, for each input-only parameter `m` with an
    argument variable `y`, the pair of `y` and `z`; such a call needs its callee to return the
    ghost of `r` and `m` (the second result). -/
def ChoiceCtx.samePairs (C : ChoiceCtx) (cs : List Command)
    (seed : List (Expression.Ident × Expression.Ident)) :
    Std.HashSet (Expression.Ident × Expression.Ident) ×
      List (String × Expression.Ident × Expression.Ident) :=
  let edges := cs.flatMap fun c => match c with
    | .cmd (.init x _ (.det e) _) | .cmd (.set x (.det e) _) =>
      ((readOf e).map fun y => (x, y, (none : Option (String × _ × _)), ([] : List _))).toList
    | .call n _ args _ => match C.callee n with
      | some p =>
        if !C.runsBody n then [] else
        let lhs := CallArg.getLhs args
        let ins := p.header.inputs.keys.zip (CallArg.inputArgs args)
        (p.header.outputs.keys.zip lhs).flatMap fun (r, t) => (inOnly p).filterMap fun m =>
          match ins.lookup m with
          | some (.inArg e) =>
            ((readOf e).filter (!lhs.contains ·)).map fun y => (t, y, some (n, r, m), lhs)
          | _ => none
      | none => []
    | _ => []
  let partnersIn (S : Std.HashSet (Expression.Ident × Expression.Ident)) (x : Expression.Ident) :=
    S.toList.filterMap fun (a, b) => if a == x then some b else if b == x then some a else none
  let step (S : Std.HashSet (Expression.Ident × Expression.Ident)) := edges.foldl
    (fun S (x, y, _, ex) => (partnersIn S x).foldl (fun S z =>
      if ex.contains z || z == y then S else S.insert (samePair y z)) S) S
  let rec go : Nat → Std.HashSet (Expression.Ident × Expression.Ident) →
      Std.HashSet (Expression.Ident × Expression.Ident)
    | 0, S => S
    | k + 1, S => let S' := step S; if S'.size == S.size then S else go k S'
  let S := go 64 (Std.HashSet.ofList seed)
  (S, edges.filterMap fun (x, _, nd, ex) =>
    nd.filter fun _ => (partnersIn S x).any (!ex.contains ·))

/-- Whether a command blocks every run: an `assume false`. -/
def blocksCmd : Command → Bool
  | .cmd (.event .assume _ (.const _ (.boolConst false)) _) => true
  | _ => false

/-- Whether a command reports nothing: neither an `assert`, a `cover` nor a call. -/
def silentCmd : Command → Bool
  | .cmd (.event .assume _ _ _) => true
  | .cmd (.event _ _ _ _) => false
  | .call .. => false
  | _ => true

/-- Whether the commands `cs` block every run that reaches them before it reports anything. -/
def blocksCmds : List Command → Bool
  | [] => false
  | c :: cs => blocksCmd c || (silentCmd c && blocksCmds cs)

/-- Whether the statements `ss` block every run that reaches them before it reports anything. -/
def blocksStmts : List Statement → Bool
  | [] => false
  | .cmd c :: ss => blocksCmd c || (silentCmd c && blocksStmts ss)
  | .ite _ t e _ :: _ => blocksStmts t && blocksStmts e
  | _ => false

/-- `c` assigning the value `b` instead of a choice, when `c` is a choice of `x`. -/
def fixChoice (x : Expression.Ident) (b : Bool) : Command → Option Command
  | .cmd (.set y .nondet md) =>
    if y == x then some (.cmd (.set y (.det (boolExpr b)) md)) else none
  | .cmd (.init y ty .nondet md) =>
    if y == x then some (.cmd (.init y ty (.det (boolExpr b)) md)) else none
  | _ => none

/-- The command `c` before a guard `g` that selects its first branch when it holds: `c` itself
    when `g` is `*`, and when `g` reads a variable `x` alone and `c` chooses `x`, `c` assigning
    `toFirst` to `x`; `none` otherwise. -/
def pruneGuard (toFirst : Bool) (c : Option Command) (g : ExprOrNondet Expression) :
    Option (Option Command) :=
  match g, c with
  | .nondet, _ => some c
  | .det (.read _ x _), some c => (fixChoice x toFirst c).map some
  | _, _ => none

/-- Whether the statements `ss` are `assume`s only, which do nothing in a run that ignores
    `assume`s. -/
def inertStmts : List Statement → Bool
  | [] => true
  | .cmd (.cmd (.event .assume _ _ _)) :: ss => inertStmts ss
  | _ => false

/-- In a run that ignores `assume`s, `if g then t else e` as a conditional that does nothing when
    both branches are `assume`s only (`inertStmts`): each branch then does nothing, whatever the
    guard, and the choice before it stays. -/
def pruneIteIgn (t e : List Statement) (md : MetaData Expression) : Option Statement :=
  if inertStmts t && inertStmts e then some (.ite (.det (boolExpr true)) [] [] md) else none

/-- `if g then t else e`, after the command `c`, as a conditional that runs the branch of the two
    that does not block every run before it reports anything (`blocksStmts`), with `c` before it
    (`pruneGuard`), when that applies. -/
def pruneIte (c : Option Command) (g : ExprOrNondet Expression) (t e : List Statement)
    (md : MetaData Expression) : Option (Option Command × Statement) :=
  if blocksStmts t && !blocksStmts e then
    (pruneGuard false c g).map fun c' => (c', .ite (.det (boolExpr true)) e [] md)
  else if blocksStmts e && !blocksStmts t then
    (pruneGuard true c g).map fun c' => (c', .ite (.det (boolExpr true)) t [] md)
  else none

/-- `ss` with `pruneIte` applied to each of its conditionals and the command before it; in a run
    that ignores `assume`s (`ign`), `pruneIteIgn` instead. -/
def pruneList (ign : Bool) : List Statement → List Statement
  | [] => []
  | .cmd c :: r@(.ite g t e md :: ss) =>
    if ign then .cmd c :: pruneList ign r else
    match pruneIte (some c) g t e md with
    | some (c', s) => (c'.map .cmd).toList ++ s :: pruneList ign ss
    | none => .cmd c :: pruneList ign r
  | .ite g t e md :: ss =>
    match (if ign then pruneIteIgn t e md else (pruneIte none g t e md).map (·.2)) with
    | some s => s :: pruneList ign ss
    | none => .ite g t e md :: pruneList ign ss
  | s :: ss => s :: pruneList ign ss

mutual
/-- `s` with `pruneList ign` applied to each statement list it contains. -/
def pruneStmt (ign : Bool) : Statement → Statement
  | .block l b md => .block l (pruneList ign (pruneStmts ign b)) md
  | .ite g t e md => .ite g (pruneList ign (pruneStmts ign t)) (pruneList ign (pruneStmts ign e)) md
  | .loop g m inv b md => .loop g m inv (pruneList ign (pruneStmts ign b)) md
  | s => s

/-- `pruneStmt ign` over a statement list. -/
def pruneStmts (ign : Bool) : List Statement → List Statement
  | [] => []
  | s :: ss => pruneStmt ign s :: pruneStmts ign ss
end

/-- The labels of the blocks of `g` from which every run blocks before it reports anything: a
    block whose commands block (`blocksCmds`), or whose commands report nothing and whose
    successors all are such blocks. -/
def blockedLabels (g : Core.DetCFG) : Std.HashSet String :=
  let step (B : Std.HashSet String) : Std.HashSet String := g.blocks.foldl (fun B (l, blk) =>
    if blocksCmds blk.cmds then B.insert l
    else match blk.transfer with
      | .goto _ lt lf _ =>
        if blk.cmds.all silentCmd && B.contains lt && B.contains lf then B.insert l else B
      | .finish _ => B) B
  let rec go : Nat → Std.HashSet String → Std.HashSet String
    | 0, B => B
    | n + 1, B => let B' := step B; if B'.size == B.size then B else go n B'
  go (g.blocks.length + 1) {}

/-- The CFG block `blk` jumping to `keep` only, with its last command `c` before it, when its
    guard selects `keep` (its first target when `toFirst` holds) by `pruneGuard`. -/
def pruneJump (blk : Block) (toFirst : Bool) (keep : String) : Block :=
  match blk.transfer with
  | .goto g _ _ md =>
    match pruneGuard toFirst blk.cmds.getLast? g with
    | some c =>
      { blk with cmds := blk.cmds.dropLast ++ c.toList,
                 transfer := .goto (.det (boolExpr true)) keep keep md }
    | none => blk
  | .finish _ => blk

/-- `p` where each branch on a choice into code that blocks every run before it reports
    anything (`pruneList`, `blockedLabels`) is replaced by the other side, with the choice fixed
    to the value that selects it (`pruneGuard`): every run blocks on the removed side, so the
    choice has no other value in a run that reports anything. In a run that ignores `assume`s
    (`ign`), no run blocks there: a structured conditional whose branches are both `assume`s only
    does nothing, and its choice stays (`pruneIteIgn`); a CFG is kept. -/
def pruneBlocked (ign : Bool) (p : Procedure) : Procedure :=
  match p.body with
  | .structured ss o => { p with body := .structured (pruneList ign (pruneStmts ign ss)) o }
  | .cfg g o =>
    if ign then p else
    let B := blockedLabels g
    let blocks := g.blocks.map fun (l, blk) => (l, match blk.transfer with
      | .goto _ lt lf _ =>
        if B.contains lt && !B.contains lf then pruneJump blk false lf
        else if B.contains lf && !B.contains lt then pruneJump blk true lt
        else blk
      | .finish _ => blk)
    { p with body := .cfg { g with blocks } o }
  | .abstract => p

/-- The body of `p` with its choices resolved (`ChoiceCtx.rwStmts`, `ChoiceCtx.rwBlock`), its
    ghosts declared at its start (for a CFG, in a fresh block that jumps to its entry, so that a
    jump back to the entry does not declare them again), except those of its outputs and
    input-only parameters when
    `ghosted` holds (they are parameters of `ghostedProc`): set for its output-only parameters,
    unset for the others; the ghosts `sameOf` (`ChoiceCtx.samePairs`) and the variables that
    receive those its calls return (`retOf`) start unset; the ghost maps `knownOf` of its variables
    with tracked maps under the datatypes `recs`, but for those parameters, mark every key; the
    ghosts of `old x` for each inout parameter `x` start as copies of those of `x`, so that a
    postcondition that reads `old x` reads whether `x` held a picked value on entry. -/
def resolveBody (dflt : Expression.Ty → Option Expression.Expr)
    (callee : String → Option Procedure)
    (fns : FnBodies) (mode : CallMode)
    (evalsAssumes : Bool) (exports : String → List (Expression.Ident × Expression.Ident))
    (ghosted : Bool) (p : Procedure) (recs : Records := {})
    (unspec : Option UnspecFn := none) (decide : Expression.Expr → Option Bool := fun _ => none) : Procedure.Body :=
  let C := { (ctxOf dflt callee fns mode evalsAssumes exports p).withMaps recs p with unspec, decide }
  let cs := bodyCmds p.body
  let params := p.header.outputs.keys ++ inOnly p
  let ex := if ghosted then (exports p.header.name.name).map fun (r, m) => samePair r m else []
  -- `old x` of an inout parameter `x` reads the value `x` had on entry: its ghosts start as
  -- copies of those of `x` (`oldDecls`).
  let olds : List (Expression.Ident × Lambda.LMonoTy) := p.header.getInoutParams.toList
  let oldOf (x : Expression.Ident) : Expression.Ident := CoreIdent.mkOld x.name
  let inouts : List Expression.Ident := p.header.getInoutParams.keys
  let oldNames : List Expression.Ident := inouts.map oldOf
  let C := { C with
    mapVars := C.mapVars.insertMany ((inouts.filter C.mapVars.contains).map oldOf)
    varTy := olds.foldl (fun m (q : Expression.Ident × Lambda.LMonoTy) =>
      m.insert (oldOf q.1) q.2) C.varTy }
  let C := { C with
    ghosts := ghostVars C cs (Std.HashSet.ofList (params ++ oldNames ++ C.mapVars.toList)),
    same := (C.samePairs cs (C.seeds cs ++ ex)).1 }
  let outOnly := p.header.getOutputOnlyParams.keys
  let own := C.ghosts.toList.filter fun x =>
    !(ghosted && params.contains x) && !oldNames.contains x
  let bool (x : Expression.Ident) (b : Bool) : Command :=
    .cmd (.init x (.forAll [] .bool) (.det (boolExpr b)) #[])
  let rets := cs.flatMap fun
    | .call n _ _ _ => if C.runsBody n then (C.exports n).map fun (r, m) => retOf n r m else []
    | _ => []
  let decls : List Command := own.map (fun x => bool (ghostOf x) (outOnly.contains x)) ++
    (C.same.toList.filter (!ex.contains ·)).map (fun (a, b) => bool (sameOf a b) false) ++
    ex.map (fun (a, b) => .cmd (.set (sameOf a b) (.det (boolExpr false)) #[])) ++
    rets.eraseDups.map (bool · false) ++
    (C.mapVars.toList.filter fun x =>
      !(ghosted && params.contains x) && !oldNames.contains x).flatMap fun x =>
      ((C.varTy.get? x).map recs.posOf).getD [] |>.zipIdx.map fun (t, i) =>
        .cmd (.init (knownOf x i) (.forAll [] (boolCells t)) (.det (boolMapE t true)) #[])
  let oldDecls : List Command := olds.flatMap fun (x, ty) =>
    (if C.ghosts.contains x then
      [.cmd (.init (ghostOf (oldOf x)) (.forAll [] .bool) (.det (HasFvar.mkFvar (ghostOf x))) #[])]
    else []) ++
    (if C.mapVars.contains x then (recs.posOf ty).zipIdx.map fun (t, i) =>
      .cmd (.init (knownOf (oldOf x) i) (.forAll [] (boolCells t))
        (.det (HasFvar.mkFvar (knownOf x i))) #[])
    else [])
  -- The variables `nextOf` of the assignments whose ghosts no order serves (`assignGhosts`).
  let nexts : List Command := (cs.flatMap fun
    | .cmd (.init x _ (.det e) _) | .cmd (.set x (.det e) _) => C.unordered x e
    | _ => []).foldl (fun (acc : List Command × Std.HashSet String) (y, _, t, v) =>
      if acc.2.contains y.name then acc
      else (acc.1 ++ [.cmd (.init (nextOf y) (.forAll [] t) (.det v) #[])], acc.2.insert y.name))
    ([], {}) |>.1
  let decls := decls ++ oldDecls ++ nexts
  match p.body with
  | .structured ss o =>
    .structured (decls.map .cmd ++ C.rwStmts [] ss ++ checkStmts (C.postDep)) o
  | .cfg g o =>
    let blocks := g.blocks.flatMap fun (lbl, blk) => C.rwBlock lbl blk
    if decls.isEmpty then .cfg { g with blocks } o else
    let pre := ((List.range (g.blocks.length + 1)).map (s!"{g.entry}$decls{·}")).find?
      (fun l => !g.blocks.any (·.1 == l)) |>.getD g.entry
    .cfg { entry := pre, blocks := (pre, { cmds := decls, transfer := .jump g.entry }) :: blocks } o
  | .abstract => .abstract

/-- The copy of `p`, named `ghostedName`, that also takes the ghost of each input-only parameter,
    after the inputs, and returns the ghost of each output, after the outputs, then the ghosts
    `sameOf` of the pairs `exports` lists for it, and the ghost maps `knownOf` of its input-only
    parameters and of its outputs with tracked maps under the datatypes `recs` after those: its
    calls pass whether each input-only argument may depend on a picked value, and the ghosts of
    their targets, which its output-only parameters start from as the outputs do from the
    targets. -/
def ghostedProc (dflt : Expression.Ty → Option Expression.Expr)
    (callee : String → Option Procedure)
    (fns : FnBodies) (mode : CallMode)
    (evalsAssumes : Bool) (exports : String → List (Expression.Ident × Expression.Ident))
    (p : Procedure) (recs : Records := {})
    (unspec : Option UnspecFn := none) (decide : Expression.Expr → Option Bool := fun _ => none) : Procedure :=
  let ghost (xs : List Expression.Ident) := xs.map fun x => (ghostOf x, (.bool : Lambda.LMonoTy))
  let same := (exports p.header.name.name).map fun (r, m) => (sameOf r m, (.bool : Lambda.LMonoTy))
  let known (xs : List (Expression.Ident × Lambda.LMonoTy)) := xs.flatMap fun (x, ty) =>
    (recs.posOf ty).zipIdx.map fun (t, i) => (knownOf x i, boolCells t)
  let inOnlyTys := p.header.inputs.toList.filter fun (x, _) => (inOnly p).contains x
  let inputs := ListMap.ofList (p.header.inputs.toList ++ ghost (inOnly p) ++ known inOnlyTys)
  let outputs := ListMap.ofList (p.header.outputs.toList ++ ghost p.header.outputs.keys ++ same ++
    known p.header.outputs.toList)
  { p with header := { p.header with name := ⟨ghostedName p.header.name.name, ()⟩, inputs,
                                     outputs },
           body := resolveBody dflt callee fns mode evalsAssumes exports true p recs unspec decide }

/-- For each procedure, the pairs of an output and an input-only parameter whose ghost `sameOf`
    some call of its copy needs (`ChoiceCtx.samePairs`), from a pass over all procedures repeated
    up to 16 times. Each pass only adds pairs, so a table cut short at 16 passes has fewer
    `sameOf` facts and more runs stop; it never gives a wrong verdict. -/
def exportsOf (dflt : Expression.Ty → Option Expression.Expr) (callee : String → Option Procedure)
    (fns : FnBodies) (mode : CallMode)
    (evalsAssumes : Bool) (procs : List Procedure) :
    Std.HashMap String (List (Expression.Ident × Expression.Ident)) :=
  let pass (ex : Std.HashMap String (List (Expression.Ident × Expression.Ident))) :=
    procs.foldl (fun acc p =>
      let own := (ex.getD p.header.name.name []).map fun (r, m) => samePair r m
      let C := ctxOf dflt callee fns mode evalsAssumes (ex.getD · []) p
      let cs := bodyCmds p.body
      (C.samePairs cs (C.seeds cs ++ own)).2.foldl (fun acc (n, r, m) =>
        let l := acc.getD n []
        if l.contains (r, m) then acc else acc.insert n (l ++ [(r, m)])) acc) ex
  let size (ex : Std.HashMap String (List (Expression.Ident × Expression.Ident))) :=
    ex.fold (fun k _ l => k + l.length) 0
  let rec go : Nat → Std.HashMap String (List (Expression.Ident × Expression.Ident)) →
      Std.HashMap String (List (Expression.Ident × Expression.Ident))
    | 0, ex => ex
    | k + 1, ex => let ex' := pass ex; if size ex' == size ex then ex else go k ex'
  go 16 {}

/-- The names that the `init`s of `cs` declare at more than one type. -/
private def multiTypedNames (cs : List Command) : Std.HashSet Expression.Ident :=
  let tys := cs.foldl (init := (∅ : Std.HashMap Expression.Ident (List Expression.Ty))) fun m c =>
    match c with
    | .cmd (.init x ty _ _) => m.alter x fun
      | none => some [ty]
      | some l => some (if l.contains ty then l else ty :: l)
    | _ => m
  tys.fold (init := ∅) fun s x l => if l.length > 1 then s.insert x else s

mutual
/-- `ss` with each `init` of a name of `amb` declaring a fresh name, the first `x$d<j>` not in
    `used` (`Strata.Name.firstUntaken`; at most `used.size` names are in `used`, so `used.size + 1`
    tries find one), which the statements in its scope read and write instead (`σ`,
    `ShadowingBinders.renameCommand`); `used` with the fresh names added. -/
private def renameMultiTypedStmts (amb : Std.HashSet Expression.Ident) (used : Std.HashSet String)
    (σ : List (String × String)) : List Statement → Std.HashSet String × List Statement
  | [] => (used, [])
  | .cmd (.cmd (.init x ty e md)) :: ss =>
    let e' := e.map (ShadowingBinders.renameExpr σ)
    if amb.contains x then
      let x' := Strata.Name.firstUntaken used.contains (fun j => x.name ++ "$d" ++ toString j)
        (used.size + 1) 0
      let (u, ss') := renameMultiTypedStmts amb (used.insert x') ((x.name, x') :: σ) ss
      (u, .cmd (.cmd (.init ⟨x', x.metadata⟩ ty e' md)) :: ss')
    else
      let (u, ss') := renameMultiTypedStmts amb used σ ss
      (u, .cmd (.cmd (.init x ty e' md)) :: ss')
  | s :: ss =>
    let (u₁, s') := renameMultiTypedStmt amb used σ s
    let (u₂, ss') := renameMultiTypedStmts amb u₁ σ ss
    (u₂, s' :: ss')

/-- `renameMultiTypedStmts` of one statement other than an `init`. -/
private def renameMultiTypedStmt (amb : Std.HashSet Expression.Ident) (used : Std.HashSet String)
    (σ : List (String × String)) : Statement → Std.HashSet String × Statement
  | .cmd c => (used, .cmd (ShadowingBinders.renameCommand σ c))
  | .block l b md => let (u, b') := renameMultiTypedStmts amb used σ b; (u, .block l b' md)
  | .ite g t e md =>
    let (u₁, t') := renameMultiTypedStmts amb used σ t
    let (u₂, e') := renameMultiTypedStmts amb u₁ σ e
    (u₂, .ite (g.map (ShadowingBinders.renameExpr σ)) t' e' md)
  | .loop g m inv b md =>
    let (u, b') := renameMultiTypedStmts amb used σ b
    let r := ShadowingBinders.renameExpr σ
    (u, .loop (g.map r) (m.map r) (inv.map fun (l, i) => (l, r i)) b' md)
  | .exit l md => (used, .exit l md)
end

/-- `p` with each declaration of a name that its structured body declares at more than one type
    (`multiTypedNames`) renamed to a fresh name (`renameMultiTypedStmts`). The fresh names avoid
    every name the procedure uses. Names declared at one type keep their names, so a run of a
    procedure without such a name is unchanged.

    Why: `ChoiceCtx.withMaps` records one type per variable name. After the renaming each
    declaration has its own name, so it gets the ghosts of its own type.

    A CFG body is left as it is because it cannot have such a name: the CFG type check
    (`checkInitTypesAgree`) rejects a procedure whose blocks declare a local at two types. -/
def renameMultiTyped (p : Procedure) : Procedure :=
  match p.body with
  | .structured ss o =>
    let amb := multiTypedNames (bodyCmds p.body)
    if amb.isEmpty then p else
      let used : Std.HashSet String := Std.HashSet.ofList (ShadowingBinders.procNames p)
      { p with body := .structured (renameMultiTypedStmts amb used [] ss).2 o }
  | _ => p

/-- `prog` with `pruneBlocked ign` applied to each procedure. -/
def pruneProgram (ign : Bool) (prog : Program) : Program :=
  { prog with decls := prog.decls.map fun
      | .proc p md => .proc (pruneBlocked ign p) md
      | d => d }

/-- `prog` with the branches into code that blocks every run removed (`pruneBlocked`), and the
    choices of each procedure body resolved for runs in mode `mode`, with the defaults `dflt`,
    that evaluate the conditions of `assume`s when `evalsAssumes` holds, with the datatypes of
    `prog` (`recordsOf`, `resolveBody`), and the copy `ghostedProc` of each procedure whose body a
    call runs in mode `mode`, which the calls of the result call. The body of a function is taken
    from `body` when it gives one (the factory's, whose operators the type check annotated, so
    that a condition copied from it evaluates), else from its declaration. -/
def resolveChoices (dflt : Expression.Ty → Option Expression.Expr) (mode : CallMode)
    (evalsAssumes : Bool) (prog : Program)
    (unspec : Option UnspecFn := none) (decide : Expression.Expr → Option Bool := fun _ => none)
    (body : String → Option Expression.Expr := fun _ => none) : Program :=
  let prog := { prog with decls := prog.decls.map fun
    | .proc p md => .proc (renameMultiTyped (pruneBlocked (!evalsAssumes) p)) md
    | d => d }
  let callee := fun n => Program.Procedure.find? prog ⟨n, ()⟩
  let fnTable : Std.HashMap String (List Expression.Ident × Expression.Expr × Lambda.LMonoTy) :=
    prog.decls.foldl (fun m d => match d with
      | .func f _ => match f.body with
        | some b => if f.isRecursive then m else
          m.insert f.name.name ((f.inputs.keys, (body f.name.name).getD b,
            .mkArrow' f.output f.inputs.values))
        | none => m
      | _ => m) {}
  let fns := fun n => fnTable.get? n
  let procs := prog.decls.filterMap fun
    | .proc p _ => some p
    | _ => none
  let exTable := exportsOf dflt callee fns mode evalsAssumes procs
  let exports := fun n => exTable.getD n []
  let recs := recordsOf prog
  { prog with decls := prog.decls.flatMap fun
      | .proc p md =>
        .proc { p with
          body := resolveBody dflt callee fns mode evalsAssumes exports false p recs unspec decide } md ::
        (if mode.runsContract p.body then [] else
          [.proc (ghostedProc dflt callee fns mode evalsAssumes exports p recs unspec decide) md])
      | d => [d] }

end -- public section

end Program
end Core
