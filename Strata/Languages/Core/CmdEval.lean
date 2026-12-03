/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Env
public import Strata.Languages.Core.AbstractionMarkers

public section

namespace Core
open Lambda Imperative
open Std (ToFormat Format format)

---------------------------------------------------------------------
namespace CmdEval

def eval (E : Env) (e : Expression.Expr) : Expression.Expr :=
  (Lambda.LExpr.evalWithLState E.exprEnv.config.fuel E.exprEnv e).fst

def updateError (E : Env) (e : EvalError Expression) : Env :=
  { E with error := e }

def lookupError (E : Env) : Option (EvalError Expression) :=
  E.error

def update (E : Env) (v : Expression.Ident) (ty : Expression.Ty) (e : Expression.Expr) : Env :=
  -- We typically do PE after type inference is in place, which is why we
  -- expect `ty` to be a monotype. However, if it is not, we assume -- for
  -- now -- that we are working with untyped expressions.
  -- (TODO): What are the pitfalls of this decision?
  if h : ty.isMonoType then
    E.insertInContext (v, ty.toMonoType h) e
  else
    E.insertInContext (v, none) e

def lookup (E : Env) (v : Expression.Ident) : Option Expression.TypedExpr :=
  match E.exprEnv.state.find? v with
  | some (ty, e) =>
    match ty with
    | some mty => some (e, .forAll [] mty)
    | none => some (e, .forAll ["α"] (.ftvar "α"))
  | none => none

def preprocess (E : Env) (c : Cmd Expression) (e : Expression.Expr) : Expression.Expr × Env :=
  match c with
  | .init _ _ eOpt _ =>
    -- Type checking rejects an undeclared variable in every command, `init` included
    -- (`freeVarCheck` in Core's `CmdType.lean`), so this binds something only for statement
    -- lists built without type checking.
    match eOpt with
    | .det _ => (e, E.insertFreeVarsInOldestScope e.freeVars)
    | .nondet => (e, E)
  | _ => (e, E)

def genFreeVar (E : Env) (x : Expression.Ident) (ty : Expression.Ty) : Expression.Expr × Env :=
  if h : ty.isMonoType then
    E.genFVar (x, ty.toMonoType h)
  else
    E.genFVar (x, none)

def denoteBool (e : Expression.Expr) : Option Bool :=
  Lambda.LExpr.denoteBool e

def addWarning (E : Env) (w : EvalWarning Expression) : Env :=
  { E with warnings := w :: E.warnings }

def getPathConditions (E : Env) : PathConditions Expression :=
  E.pathConditions.consume

private def findUnique (xs : List String) (label : String) (counter : Nat) : String :=
  let candidate := s!"{label}_{counter}"
  if h : xs.contains candidate then
    have : (xs.erase candidate).length < xs.length := by grind
    findUnique (xs.erase candidate) label (counter + 1)
  else
    candidate
  termination_by xs.length

private def generateUniqueLabel (pathConditions : RevPathConditions Expression)
    (baseLabel : String) : String :=
  let labels := pathConditions.scopes.flatten.map (fun e => e.name)
  if labels.contains baseLabel then
    let newLabel := findUnique labels baseLabel 1
    dbg_trace f!"⚠️ [addPathCondition] Label clash detected for \
                {baseLabel}, using unique label {newLabel}."
    newLabel
  else
    baseLabel

def addPathCondition (E : Env) (p : PathCondition Expression) : Env :=
  match p with
  | [] => E
  | entry :: prest =>
    let uniqueLabel := generateUniqueLabel E.pathConditions entry.name
    let entry' := match entry with
      | .assumption _ e md => .assumption uniqueLabel e md
      | other => other
    let new_path_conditions := E.pathConditions.prepend entry'
    let E := { E with pathConditions := new_path_conditions }
    addPathCondition E prest

def deferObligation (E : Env) (ob : ProofObligation Expression) : Env :=
  { E with deferred := E.deferred.push ob }

def continuePastAssert (E : Env) : Bool :=
  E.collectAllAssertFailures

def recordAssertFailure (E : Env) (label : String) (e : Expression.Expr)
    (md : Imperative.MetaData Expression) : Env :=
  { E with assertFailures := (label, e, md) :: E.assertFailures }

def ignoreAssume (E : Env) : Bool :=
  E.ignoreAssumes

/-- Why a condition `e` did not reduce to a Boolean, when it reads a value that a call run as its
    contract havocked (`Env.havocOrigins`): concrete execution chooses no value for it. -/
def explainUnreduced (E : Env) (e : Expression.Expr) : Option String :=
  (Lambda.LExpr.freeVars e).findSome? fun (x, _) =>
    (E.havocOrigins.find? (·.1 == x)).map fun (_, kind, proc, out) =>
      s!"it reads the value of '{out}' that the call to the {kind} procedure '{proc}' \
        havocked, which a concrete run does not choose"

/-
theorem lookupEval (E1 E2 : Env) (h : ∀x, lookup E1 x = lookup E2 x) :
  ∀ e, eval E1 e = eval E2 e := by
  intro e; induction e <;> simp_all [eval]
  case const c maybe_mty  =>
    have hc := @h c; clear h
    simp [lookup] at hc
    try repeat (split at hc); all_goals try simp_all
    repeat sorry
  repeat sorry
-/


---------------------------------------------------------------------

instance : EvalContext Expression Env where
  eval              := CmdEval.eval
  updateError       := CmdEval.updateError
  lookupError       := CmdEval.lookupError
  update            := CmdEval.update
  lookup            := CmdEval.lookup
  preprocess        := CmdEval.preprocess
  genFreeVar        := CmdEval.genFreeVar
  denoteBool        := CmdEval.denoteBool
  addWarning        := CmdEval.addWarning
  getPathConditions := CmdEval.getPathConditions
  addPathCondition  := CmdEval.addPathCondition
  deferObligation   := CmdEval.deferObligation
  continuePastAssert  := CmdEval.continuePastAssert
  recordAssertFailure := CmdEval.recordAssertFailure
  ignoreAssume        := CmdEval.ignoreAssume
  explainUnreduced    := CmdEval.explainUnreduced
  keepsTrueAssume     := isAbstractionMarker

instance instToFormatProdCmdsExpressionEnv : ToFormat (Cmds Expression × Env) where
  format arg :=
    let fcs := Imperative.formatCmds Expression arg.fst
    let fσ := format arg.snd
    format f!"Commands:{Format.line}{fcs}{Format.line}\
              State:{Format.line}{fσ}{Format.line}"

---------------------------------------------------------------------

end CmdEval

---------------------------------------------------------------------

end Core

end -- public section
