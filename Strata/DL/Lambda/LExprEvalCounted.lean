/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.LExprEval

/-! # The evaluator with a step budget

`LExpr.evalCounted` is `LExpr.eval` with a budget of steps: every call of the evaluator, on the
expression or on any subexpression it evaluates, spends one step, and the evaluation stops with
`none` when the budget is spent. The fuel of `eval` bounds the depth of the evaluation, not its
work: a recursive function such as `fib` evaluates exponentially many calls at a small depth. A
budget bounds the work, so a caller can decline an evaluation that would not finish soon.

Key definitions: `LExpr.evalCounted`.

Its agreement with `LExpr.eval` is in `LExprEvalCountedProps.lean`. -/

namespace Lambda

open Strata.DL.Util (FuncAttr)

public section

namespace LExpr

variable {TBase : LExprParams} [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta]
  [Traceable EvalProvenance TBase.Metadata]

mutual
/-- `eval n F env e` with a budget of `b` steps: the value and result `eval` gives, and the steps
    left, or `none` when the evaluation needs more than `b` steps. Each call of the evaluator, on
    `e` or on a subexpression, spends one step. -/
def evalCounted (n b : Nat) (F : @Factory TBase) (env : Env TBase) (e : LExprM TBase) :
    Option (LExprM TBase × EvalResult × Nat) :=
  match b with
  | 0 => none
  | b + 1 =>
  match n with
  | 0 =>
    if isValue F e then some (e, .value true, b)
    else some (LExpr.substFvarsFromEnv env e, .outOfFuel, b)
  | n' + 1 =>
    if isValue F e then some (e, .value true, b)
    else
      match F.callOfLFunc e with
      | some (op_expr, args, lfunc) =>
        match shortCircuitCall? lfunc args with
        | some (a, rest, ceval) => evalShortCircuitCounted n' b F env e op_expr a rest ceval
        | none =>
          match evalArgsCounted n' b F env args with
          | none => none
          | some (argResults, b) =>
          let argsAllFull := argResults.all (fun r => r.snd.isFull)
          let args := argResults.map Prod.fst
          let constrArgAt (idx : Option Nat) :=
            match idx with
            | some i => (args[i]? |>.map (isConstrApp F)).getD false
            | none => false
          let valueArgAt (idx : Option Nat) :=
            match idx with
            | some i => (args[i]? |>.map (isValue F)).getD false
            | none => false
          let rebuilt := mkApp (T := TBase.mono) e.metadata op_expr args
          if h: lfunc.body.isSome && (lfunc.attr.contains .inline ||
            constrArgAt (FuncAttr.findInlineIfConstr lfunc.attr) ||
            (FuncAttr.hasInlineIfAllValues lfunc.attr && args.all (isInlineArg F))) then
            let body := lfunc.body.get (by simp_all)
            match lfunc.instantiateBody? body op_expr args with
            | some inlined =>
              (evalCounted n' b F env inlined).map fun (v, r, b) =>
                let p := combineEvalResValueFlag argsAllFull (v, r)
                (p.1, p.2, b)
            | none => some (rebuilt, .nonvalue, b)
          else
            if args.all (isValue F) ||
              constrArgAt (FuncAttr.findEvalIfConstr lfunc.attr) ||
              valueArgAt (FuncAttr.findEvalIfValue lfunc.attr) then
              match lfunc.concreteEval with
              | none =>
                let p := combineEvalResValueFlag argsAllFull
                  (rebuilt, if isValue F rebuilt then .value true else .stuck)
                some (p.1, p.2, b)
              | some ceval =>
                match ceval rebuilt.metadata op_expr.opTy? args with
                | .some e' =>
                  (evalCounted n' b F env e').map fun (v, r, b) =>
                    let p := combineEvalResValueFlag argsAllFull (v, r)
                    (p.1, p.2, b)
                | .none => some (rebuilt, .nonvalue, b)
            else
              let p := combineEvalResValueFlag argsAllFull (rebuilt, .stuck)
              some (p.1, p.2, b)
      | none => evalCoreCounted n' b F env e
termination_by (4 * n + 4, 0)
decreasing_by all_goals (simp_wf; omega)

/-- The arguments `args` evaluated in order, as `eval n` evaluates each, with the budget `b`
    shared: the value and result of each, and the steps left. -/
def evalArgsCounted (n b : Nat) (F : @Factory TBase) (env : Env TBase) :
    List (LExprM TBase) → Option (List (LExprM TBase × EvalResult) × Nat)
  | [] => some ([], b)
  | a :: rest => do
    let (v, r, b) ← evalCounted n b F env a
    let (vs, b) ← evalArgsCounted n b F env rest
    pure ((v, r) :: vs, b)
termination_by args => (4 * n + 5, args.length)

/-- `evalCore` with a budget. -/
def evalCoreCounted (n' b : Nat) (F : @Factory TBase) (env : Env TBase) (e : LExprM TBase) :
    Option (LExprM TBase × EvalResult × Nat) :=
  match e with
  | .const _ _ => some (e, .value true, b)
  | .op _ _ _ => some (e, .nonvalue, b)
  | .bvar _ _ => some (e, .nonvalue, b)
  | .read m x _ =>
    match env x with
    | some v =>
      let v := replaceMetadata1 m v
      some (v, if isValue F v then .value true else .nonvalue, b)
    | none => some (e, .nonvalue, b)
  | .abs _ _ _ _ =>
    let e' := LExpr.substFvarsFromEnv env e
    some (e', if isValue F e' then .value true else .nonvalue, b)
  | .quant _ _ _ _ _ _ => some (LExpr.substFvarsFromEnv env e, .nonvalue, b)
  | .app _ e1 e2 => evalAppCounted n' b F env e e1 e2
  | .eq m e1 e2 => evalEqCounted n' b F env m e1 e2
  | .ite m c t f => evalIteCounted n' b F env m c t f
termination_by (4 * n' + 7, 0)
decreasing_by all_goals (simp_wf; omega)

/-- `evalShortCircuit` with a budget. -/
def evalShortCircuitCounted (n' b : Nat) (F : @Factory TBase) (env : Env TBase)
    (e op_expr a : LExprM TBase) (rest : List (LExprM TBase))
    (ceval : ConcreteEval TBase) : Option (LExprM TBase × EvalResult × Nat) := do
  let (v1, r1, b) ← evalCounted n' b F env a
  match (if isValue F v1 then ceval e.metadata op_expr.opTy? (v1 :: rest) else none) with
  | some e' =>
    let (v, r, b) ← evalCounted n' b F env e'
    let p := combineEvalResValueFlag r1.isFull (v, r)
    pure (p.1, p.2, b)
  | none =>
    let (vs, b) ← evalArgsCounted n' b F env rest
    pure (mkApp (T := TBase.mono) e.metadata op_expr (v1 :: vs.map Prod.fst), .nonvalue, b)
termination_by (4 * n' + 6, 0)
decreasing_by all_goals (simp_wf; omega)

/-- `evalIte` with a budget. -/
def evalIteCounted (n' b : Nat) (F : @Factory TBase) (env : Env TBase) (m : TBase.Metadata)
    (c t f : LExprM TBase) : Option (LExprM TBase × EvalResult × Nat) := do
  let (c', cr, b) ← evalCounted n' b F env c
  match c' with
  | .true _ =>
    let (v, r, b) ← evalCounted n' b F env t
    pure (v, r.combineValueFlag cr.isFull, b)
  | .false _ =>
    let (v, r, b) ← evalCounted n' b F env f
    pure (v, r.combineValueFlag cr.isFull, b)
  | _ =>
    let (t', rt, b) ← evalCounted n' b F env t
    let (f', rf, b) ← evalCounted n' b F env f
    pure (.ite m c' t' f',
      EvalResult.stuck.combineValueFlag (cr.isFull && rt.isFull && rf.isFull), b)
termination_by (4 * n' + 6, 0)
decreasing_by all_goals (simp_wf; omega)

/-- `evalEq` with a budget. -/
def evalEqCounted (n' b : Nat) (F : @Factory TBase) (env : Env TBase) (m : TBase.Metadata)
    (e1 e2 : LExprM TBase) : Option (LExprM TBase × EvalResult × Nat) := do
  let (e1', r1, b) ← evalCounted n' b F env e1
  let (e2', r2, b) ← evalCounted n' b F env e2
  match eql F e1' e2' with
  | some bv => pure (.const m (.boolConst bv), .value (r1.isFull && r2.isFull), b)
  | none => pure (.eq m e1' e2', .nonvalue, b)
termination_by (4 * n' + 6, 0)
decreasing_by all_goals (simp_wf; omega)

/-- `evalApp` with a budget. -/
def evalAppCounted (n' b : Nat) (F : @Factory TBase) (env : Env TBase)
    (e e1 e2 : LExprM TBase) : Option (LExprM TBase × EvalResult × Nat) := do
  let (e1', r1, b) ← evalCounted n' b F env e1
  let (e2', r2, b) ← evalCounted n' b F env e2
  let subsFull := r1.isFull && r2.isFull
  match e1' with
  | .abs mAbs _ _ e1' =>
    let e' := betaReduceWith (fun metaReplacementVar =>
      let newMeta := mergeMetadataForSubst mAbs e2'.metadata metaReplacementVar
      replaceMetadata1 newMeta e2') e1'
    if eqModuloMeta e e' then pure (e, .nonvalue, b)
    else
      let (v, r, b) ← evalCounted n' b F env e'
      pure (v, r.combineValueFlag subsFull, b)
  | _ =>
    let e' := .app e.metadata e1' e2'
    if eqModuloMeta e e' then pure (e, .nonvalue, b)
    else
      let (v, r, b) ← evalCounted n' b F env e'
      pure (v, r.combineValueFlag subsFull, b)
termination_by (4 * n' + 6, 0)
decreasing_by all_goals (simp_wf; omega)
end

end LExpr

end -- public section

end Lambda
