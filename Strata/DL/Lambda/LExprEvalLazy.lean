/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.LExprEval

/-! # `eval` with the fuel stability of a call read off its body

`LExpr.evalLazy` computes the terms `LExpr.eval` computes (`evalLazy_fst`, in
`LExprEvalLazyProps`). At a call whose body it inlines, `eval` marks the result as not fuel-stable
when some argument's result is not, whether or not the body reads that argument; `evalLazy` takes
the flag of the body's own evaluation, in which an argument's result lowers the flag only where
the body reads it. -/

namespace Lambda
open Std (ToFormat Format format)
open Strata.DL.Util (FuncAttr)

public section

namespace LExpr

variable {TBase : LExprParams} [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta]
  [Traceable EvalProvenance TBase.Metadata]
variable {L S : Type} [LocShape TBase.mono L TBase.IDMeta] [LawfulLocShape TBase.mono L TBase.IDMeta]
  [LocEnv TBase L S] [BEq L]

mutual
/-- `eval`, except at a call that inlines a body: the instance of the body at the results of the
    arguments is evaluated, and its result is taken as it is, not combined with whether every
    argument was fuel-stable. A result that is not fuel-stable, such as an application with no
    value, lowers the flag where the body reads it (`evalLazy` evaluates it again there) and not
    where the body does not, as in a branch a condition does not take. The terms are those of
    `eval` (`evalLazy_fst`). -/
def evalLazy (n : Nat) (F : FactoryG TBase L) (env : S) (e : (LExpr TBase.mono L))
    : LExpr TBase.mono L × EvalResult :=
  match n with
  | 0 =>
    -- Out of fuel, the free variables take their values from `env`, so that the
    -- result means what `e` means under `env`.
    if isValue F e then (e, .value true) else (LExpr.substFvarsFromEnv env e, .outOfFuel)
  | n' + 1 =>
    if isValue F e then
      (e, .value true)
    else
      match F.callOfLFunc e with
      | some (op_expr, args, lfunc) =>
        match shortCircuitCall? lfunc args with
        | some (a, rest, ceval) => evalShortCircuitLazy n' F env e op_expr a rest ceval
        | none =>
          let argResults := args.map (fun a => evalLazy n' F env a)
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
            -- Inline a function only if it has a body.
            let body := lfunc.body.get (by simp_all)
            match lfunc.instantiateBody? body op_expr args with
            | some inlined => evalLazy n' F env inlined
            | none => (rebuilt, .nonvalue) -- cannot happen in well-typed terms
          else
            if -- Case 1: All arguments in the function call are concrete.
              -- We can, provided a denotation function, evaluate this function
              -- call.
              args.all (isValue F) ||
              -- Case 2: Some functions (e.g. Eliminators) only require the designated
              -- arg to be a constructor
              constrArgAt (FuncAttr.findEvalIfConstr lfunc.attr) ||
              -- Case 3: Some functions (e.g. regex) only require the designated
              -- arg to be a value (e.g. a constant string)
              valueArgAt (FuncAttr.findEvalIfValue lfunc.attr) then
              match lfunc.concreteEval with
              | none =>
                -- No concrete evaluation available. The rebuilt call can still
                -- be a value: constructor applications (and partial
                -- applications) of value arguments are values (e.g.
                -- `Cons (1+1) nil` rebuilds to `Cons 2 nil`, which is a value).
                -- `isValue` alone decides value-hood; `argsAllFull` tempers
                -- the every-step-fully-reduced bit as everywhere else. A
                -- rebuilt call that is not a value is `.stuck` when its
                -- arguments are fuel-stable.
                combineEvalResValueFlag argsAllFull
                  (rebuilt, if isValue F rebuilt then .value true else .stuck)
              | some ceval =>
                match ceval rebuilt.metadata op_expr.opTy? args with
                | .some e' =>
                  combineEvalResValueFlag argsAllFull (evalLazy n' F env e')
                | .none => (rebuilt, .nonvalue)
            else
              -- At least one argument in the function call is symbolic; the
              -- call is `.stuck` when its arguments are fuel-stable.
              combineEvalResValueFlag argsAllFull (rebuilt, .stuck)
      | none =>
        -- Not a call of a factory function - go through evalCoreLazy
        evalCoreLazy n' F env e

def evalCoreLazy (n' : Nat) (F : FactoryG TBase L) (env : S) (e : LExpr TBase.mono L)
    : LExpr TBase.mono L × EvalResult :=
  match e with
  | .const _ _  => (e, .value true)
  | .op _ _ _     => (e, .nonvalue)
  | .bvar _ _     => (e, .nonvalue)
  | .read m loc _  =>
    -- Note: closed .abs terms are values; we'll be here if .abs
    -- contains free variables.
    match LocEnv.read env loc
        ((LocShape.children (T := TBase.mono) (I := TBase.IDMeta) loc).map
          (fun c => (evalLazy n' F env c).fst)) with
    | some v =>
      -- The value takes the place of the reference, so it carries the
      -- reference's root metadata, as in `substFvars`.
      let v := replaceMetadata1 m v
      (v, if isValue F v then .value true else .nonvalue)
    | none => (e, .nonvalue)
  | .abs _ _ _ _   =>
    let e' := LExpr.substFvarsFromEnv env e
    (e', if isValue F e' then .value true else .nonvalue)
  | .quant _ _ _ _ _ _ =>
    -- A quantifier is never a value (`isValue`), closed or not.
    (LExpr.substFvarsFromEnv env e, .nonvalue)
  | .app _ e1 e2 => evalAppLazy n' F env e e1 e2
  | .eq m e1 e2 => evalEqLazy n' F env m e1 e2
  | .ite m c t f => evalIteLazy n' F env m c t f

-- Both branches of a conditional whose condition is not a Boolean value are evaluated, so
-- that the recursive calls they contain are unfolded.
/-- A call of a `shortCircuit` function: evaluate the first argument `a` alone. If it
    is a value, apply `ceval` to it and the other arguments `rest` unevaluated, and
    evaluate whatever it returns. Otherwise, or if `ceval` declines, evaluate `rest`
    and rebuild the call. Each argument is evaluated at most once, so a chain such as
    `true && (z && (true && …))` takes time linear in its depth. -/
def evalShortCircuitLazy (n' : Nat) (F : FactoryG TBase L) (env : S)
    (e op_expr a : LExpr TBase.mono L) (rest : List (LExpr TBase.mono L))
    (ceval : ConcreteEvalG TBase L)
    : LExpr TBase.mono L × EvalResult :=
  let r1 := evalLazy n' F env a
  match (if isValue F r1.fst then ceval e.metadata op_expr.opTy? (r1.fst :: rest) else none) with
  | some e' => combineEvalResValueFlag r1.snd.isFull (evalLazy n' F env e')
  | none =>
    (mkApp (T := TBase.mono) e.metadata op_expr (r1.fst :: rest.map (fun x => (evalLazy n' F env x).fst)),
      .nonvalue)

def evalIteLazy (n' : Nat) (F : FactoryG TBase L) (env : S) (m: TBase.Metadata)
    (c t f : LExpr TBase.mono L) : LExpr TBase.mono L × EvalResult :=
  let cRes := evalLazy n' F env c
  let c' := cRes.fst
  match c' with
  | .true _ =>
    let (e_out, res_out) := evalLazy n' F env t
    (e_out, res_out.combineValueFlag cRes.snd.isFull)
  | .false _ =>
    let (e_out, res_out) := evalLazy n' F env f
    (e_out, res_out.combineValueFlag cRes.snd.isFull)
  | _ =>
    let tRes := evalLazy n' F env t
    let fRes := evalLazy n' F env f
    (.ite m c' tRes.fst fRes.fst,
      EvalResult.stuck.combineValueFlag
        (cRes.snd.isFull && tRes.snd.isFull && fRes.snd.isFull))

def evalEqLazy (n' : Nat) (F : FactoryG TBase L) (env : S) (m: TBase.Metadata)
    (e1 e2 : LExpr TBase.mono L) : LExpr TBase.mono L × EvalResult :=
  open LTy.Syntax in
  let r1 := evalLazy n' F env e1
  let r2 := evalLazy n' F env e2
  let e1' := r1.fst
  let e2' := r2.fst
  match eql F e1' e2' with
  | some b => (.const m (.boolConst b),
      .value (r1.snd.isFull && r2.snd.isFull))
  | none => (.eq m e1' e2', .nonvalue)

def evalAppLazy (n' : Nat) (F : FactoryG TBase L) (env : S) (e e1 e2 : LExpr TBase.mono L)
    : LExpr TBase.mono L × EvalResult :=
  let r1 := evalLazy n' F env e1
  let r2 := evalLazy n' F env e2
  let e1' := r1.fst
  let e2' := r2.fst
  let subsFull := r1.snd.isFull && r2.snd.isFull
  match e1' with
  | .abs mAbs _ _ e1' =>
    let e' := betaReduceWith (fun metaReplacementVar =>
      let newMeta := mergeMetadataForSubst mAbs e2'.metadata metaReplacementVar
      replaceMetadata1 newMeta e2') e1'
    if eqModuloMeta e e' then (e, .nonvalue)
    else
      let (e_out, res_out) := evalLazy n' F env e'
      (e_out, res_out.combineValueFlag subsFull)
  | _e =>
    -- Re-evaluate when subexpressions changed (e.g. fvar resolved to .op),
    -- so that `callOfLFunc` in `evalLazy` can recognise the rebuilt expression
    -- as a factory function call.  When nothing changed, `eqModuloMeta`
    -- short-circuits and we return immediately.
    let e' := .app e.metadata e1' e2'
    if eqModuloMeta e e' then (e, .nonvalue)
    else
      let (e_out, res_out) := evalLazy n' F env e'
      (e_out, res_out.combineValueFlag subsFull)
end

end LExpr
end -- public section
end Lambda
