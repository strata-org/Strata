/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages
import all Strata.DL.Lambda.LExprWFProps

public import Strata.DL.Lambda.LState
public import Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.FactoryProps

/-! ## Partial evaluator for Lambda expressions

See function `Lambda.LExpr.eval` for the implementation.
-/

---------------------------------------------------------------------

namespace Lambda
open Std (ToFormat Format format)
open Strata.DL.Util (FuncAttr)

public section

namespace LExpr

variable {T : LExprParamsT} {TBase : LExprParams} [BEq T.TypeType] [DecidableEq T.base.Metadata] [DecidableEq TBase.IDMeta] [ToFormat T.base.Metadata]
         [Inhabited T.base.IDMeta] [Inhabited TBase.IDMeta] [DecidableEq T.base.IDMeta] [ToFormat T.base.IDMeta] [Traceable EvalProvenance TBase.Metadata]

inductive EvalProvenance
  | Original -- The metadata of the original expression
  | ReplacementVar -- The original bound variable that was replaced
  | Abstraction -- The lambda that triggered the replacement

/--
Check for boolean equality of two expressions `e1` and `e2` after erasing any
metadata.
-/
@[expose] def eqModuloMeta {L : Type} [BEq (Identifier T.base.IDMeta)] [BEq L] (e1 e2 : LExpr T L) : Bool :=
  e1.eraseMetadata == e2.eraseMetadata

/-- `EqModuloMeta α` is the single notion of "equal up to source-location metadata" on `α`,
lifted structurally so an interpreter result built from several types is compared by one
helper. For `LExpr` it is `eqModuloMeta`, i.e. equality after `eraseMetadata`; it lifts over
`Option`, products, and `Nat` (which carries no metadata). `EqModuloMeta.beq` ignores only
metadata, never a value: it is `true` exactly when the metadata-erased values are equal.
End-to-end tests should compare results with this helper rather than `==`. -/
class EqModuloMeta (α : Type _) where
  /-- Boolean equality on `α` that ignores source-location metadata. -/
  beq : α → α → Bool

instance {T : LExprParamsT} {L : Type} [BEq T.TypeType] [BEq (Identifier T.base.IDMeta)] [BEq L] : EqModuloMeta (LExpr T L) := ⟨eqModuloMeta⟩

instance {α : Type _} [EqModuloMeta α] : EqModuloMeta (Option α) where
  beq
    | none, none => true
    | some x, some y => EqModuloMeta.beq x y
    | _, _ => false

instance {α β : Type _} [EqModuloMeta α] [EqModuloMeta β] : EqModuloMeta (α × β) where
  beq p q := EqModuloMeta.beq p.1 q.1 && EqModuloMeta.beq p.2 q.2

instance : EqModuloMeta Nat where
  beq a b := a == b

/-- Element-wise comparison of lists up to source-location metadata. -/
def listEqModuloMeta {α : Type _} [EqModuloMeta α] : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => EqModuloMeta.beq x y && listEqModuloMeta xs ys
  | _, _ => false

instance {α : Type _} [EqModuloMeta α] : EqModuloMeta (List α) where
  beq := listEqModuloMeta

/-- `a =ₘ b` compares `a` and `b` up to source-location metadata (`EqModuloMeta.beq`). -/
infixl:50 " =ₘ " => EqModuloMeta.beq


/-- Three-valued `and` for `Option Bool`: `some false` if either is `some false`,
  `some true` if both are `some true`, `none` (inconclusive) otherwise. -/
def eqlCombine (o1 o2: Option Bool) :=
  match o1, o2 with
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/--
Semantic equality check for two expressions `e1` and `e2`.

Returns `some true` if provably equal, `some false` if provably not equal,
`none` if inconclusive.

This test is relatively conservative:
- Terms are equal if syntactically equal
- Syntactically different constants are not equal, unless one involves a map
  literal (or is not well typed; see `LConst.eqDecidable`), in which case `eql`
  decides nothing
- Closed lambdas of the same type are compared extensionally (i.e.
syntactically after substituting a fresh variable for the body). Note that this
does not evaluate the body, which may not be a value.
- Datatype constructor applications are compared using known injectivity
and disjointness properties of datatypes.
-/
def eql {Tb : LExprParams} {G L : Type} [BEq G] [BEq L] [DecidableEq Tb.IDMeta] [Inhabited Tb.IDMeta]
    [LocShape ⟨Tb, G⟩ L Tb.IDMeta] [LawfulLocShape ⟨Tb, G⟩ L Tb.IDMeta]
    (F : FactoryG Tb L) (e1 e2 : LExpr ⟨Tb, G⟩ L) : Option Bool :=
  -- If syntactic equality holds, so does semantic equality
  if eqModuloMeta e1 e2 then some true
  else
  -- Disproving equality is harder, we have several special cases
  match _he: e1, e2 with
  -- Case 1: Syntactic inequality of constants implies semantic inequality, except
  -- for constants involving map literals, which are not canonical (`LConst.eql`)
  | .const _ c1, .const _ c2 => LConst.eql c1 c2
  -- Case 2: Comparing Lambdas
  | .abs _ _ ty1 e1, .abs _ _ ty2 e2 =>
    if ty1 != ty2 then some false
    -- "x" is fresh, so if this gives `some b` then
    -- we have proved or disproved functional extensionality
    -- It may be inconclusive if inequality requires
    -- a specific value or if the body is not reduced
    -- E.g. λ x. if x == 0 then 1 else 2 and λ x. 2 is inconclusive
    else if e1.closed && e2.closed then
      eql F (e1.varOpen 0 ("x", ty1)) (e2.varOpen 0 ("x", ty2))
    else none
  -- Some known inequalities
  | .const _ _, .abs _ _ _ _ => some false
  | .abs _ _ _ _, .const _ _ => some false
  -- Case 3: datatype constructor applications
  | _, _ =>
    match _h1: FactoryG.callOfLFunc F e1 false, FactoryG.callOfLFunc F e2 false with
    | some (_, args1, f1), some (_, args2, f2) =>
      -- Only apply disjointness/injectivity to constructors
      if !f1.isConstr || !f2.isConstr then none
      else if f1.name.name != f2.name.name then some false
      else
      -- If all arguments are provably equal, constructor app is equal
      -- If any are not equal, then they are not equal by injectivity
      -- Otherwise, incomparable
      List.foldl (fun acc (⟨a1, _⟩, a2) =>
        eqlCombine acc (eql F a1 a2)
      ) (some true) (args1.attach.zip args2)
    | _, _ => none
  termination_by e1.sizeOf
  decreasing_by
    . rw[varOpen_sizeOf]; simp_all
    . have := FactoryG.callOfLFunc_smaller _h1; subst_vars; exact this a1 (by assumption)

/--
Values of `LExpr`s.

If `e:LExpr` is `.app`, say `e1 e2 .. en`, `e` is a value if
(1) `e1` is a constructor and `e2 .. en` are all values, or
(2) `e1` is a named function `f` (not abstraction) and `n` is less than the
    number of arguments required to run the function `f`.

A constant is a value, and so is a closed abstraction. A quantifier is never a value,
closed or not: evaluation does not decide it, and a closed quantifier of type `bool`
taken as a value would be a value of type `bool` that is neither `true` nor `false`
(`LExpr.isValue_bool_eq_boolConst`: on a factory with no constructor producing a Boolean, every
value that `typeCheckWith` types `bool` is a Boolean constant).
-/
@[expose] def isValue {Tb : LExprParams} {G L : Type} [LocShape ⟨Tb, G⟩ L Tb.IDMeta]
    [LawfulLocShape ⟨Tb, G⟩ L Tb.IDMeta] (F : FactoryG Tb L) (e : LExpr ⟨Tb, G⟩ L) : Bool :=
  match he: e with
  | .const _ _ => true
  | .abs _ _ _ _ =>
    -- We're using the locally nameless representation, which guarantees that
    -- `closed (.abs e) = closed e` (see theorem `closed_abs`).
    -- So we could simplify the following to `closed e`, but leave it as is for
    -- clarity.
    LExpr.closed e
  | .quant _ _ _ _ _ _ => false
  | e' =>
    match h: FactoryG.callOfLFunc F e true with
    | some (_, args, f) =>
      (f.isConstr || Nat.blt args.length f.inputs.length) &&
      List.all (args.attach.map (fun ⟨ x, _⟩ =>
        have : x.sizeOf < e'.sizeOf := by
          have Hsmall := FactoryG.callOfLFunc_smaller h; grind
        (isValue F x))) id
    | none => false
  termination_by e.sizeOf

/--
Arguments for which a function with the `inlineIfAllValues` attribute is
unfolded. These are the values (`isValue`) extended with closed
quantifiers, which are accepted at any depth: as the whole argument and as arguments
of constructor and partial applications. A closed quantifier is not a value
(evaluation does not decide it), but like a value it has no free variables, so
substituting it into the function body captures nothing.
-/
@[expose] def isInlineArg {Tb : LExprParams} {G L : Type} [LocShape ⟨Tb, G⟩ L Tb.IDMeta]
    [LawfulLocShape ⟨Tb, G⟩ L Tb.IDMeta] (F : FactoryG Tb L) (e : LExpr ⟨Tb, G⟩ L) : Bool :=
  match he: e with
  | .const _ _ => true
  | .abs _ _ _ _ | .quant _ _ _ _ _ _ => LExpr.closed e
  | e' =>
    match h: FactoryG.callOfLFunc F e true with
    | some (_, args, f) =>
      (f.isConstr || Nat.blt args.length f.inputs.length) &&
      List.all (args.attach.map (fun ⟨ x, _⟩ =>
        have : x.sizeOf < e'.sizeOf := by
          have Hsmall := FactoryG.callOfLFunc_smaller h; grind
        (isInlineArg F x))) id
    | none => false
  termination_by e.sizeOf

/--
Check if `e` is a constructor application.
-/
def isConstrApp {Tb : LExprParams} {G L : Type} (F : FactoryG Tb L) (e : LExpr ⟨Tb, G⟩ L) : Bool :=
  match FactoryG.callOfLFunc F e true with
  | some (_, _, f) => f.isConstr
  | none => false

/--
Check if `e` contains a binder (abstraction or quantifier) anywhere in its
structure. Used to prevent reducing equality to `false` under binders, since
syntactic inequality does not imply semantic inequality for expressions with
binders (e.g., `λx. x+1` vs `λx. 1+x`).
-/
def containsBinder {L : Type} (e : LExpr T L) : Bool :=
  match e with
  | .abs _ _ _ _ | .quant _ _ _ _ _ _ => true
  | .app _ e1 e2 | .eq _ e1 e2 => containsBinder e1 || containsBinder e2
  | .ite _ c t f => containsBinder c || containsBinder t || containsBinder f
  | _ => false

instance {L : Type} [ToFormat L] [ToFormat T.TypeType] : ToFormat (Except Format (LExpr T L)) where
  format x := match x with
              | .ok e => format e
              | .error err => err

instance {L : Type} [ToFormat L] [ToFormat T.TypeType] :
    ToFormat (Except Strata.Message (LExpr T L)) where
  format x := match x with
              | .ok e => format e
              | .error err => f!"{err.message}"

/--
A metadata merger. It will be invoked 'subst s e' is invoked, to create a new
metadata.
-/
def mergeMetadataForSubst (metaAbs metaE2 metaReplacementVar: TBase.Metadata) :=
  Traceable.combine
  [(EvalProvenance.Original,       metaE2),
    (EvalProvenance.ReplacementVar, metaReplacementVar),
    (EvalProvenance.Abstraction,    metaAbs)]

/--
Classification of partial evaluation outcome.
- `outOfFuel`: ran out of fuel before reaching a normal form.
- `value`: the result is a value (satisfies `isValue`).
  The Boolean flag `everyStepFullyReduced` records whether every recursive
  invocation of `eval` performed by the current call itself returned a
  fuel-stable result (`.value true` or `.stuck`, see `isFull`); when it is
  `true`, evaluating with more fuel gives the same result.
- `nonvalue`: evaluation terminated (not out of fuel) but the result is not a
  value.
- `stuck`: evaluation terminated at a result that is not a value, and every
  recursive invocation of `eval` it depends on returned `.value true` or `.stuck`,
  so evaluating with more fuel gives the same result (e.g. a call of a function
  with neither a body nor a concrete evaluator on values).
-/
inductive EvalResult where
  | outOfFuel
  | value (everyStepFullyReduced : Bool)
  | nonvalue
  | stuck

/-- Is `r` the result `.value true`? -/
def EvalResult.isValueTrue : EvalResult → Bool
  | .value true => true
  | _ => false

/-- Is `r` a fuel-stable result, `.value true` or `.stuck`: one that evaluating with
    more fuel does not change? -/
def EvalResult.isFull : EvalResult → Bool
  | .value true => true
  | .stuck => true
  | _ => false

/-- Is `r` a `.value _`? -/
def EvalResult.isValue : EvalResult → Bool
  | .value _ => true
  | _ => false

/-- `r` when `b` holds; otherwise `r` with its fuel stability dropped: `.value _`
    becomes `.value false` and `.stuck` becomes `.nonvalue`. -/
def EvalResult.combineValueFlag (r : EvalResult) (b : Bool) : EvalResult :=
  match r with
  | .value b' => .value (b' && b)
  | .stuck => if b then .stuck else .nonvalue
  | _ => r

@[expose] def combineEvalResValueFlag {α : Type} (b : Bool) (p : α × EvalResult) : α × EvalResult :=
  (p.fst, p.snd.combineValueFlag b)

@[simp] theorem combineEvalResValueFlag_eq_pair {α : Type} (b : Bool) (p : α × EvalResult) :
    combineEvalResValueFlag b p = (p.fst, p.snd.combineValueFlag b) := rfl

@[simp] theorem List_map_fst_map_eval {α β γ : Type} (args : List α) (g : α → β × γ) :
    List.map Prod.fst (List.map g args) = List.map (fun a => (g a).fst) args := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [ih]

@[simp] theorem List_all_snd_isValueTrue_map_eval {α β : Type} (args : List α)
    (g : α → β × EvalResult) :
    (List.map g args).all (fun r => r.snd.isValueTrue) =
    args.all (fun a => (g a).snd.isValueTrue) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- All results of `args.map g` are fuel-stable (`isFull`) iff `(g a).snd` is for every
    `a ∈ args`. -/
@[simp] theorem List_all_snd_isFull_map_eval {α β : Type} (args : List α)
    (g : α → β × EvalResult) :
    (List.map g args).all (fun r => r.snd.isFull) =
    args.all (fun a => (g a).snd.isFull) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [ih]

section EvalGeneric
variable {L S : Type} [LocShape TBase.mono L TBase.IDMeta] [LawfulLocShape TBase.mono L TBase.IDMeta]
  [LocEnv TBase L S] [BEq L]

/-- The pieces `eval` needs to evaluate a call of a `shortCircuit` function: its
    first argument, the other arguments, and the concrete evaluator. `none` when the
    function lacks the attribute or a concrete evaluator, or the call has no argument. -/
@[expose] def shortCircuitCall? (lfunc : LFuncG TBase L) (args : List (LExpr TBase.mono L)) :
    Option (LExpr TBase.mono L × List (LExpr TBase.mono L) × ConcreteEvalG TBase L) :=
  if FuncAttr.hasShortCircuit lfunc.attr then
    match args, lfunc.concreteEval with
    | a :: rest, some ceval => some (a, rest, ceval)
    | _, _ => none
  else none

mutual
/--
(Partial) evaluator for Lambda expressions w.r.t. a module, written using a fuel
argument.

The behavior of eval depends on the annotated types in expression `e` when
`e` contains an equality; see `eql`.

Currently evaluator only supports LExpr with LMonoTy because LFuncs registered
at Factory must have LMonoTy.
-/
def eval (n : Nat) (F : FactoryG TBase L) (env : S) (e : (LExpr TBase.mono L))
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
        | some (a, rest, ceval) => evalShortCircuit n' F env e op_expr a rest ceval
        | none =>
          let argResults := args.map (fun a => eval n' F env a)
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
            | some inlined => combineEvalResValueFlag argsAllFull (eval n' F env inlined)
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
                  combineEvalResValueFlag argsAllFull (eval n' F env e')
                | .none => (rebuilt, .nonvalue)
            else
              -- At least one argument in the function call is symbolic; the
              -- call is `.stuck` when its arguments are fuel-stable.
              combineEvalResValueFlag argsAllFull (rebuilt, .stuck)
      | none =>
        -- Not a call of a factory function - go through evalCore
        evalCore n' F env e

def evalCore (n' : Nat) (F : FactoryG TBase L) (env : S) (e : LExpr TBase.mono L)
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
          (fun c => (eval n' F env c).fst)) with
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
  | .app _ e1 e2 => evalApp n' F env e e1 e2
  | .eq m e1 e2 => evalEq n' F env m e1 e2
  | .ite m c t f => evalIte n' F env m c t f

-- Note: this evaluation is eager -- both branches are fully evaluated even when
-- the condition is not resolved to true/false. This was originally lazy (only
-- substituting free variables via `substFvarsFromEnv`), but we switched to
-- eager evaluation to support recursive functions, where the branches may
-- contain recursive calls that need to be unfolded. If we ever need a lazy mode
-- again, we should add a flag.
/-- A call of a `shortCircuit` function: evaluate the first argument `a` alone. If it
    is a value, apply `ceval` to it and the other arguments `rest` unevaluated, and
    evaluate whatever it returns. Otherwise, or if `ceval` declines, evaluate `rest`
    and rebuild the call. Each argument is evaluated at most once, so a chain such as
    `true && (z && (true && …))` takes time linear in its depth. -/
def evalShortCircuit (n' : Nat) (F : FactoryG TBase L) (env : S)
    (e op_expr a : LExpr TBase.mono L) (rest : List (LExpr TBase.mono L))
    (ceval : ConcreteEvalG TBase L)
    : LExpr TBase.mono L × EvalResult :=
  let r1 := eval n' F env a
  match (if isValue F r1.fst then ceval e.metadata op_expr.opTy? (r1.fst :: rest) else none) with
  | some e' => combineEvalResValueFlag r1.snd.isFull (eval n' F env e')
  | none =>
    (mkApp (T := TBase.mono) e.metadata op_expr (r1.fst :: rest.map (fun x => (eval n' F env x).fst)),
      .nonvalue)

def evalIte (n' : Nat) (F : FactoryG TBase L) (env : S) (m: TBase.Metadata)
    (c t f : LExpr TBase.mono L) : LExpr TBase.mono L × EvalResult :=
  let cRes := eval n' F env c
  let c' := cRes.fst
  match c' with
  | .true _ =>
    let (e_out, res_out) := eval n' F env t
    (e_out, res_out.combineValueFlag cRes.snd.isFull)
  | .false _ =>
    let (e_out, res_out) := eval n' F env f
    (e_out, res_out.combineValueFlag cRes.snd.isFull)
  | _ =>
    let tRes := eval n' F env t
    let fRes := eval n' F env f
    (.ite m c' tRes.fst fRes.fst,
      EvalResult.stuck.combineValueFlag
        (cRes.snd.isFull && tRes.snd.isFull && fRes.snd.isFull))

def evalEq (n' : Nat) (F : FactoryG TBase L) (env : S) (m: TBase.Metadata)
    (e1 e2 : LExpr TBase.mono L) : LExpr TBase.mono L × EvalResult :=
  open LTy.Syntax in
  let r1 := eval n' F env e1
  let r2 := eval n' F env e2
  let e1' := r1.fst
  let e2' := r2.fst
  match eql F e1' e2' with
  | some b => (.const m (.boolConst b),
      .value (r1.snd.isFull && r2.snd.isFull))
  | none => (.eq m e1' e2', .nonvalue)

def evalApp (n' : Nat) (F : FactoryG TBase L) (env : S) (e e1 e2 : LExpr TBase.mono L)
    : LExpr TBase.mono L × EvalResult :=
  let r1 := eval n' F env e1
  let r2 := eval n' F env e2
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
      let (e_out, res_out) := eval n' F env e'
      (e_out, res_out.combineValueFlag subsFull)
  | _e =>
    -- Re-evaluate when subexpressions changed (e.g. fvar resolved to .op),
    -- so that `callOfLFunc` in `eval` can recognise the rebuilt expression
    -- as a factory function call.  When nothing changed, `eqModuloMeta`
    -- short-circuits and we return immediately.
    let e' := .app e.metadata e1' e2'
    if eqModuloMeta e e' then (e, .nonvalue)
    else
      let (e_out, res_out) := eval n' F env e'
      (e_out, res_out.combineValueFlag subsFull)
end

end EvalGeneric

instance : Traceable EvalProvenance Unit where
  combine _ := ()

def evalWithLState (n : Nat) (σ : LState TBase) (e : LExprM TBase)
    : LExprM TBase × EvalResult :=
  eval n σ.config.factory (Scopes.toEnv σ.state) e

/-- Walk a post-eval expression looking for a stuck redex: a fully-applied
non-constructor factory function whose arguments are all values (`isValue`), the
arguments on which `eval` applies a function's `concreteEval`. Such a call *should*
have reduced during `eval` but didn't (e.g. missing `body` or `concreteEval`).
Returns the stuck subexpression if found. A call with a closed quantifier argument
is not one: a quantifier is not a value, so `eval` does not apply `concreteEval` to it.

This helps errors point more precisely to where the interpreter got stuck.
 -/
def findStuckRedex (F : @Lambda.Factory TBase) : LExprM TBase → Option (LExprM TBase)
  | .const _ _ | .op _ _ _ | .bvar _ _ | .read _ _ _ | .abs _ _ _ _ | .quant _ _ _ _ _ _ => none
  | .eq _m e1 e2 =>
    (findStuckRedex F e1).orElse (fun _ => findStuckRedex F e2)
  | .ite _m c t f =>
    (findStuckRedex F c).orElse (fun _ => (findStuckRedex F t).orElse (fun _ => findStuckRedex F f))
  | e@(.app _m fn arg) =>
    match FactoryG.callOfLFunc F e false with
    | some (_, args, f) =>
      if !f.isConstr && args.all (LExpr.isValue F) then
        some e
      else
        -- Non-stuck call: recurse into fn and arg (structural subterms)
        (findStuckRedex F fn).orElse (fun _ => findStuckRedex F arg)
    | none =>
      (findStuckRedex F fn).orElse (fun _ => findStuckRedex F arg)

/-- Evaluate an expression using the interpreter's environment.

This is the interpreter's own expression evaluator, defined as a separate
function so that we can later prove it consistent with the small-step
`Lambda.Step` relation from `Strata.DL.Lambda.OperationalSemantics`.

Currently delegates to `LExpr.eval` with the fuel and state from `LState`.
If the result contains a stuck redex (a fully-applied function that should
have reduced but didn't), returns an error.
-/
def run (σ : LState TBase) (e : (LExprM TBase)) : Except String (LExprM TBase) :=
  let result := evalWithLState σ.config.fuel σ e
  match result.snd with
  | .value _ => .ok result.fst
  | .outOfFuel => .error "out of fuel"
  | .nonvalue | .stuck =>
    match findStuckRedex σ.config.factory result.fst with
    | some _ => .error "expression contains stuck redex"
    | none => .ok result.fst

end LExpr
end -- public section
end Lambda
