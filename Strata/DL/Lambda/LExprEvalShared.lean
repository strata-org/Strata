/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprEval
public import Strata.Util.PtrCache
import all Strata.DL.Lambda.LExprEval

/-! # `eval` that keeps shared subterms shared

`LExpr.evalShared n F env e` equals `LExpr.eval n F env e` (`evalShared_eq`). It evaluates a
subterm shared by pointer once per fuel at which it is reached, and returns a node that `eval`
rebuilds unchanged as the same object. Beta reduction reduces each distinct body subterm once
and inserts a replacement with its subterms shared (`betaReduceWithShared`); `isValue` is
cached by pointer; equality modulo metadata settles pointer-equal subterms at once
(`beqIgnoringMetadataFast`).

Each arm mirrors one of `eval`'s; the non-recursive part of an arm is a step function
(`callStep`, `appStep`) equal to `eval`'s code by its equation lemmas (`eval_succ_eq`,
`evalApp_eq`, `evalIte_eq`). Every cached result carries a proof that it is the reference
function's (`Strata.PtrCache.Result`). -/

namespace Lambda
open Std (ToFormat Format format)
open Strata.DL.Util (FuncAttr)
open Strata.PtrCache

public section

namespace LExpr

variable {TBase : LExprParams} [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta]
  [Traceable EvalProvenance TBase.Metadata]
variable {L S : Type} [LocShape TBase.mono L TBase.IDMeta] [LawfulLocShape TBase.mono L TBase.IDMeta]
  [LocEnv TBase L S] [BEq L]

/-! ## `eval`'s arms as step functions -/

/-- What is left of an `eval` step once its subterms are evaluated: a result, a term to
    evaluate (at the same fuel) whose result is combined with `flag`, or a term whose result
    is classified by `isValue` and combined with `flag`. -/
private inductive EvalStep (TBase : LExprParams) (L : Type) where
  | done (r : LExpr TBase.mono L × EvalResult)
  | cont (e : LExpr TBase.mono L) (flag : Bool)
  | classify (e : LExpr TBase.mono L) (flag : Bool)

/-- Finish a step, evaluating with `k`. -/
private def EvalStep.finish (F : FactoryG TBase L)
    (k : LExpr TBase.mono L → LExpr TBase.mono L × EvalResult) :
    EvalStep TBase L → LExpr TBase.mono L × EvalResult
  | .done r => r
  | .cont e flag => combineEvalResValueFlag flag (k e)
  | .classify e flag =>
    combineEvalResValueFlag flag (e, if isValue F e then .value true else .stuck)

/-- The rest of `eval`'s call of a factory function without `shortCircuit`, given the
    results of its arguments, with `k` for the evaluation of the inlined body or of the
    `concreteEval` result. This is `eval`'s own code (`eval_succ_eq`). -/
private def callBody (F : FactoryG TBase L) (e op_expr : LExpr TBase.mono L)
    (lfunc : LFuncG TBase L) (argResults : List (LExpr TBase.mono L × EvalResult))
    (k : LExpr TBase.mono L → LExpr TBase.mono L × EvalResult) : LExpr TBase.mono L × EvalResult :=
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
    | some inlined => combineEvalResValueFlag argsAllFull (k inlined)
    | none => (rebuilt, .nonvalue)
  else
    if args.all (isValue F) ||
      constrArgAt (FuncAttr.findEvalIfConstr lfunc.attr) ||
      valueArgAt (FuncAttr.findEvalIfValue lfunc.attr) then
      match lfunc.concreteEval with
      | none =>
        combineEvalResValueFlag argsAllFull
          (rebuilt, if isValue F rebuilt then .value true else .stuck)
      | some ceval =>
        match ceval rebuilt.metadata op_expr.opTy? args with
        | .some e' => combineEvalResValueFlag argsAllFull (k e')
        | .none => (rebuilt, .nonvalue)
    else
      combineEvalResValueFlag argsAllFull (rebuilt, .stuck)

/-- `callBody` as a step: what remains once the arguments are evaluated. -/
private def callStep (F : FactoryG TBase L) (e op_expr : LExpr TBase.mono L)
    (lfunc : LFuncG TBase L) (argResults : List (LExpr TBase.mono L × EvalResult)) :
    EvalStep TBase L :=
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
    | some inlined => .cont inlined argsAllFull
    | none => .done (rebuilt, .nonvalue)
  else
    if args.all (isValue F) ||
      constrArgAt (FuncAttr.findEvalIfConstr lfunc.attr) ||
      valueArgAt (FuncAttr.findEvalIfValue lfunc.attr) then
      match lfunc.concreteEval with
      | none => .classify rebuilt argsAllFull
      | some ceval =>
        match ceval rebuilt.metadata op_expr.opTy? args with
        | .some e' => .cont e' argsAllFull
        | .none => .done (rebuilt, .nonvalue)
    else .done (combineEvalResValueFlag argsAllFull (rebuilt, .stuck))

omit [Inhabited TBase.IDMeta] [Traceable EvalProvenance TBase.Metadata] [LocEnv TBase L S] [BEq L] in
/-- `callBody` is `callStep` finished with the same continuation. -/
private theorem callBody_eq_finish (F : FactoryG TBase L) (e op_expr : LExpr TBase.mono L)
    (lfunc : LFuncG TBase L) (argResults : List (LExpr TBase.mono L × EvalResult))
    (k : LExpr TBase.mono L → LExpr TBase.mono L × EvalResult) :
    callBody F e op_expr lfunc argResults k = (callStep F e op_expr lfunc argResults).finish F k := by
  simp only [callBody, callStep]
  split
  · split <;> simp only [EvalStep.finish]
  · split
    · split
      · simp only [EvalStep.finish]
      · split <;> simp only [EvalStep.finish]
    · simp only [EvalStep.finish]

/-- `eval` at fuel `0`. -/
private theorem eval_zero_eq (F : FactoryG TBase L) (env : S) (e : LExpr TBase.mono L) :
    eval 0 F env e =
      if isValue F e then (e, .value true) else (LExpr.substFvarsFromEnv env e, .outOfFuel) := by
  rw [eval]

/-- `eval` at fuel `n + 1`, with the call arm written as `callBody`. -/
private theorem eval_succ_eq (n : Nat) (F : FactoryG TBase L) (env : S) (e : LExpr TBase.mono L) :
    eval (n + 1) F env e =
      if isValue F e then (e, .value true)
      else match F.callOfLFunc e with
        | some (op_expr, args, lfunc) =>
          match shortCircuitCall? lfunc args with
          | some (a, rest, ceval) => evalShortCircuit n F env e op_expr a rest ceval
          | none => callBody F e op_expr lfunc (args.map (fun a => eval n F env a)) (eval n F env)
        | none => evalCore n F env e := by
  rw [eval]
  rfl

/-! ## Equality modulo metadata without erased copies -/

/-- `eqModuloMeta` is `beqIgnoringMetadata`. -/
private theorem eqModuloMeta_eq_beqIgnoringMetadata {T : LExprParamsT} {L : Type} [BEq T.TypeType]
    [BEq (Identifier T.base.IDMeta)] [BEq L] (a b : LExpr T L) :
    eqModuloMeta a b = a.beqIgnoringMetadata b := by
  unfold eqModuloMeta
  show LExpr.beq _ _ = _
  induction a generalizing b <;> cases b <;>
    simp_all [eraseMetadata, replaceMetadata, LExpr.beq, beqIgnoringMetadata]

/-! ## Beta reduction that keeps shared subterms shared

`liftBVarsAt`, `LiftBVarsCache`, `betaReduceKAt` and `BetaReduceCaches` are public: the compiler
specializes `evalShared` at its callers in other modules, and the specialized code names them. -/

/-- `liftBVars n e c`, indexed by `(n, c)`. -/
abbrev liftBVarsAt (nc : Nat × Nat) (e : LExpr TBase.mono L) : LExpr TBase.mono L :=
  liftBVars (I := TBase.IDMeta) nc.1 e nc.2

/-- Pointer cache of `liftBVarsAt`, keyed by `(n, c)` and the argument's address. -/
abbrev LiftBVarsCache := PtrCacheI (liftBVarsAt (TBase := TBase) (L := L))

/-- `liftBVars n e c` with each distinct subterm lifted once per `(n, c)`, returning a node
    whose lifted children are pointer-equal to its own children as the node itself. A
    location's children are lifted by `liftBVars`. -/
private def liftPC (nc : Nat × Nat) (e : LExpr TBase.mono L) :
    StateM (LiftBVarsCache (TBase := TBase) (L := L)) (Result (liftBVarsAt nc) e) :=
  match he : e with
  | .const _ _ => pure ⟨e, by subst he; simp only [liftBVarsAt]; rw [liftBVars]⟩
  | .op _ _ _ => pure ⟨e, by subst he; simp only [liftBVarsAt]; rw [liftBVars]⟩
  | .read _ _ _ => pure ⟨liftBVarsAt nc e, by subst he; rfl⟩
  | .bvar m i => pure ⟨if i >= nc.2 then .bvar m (i + nc.1) else e, by
      subst he; simp only [liftBVarsAt]; rw [liftBVars]⟩
  | .abs m nm ty b => do
    let rb ← child (nc.1, nc.2 + 1) b
    let n := reuse1 e (.abs m nm ty) b rb.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [liftBVarsAt]; rw [n.2, liftBVars, rb.h]⟩
  | .quant m k nm ty tr b => do
    let rt ← child (nc.1, nc.2 + 1) tr
    let rb ← child (nc.1, nc.2 + 1) b
    let n := reuse2 e (.quant m k nm ty) tr rt.output b rb.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [liftBVarsAt]; rw [n.2, liftBVars, rt.h, rb.h]⟩
  | .app m f a => do
    let rf ← child nc f
    let ra ← child nc a
    let n := reuse2 e (.app m) f rf.output a ra.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [liftBVarsAt]; rw [n.2, liftBVars, rf.h, ra.h]⟩
  | .eq m a b => do
    let ra ← child nc a
    let rb ← child nc b
    let n := reuse2 e (.eq m) a ra.output b rb.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [liftBVarsAt]; rw [n.2, liftBVars, ra.h, rb.h]⟩
  | .ite m c t f => do
    let rc ← child nc c
    let rt ← child nc t
    let rf ← child nc f
    let n := reuse3 e (.ite m) c rc.output t rt.output f rf.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [liftBVarsAt]; rw [n.2, liftBVars, rc.h, rt.h, rf.h]⟩
termination_by (sizeOf e, 1)
decreasing_by all_goals (subst he; simp_wf; omega)
where
  /-- Lift a child through the cache. -/
  child (nc : Nat × Nat) (x : LExpr TBase.mono L) :
      StateM (LiftBVarsCache (TBase := TBase) (L := L)) (Result (liftBVarsAt nc) x) :=
    evalPtrCacheIWith (f := liftBVarsAt) id (fun c g => g c) nc x (liftPC nc x)
  termination_by (sizeOf x, 2)
  decreasing_by simp_wf; omega

/-- `betaReduceK k s e`, indexed by `k`. -/
abbrev betaReduceKAt (s : TBase.Metadata → LExpr TBase.mono L) (k : Nat) (e : LExpr TBase.mono L) :
    LExpr TBase.mono L :=
  betaReduceK (I := TBase.IDMeta) k s e

/-- The caches of one beta reduction: replacements lifted by `(n, c)`, and body subterms reduced
    by binder depth. -/
structure BetaReduceCaches (s : TBase.Metadata → LExpr TBase.mono L) where
  lift : LiftBVarsCache (TBase := TBase) (L := L)
  body : PtrCacheI (betaReduceKAt s)

instance (s : TBase.Metadata → LExpr TBase.mono L) : Subsingleton (BetaReduceCaches s) :=
  ⟨fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by rw [Subsingleton.elim a1 a2, Subsingleton.elim b1 b2]⟩

/-- `liftPC` on the `lift` field of the beta-reduction state. -/
private def liftIn (s : TBase.Metadata → LExpr TBase.mono L) (nc : Nat × Nat) (e : LExpr TBase.mono L) :
    StateM (BetaReduceCaches s) (Result (liftBVarsAt nc) e) := fun st =>
  let (r, c) := (liftPC.child nc e).run st.lift
  (r, { st with lift := c })

/-- `betaReduceK k s e`, with each distinct body subterm reduced once per binder depth, a node
    whose reduced children are pointer-equal to its own returned as the node itself, and each
    replacement lifted through `liftPC`. -/
private def betaReduceKPC (s : TBase.Metadata → LExpr TBase.mono L) (k : Nat) (e : LExpr TBase.mono L) :
    StateM (BetaReduceCaches s) (Result (betaReduceKAt s k) e) :=
  match he : e with
  | .bvar m i =>
    if h : i == k then do
      let r ← liftIn s (k, 0) (s m)
      pure ⟨r.output, by subst he; simp only [betaReduceKAt]; rw [betaReduceK_bvar, r.h]; simp only [h, ↓reduceIte, liftBVarsAt]⟩
    else pure ⟨if i > k then .bvar m (i - 1) else .bvar m i, by
      subst he; simp only [betaReduceKAt]; rw [betaReduceK_bvar]; simp only [h, Bool.false_eq_true, ↓reduceIte]⟩
  | .const m c => pure ⟨e, by subst he; simp only [betaReduceKAt]; rw [betaReduceK_const]⟩
  | .op m o ty => pure ⟨e, by subst he; simp only [betaReduceKAt]; rw [betaReduceK_op]⟩
  | .read _ _ _ => pure ⟨betaReduceKAt s k e, by subst he; rfl⟩
  | .abs m nm ty b => do
    let r ← child (k + 1) b
    let n := reuse1 e (.abs m nm ty) b r.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [betaReduceKAt]; rw [n.2, betaReduceK_abs, r.h]⟩
  | .quant m qk nm ty tr b => do
    let rt ← child (k + 1) tr
    let rb ← child (k + 1) b
    let n := reuse2 e (.quant m qk nm ty) tr rt.output b rb.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [betaReduceKAt]; rw [n.2, betaReduceK_quant, rt.h, rb.h]⟩
  | .app m a b => do
    let ra ← child k a
    let rb ← child k b
    let n := reuse2 e (.app m) a ra.output b rb.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [betaReduceKAt]; rw [n.2, betaReduceK_app, ra.h, rb.h]⟩
  | .ite m c t f => do
    let rc ← child k c
    let rt ← child k t
    let rf ← child k f
    let n := reuse3 e (.ite m) c rc.output t rt.output f rf.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [betaReduceKAt]; rw [n.2, betaReduceK_ite, rc.h, rt.h, rf.h]⟩
  | .eq m a b => do
    let ra ← child k a
    let rb ← child k b
    let n := reuse2 e (.eq m) a ra.output b rb.output (by rw [he])
    pure ⟨n.1, by subst he; simp only [betaReduceKAt]; rw [n.2, betaReduceK_eq, ra.h, rb.h]⟩
termination_by (sizeOf e, 1)
decreasing_by all_goals (subst he; simp_wf; omega)
where
  /-- Reduce a body subterm through the `body` cache. -/
  child (k : Nat) (x : LExpr TBase.mono L) : StateM (BetaReduceCaches s) (Result (betaReduceKAt s k) x) :=
    evalPtrCacheIWith (fun (st : BetaReduceCaches s) => st.body) (fun st g => { st with body := g st.body })
      k x (betaReduceKPC s k x)
  termination_by (sizeOf x, 2)
  decreasing_by simp_wf; omega

/-- `betaReduceWith s body`, reducing each distinct body subterm once and lifting each
    replacement through one shared cache. -/
private def betaReduceWithShared (s : TBase.Metadata → LExpr TBase.mono L) (body : LExpr TBase.mono L) :
    LExpr TBase.mono L :=
  ((betaReduceKPC s 0 body).run' ⟨PtrCacheI.empty, PtrCacheI.empty⟩).output

omit [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta] [Traceable EvalProvenance TBase.Metadata] [BEq L] in
/-- `betaReduceWithShared` is `betaReduceWith`. -/
private theorem betaReduceWithShared_eq (s : TBase.Metadata → LExpr TBase.mono L) (body : LExpr TBase.mono L) :
    betaReduceWithShared s body = betaReduceWith (I := TBase.IDMeta) s body :=
  ((betaReduceKPC s 0 body).run' ⟨PtrCacheI.empty, PtrCacheI.empty⟩).h

variable [LawfulBEq TBase.mono.TypeType] [LawfulBEq L]

/-- The rest of `evalApp`, given the results of the function and the argument. -/
private def appStep (e : LExpr TBase.mono L)
    (r1 r2 : LExpr TBase.mono L × EvalResult) : EvalStep TBase L :=
  let e1' := r1.fst
  let e2' := r2.fst
  let subsFull := r1.snd.isFull && r2.snd.isFull
  match e1' with
  | .abs mAbs _ _ e1' =>
    let e' := betaReduceWithShared (fun metaReplacementVar =>
      let newMeta := mergeMetadataForSubst mAbs e2'.metadata metaReplacementVar
      replaceMetadata1 newMeta e2') e1'
    if beqIgnoringMetadataFast e e' then .done (e, .nonvalue)
    else .cont e' subsFull
  | _ =>
    let e' := .app e.metadata e1' e2'
    if beqIgnoringMetadataFast e e' then .done (e, .nonvalue)
    else .cont e' subsFull

/-- `evalApp` is `appStep` finished with `eval`. -/
private theorem evalApp_eq (n : Nat) (F : FactoryG TBase L) (env : S)
    (e e1 e2 : LExpr TBase.mono L) :
    evalApp n F env e e1 e2 = (appStep e (eval n F env e1) (eval n F env e2)).finish F (eval n F env) := by
  rw [evalApp]
  simp only [appStep, betaReduceWithShared_eq, beqIgnoringMetadataFast, ← eqModuloMeta_eq_beqIgnoringMetadata]
  generalize (eval n F env e1) = r1
  obtain ⟨c', r1s⟩ := r1
  simp only []
  cases c' <;> (try split) <;> (try contradiction) <;> simp only [EvalStep.finish] <;>
    split <;> simp_all

/-- `some b` for a Boolean constant `b`. -/
private def boolLit? (e : LExpr TBase.mono L) : Option Bool :=
  match e with
  | .true _ => some true
  | .false _ => some false
  | _ => none

omit [LawfulBEq TBase.mono.TypeType] [LawfulBEq L] in
/-- `evalIte`, matching on `boolLit?` of the evaluated condition. -/
private theorem evalIte_eq (n : Nat) (F : FactoryG TBase L) (env : S) (m : TBase.Metadata)
    (c t f : LExpr TBase.mono L) :
    evalIte n F env m c t f =
      match boolLit? (eval n F env c).fst with
      | some true => ((eval n F env t).fst,
          (eval n F env t).snd.combineValueFlag (eval n F env c).snd.isFull)
      | some false => ((eval n F env f).fst,
          (eval n F env f).snd.combineValueFlag (eval n F env c).snd.isFull)
      | none => (.ite m (eval n F env c).fst (eval n F env t).fst (eval n F env f).fst,
          EvalResult.stuck.combineValueFlag ((eval n F env c).snd.isFull &&
            (eval n F env t).snd.isFull && (eval n F env f).snd.isFull)) := by
  rw [evalIte]
  simp only []
  generalize (eval n F env c) = rc
  obtain ⟨c', rcs⟩ := rc
  simp only []
  cases c' <;> try rfl
  rename_i mc k
  cases k <;> try rfl
  rename_i b
  cases b <;> rfl

/-- `eql F a b`, settling pointer-equal or metadata-equal arguments by
    `beqIgnoringMetadataFast` first. -/
private def eqlFast (F : FactoryG TBase L) (a b : LExpr TBase.mono L) : {r // r = eql F a b} :=
  if h : beqIgnoringMetadataFast a b then
    ⟨some true, by
      unfold eql
      simp only [beqIgnoringMetadataFast, ← eqModuloMeta_eq_beqIgnoringMetadata] at h
      simp [h]⟩
  else ⟨eql F a b, rfl⟩

/-! ## Keeping unchanged nodes -/

/-- `new`, or `old` itself when pointer tests show the two are equal. It follows the
    function position of applications (a call's spine) and compares every other child by
    pointer, so it never walks into an argument. -/
private def reuseUnchanged {T : LExprParamsT} (old new : LExpr T L) : {r // r = new} :=
  match hold : old, new with
  | (.app m1 f1 a1), .app m2 f2 a2 =>
    let f := reuseUnchanged f1 f2
    withPtrEqResult m1 m2 fun
      | .unknown => ⟨.app m2 f.1 a2, by rw [f.2]⟩
      | .yesEqual hm => withPtrEqResult f1 f.1 fun
        | .unknown => ⟨.app m2 f.1 a2, by rw [f.2]⟩
        | .yesEqual hf => withPtrEqResult a1 a2 fun
          | .unknown => ⟨.app m2 f.1 a2, by rw [f.2]⟩
          | .yesEqual ha => ⟨old, by rw [hold, hm, hf, f.2, ha]⟩
  | (.eq m1 x1 y1), .eq m2 x2 y2 =>
    withPtrEqResult m1 m2 fun
      | .unknown => ⟨.eq m2 x2 y2, rfl⟩
      | .yesEqual hm => withPtrEqResult x1 x2 fun
        | .unknown => ⟨.eq m2 x2 y2, rfl⟩
        | .yesEqual hx => withPtrEqResult y1 y2 fun
          | .unknown => ⟨.eq m2 x2 y2, rfl⟩
          | .yesEqual hy => ⟨old, by rw [hold, hm, hx, hy]⟩
  | (.ite m1 c1 t1 f1), .ite m2 c2 t2 f2 =>
    withPtrEqResult m1 m2 fun
      | .unknown => ⟨.ite m2 c2 t2 f2, rfl⟩
      | .yesEqual hm => withPtrEqResult c1 c2 fun
        | .unknown => ⟨.ite m2 c2 t2 f2, rfl⟩
        | .yesEqual hc => withPtrEqResult t1 t2 fun
          | .unknown => ⟨.ite m2 c2 t2 f2, rfl⟩
          | .yesEqual ht => withPtrEqResult f1 f2 fun
            | .unknown => ⟨.ite m2 c2 t2 f2, rfl⟩
            | .yesEqual hf => ⟨old, by rw [hold, hm, hc, ht, hf]⟩
  | (.op m1 o1 ty1), .op m2 o2 ty2 =>
    withPtrEqResult m1 m2 fun
      | .unknown => ⟨.op m2 o2 ty2, rfl⟩
      | .yesEqual hm => withPtrEqResult o1 o2 fun
        | .unknown => ⟨.op m2 o2 ty2, rfl⟩
        | .yesEqual ho => withPtrEqResult ty1 ty2 fun
          | .unknown => ⟨.op m2 o2 ty2, rfl⟩
          | .yesEqual ht => ⟨old, by rw [hold, hm, ho, ht]⟩
  | _, new' => withPtrEqResult old new' fun
    | .unknown => ⟨new', rfl⟩
    | .yesEqual h => ⟨old, h⟩

/-! ## `isValue` by pointer -/

/-- `isValue` on an expression that is not a constant, an abstraction or a quantifier. -/
private def callIsValue (F : FactoryG TBase L) (e : LExpr TBase.mono L) : Bool :=
  match FactoryG.callOfLFunc F e true with
  | some (_, args, f) => (f.isConstr || Nat.blt args.length f.inputs.length) && args.all (isValue F)
  | none => false

omit [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta] [Traceable EvalProvenance TBase.Metadata]
  [LocEnv TBase L S] [BEq L] [LawfulBEq TBase.mono.TypeType] [LawfulBEq L] in
/-- `isValue` of an expression that is not a constant, an abstraction or a quantifier is
    `callIsValue`. -/
private theorem isValue_eq_callIsValue (F : FactoryG TBase L) (e : LExpr TBase.mono L)
    (h1 : ∀ m c, e ≠ .const m c) (h2 : ∀ m n ty b, e ≠ .abs m n ty b)
    (h3 : ∀ m k n ty tr b, e ≠ .quant m k n ty tr b) :
    isValue F e = callIsValue F e := by
  rw [isValue.eq_def]
  split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _ _ _)
  · exact absurd rfl (h3 _ _ _ _ _ _)
  · unfold callIsValue
    split <;> simp_all [List.all_eq]

omit [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta] [Traceable EvalProvenance TBase.Metadata]
  [LocShape TBase.mono L TBase.IDMeta] [LawfulLocShape TBase.mono L TBase.IDMeta] [LocEnv TBase L S]
  [BEq L] [LawfulBEq TBase.mono.TypeType] [LawfulBEq L] in
/-- `all` over `attach` with a predicate of the element is `all` over the list. -/
private theorem all_attach_eq {α : Type} (l : List α) (p : α → Bool) :
    (l.attach.all fun x => p x.1) = l.all p := by
  induction l with
  | nil => rfl
  | cons a as ih => simp

section
variable {σ : Type} [Subsingleton σ]

mutual
/-- `isValue F e`, with each distinct argument of a constructor application looked up in, or
    added to, the pointer cache that `getC` and `modC` reach in the state. -/
private def isValuePC (F : FactoryG TBase L) (getC : σ → PtrCache (isValue (G := LMonoTy) F))
    (modC : σ → (PtrCache (isValue (G := LMonoTy) F) → PtrCache (isValue (G := LMonoTy) F)) → σ) (e : LExpr TBase.mono L) :
    StateM σ (Result (isValue (G := LMonoTy) F) e) :=
  match e with
  | .const m c => pure ⟨true, by rw [isValue.eq_def]⟩
  | .abs m n ty b => pure ⟨LExpr.closed (.abs m n ty b), by rw [isValue.eq_def]⟩
  | .quant m k n ty tr b => pure ⟨false, by rw [isValue.eq_def]⟩
  | .op m o ty => isValueCallPC F getC modC (.op m o ty)
      (isValue_eq_callIsValue F _ (by simp) (by simp) (by simp))
  | .bvar m i => isValueCallPC F getC modC (.bvar m i)
      (isValue_eq_callIsValue F _ (by simp) (by simp) (by simp))
  | .read m l ty => isValueCallPC F getC modC (.read m l ty)
      (isValue_eq_callIsValue F _ (by simp) (by simp) (by simp))
  | .app m f a => isValueCallPC F getC modC (.app m f a)
      (isValue_eq_callIsValue F _ (by simp) (by simp) (by simp))
  | .ite m c t f => isValueCallPC F getC modC (.ite m c t f)
      (isValue_eq_callIsValue F _ (by simp) (by simp) (by simp))
  | .eq m a b => isValueCallPC F getC modC (.eq m a b)
      (isValue_eq_callIsValue F _ (by simp) (by simp) (by simp))
  termination_by (e.sizeOf, 1)

/-- `callIsValue F e`, with the arguments looked up through the cache, as `isValuePC`. -/
private def isValueCallPC (F : FactoryG TBase L) (getC : σ → PtrCache (isValue (G := LMonoTy) F))
    (modC : σ → (PtrCache (isValue (G := LMonoTy) F) → PtrCache (isValue (G := LMonoTy) F)) → σ) (e : LExpr TBase.mono L)
    (he : isValue F e = callIsValue F e) : StateM σ (Result (isValue (G := LMonoTy) F) e) :=
  match hc : FactoryG.callOfLFunc F e true with
  | some (_, args, f) =>
    if hb : (f.isConstr || Nat.blt args.length f.inputs.length) then do
      let r ← allResults (p := fun (x : {x // x ∈ args}) => isValue F x.1)
        (fun ⟨x, hx⟩ => do
          have : x.sizeOf < e.sizeOf := FactoryG.callOfLFunc_smaller hc x hx
          let r ← evalPtrCacheWith getC modC x (isValuePC F getC modC x)
          pure ⟨r.output, r.h⟩)
        args.attach
      pure ⟨r.1, by
        rw [he, callIsValue, hc]
        simp only [hb, Bool.true_and, r.2, all_attach_eq]⟩
    else pure ⟨false, by
      rw [he, callIsValue, hc]; simp only [Bool.not_eq_true] at hb; simp only [hb, Bool.false_and]⟩
  | none => pure ⟨false, by rw [he, callIsValue, hc]⟩
  termination_by (e.sizeOf, 0)
end

end

/-! ## Substituting the environment by pointer -/

omit [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta] [Traceable EvalProvenance TBase.Metadata]
  [BEq L] in
/-- `substFvarsFromEnv env e` with each distinct subterm substituted once, returning a node whose
    substituted children are pointer-equal to its own children as the node itself. A `.read` is
    substituted by `substFvarsFromEnv`, and returned as itself when that rebuilds it unchanged. -/
private def substFvarsFromEnvPC (env : S) (e : LExpr TBase.mono L) :
    PtrCacheM (LExpr.substFvarsFromEnv env) e :=
  match he : e with
  | .const _ _ => pure ⟨e, by subst he; rw [LExpr.substFvarsFromEnv_const]⟩
  | .op _ _ _ => pure ⟨e, by subst he; rw [LExpr.substFvarsFromEnv_op]⟩
  | .bvar _ _ => pure ⟨e, by subst he; rw [LExpr.substFvarsFromEnv_bvar]⟩
  | .read m l ty =>
    match hr : LExpr.substFvarsFromEnv env e with
    | .read m' l' ty' =>
      let n := reuse3 e (fun a b c => (LExpr.read a b c : LExpr TBase.mono L)) m m' l l' ty ty'
        (by rw [he])
      pure ⟨n.1, by subst he; rw [n.2]; exact hr.symm⟩
    | r => pure ⟨r, by subst he; exact hr.symm⟩
  | .abs m nm ty b => do
    let rb ← evalPtrCache b (substFvarsFromEnvPC env b)
    let n := reuse1 e (.abs m nm ty) b rb.output (by rw [he])
    pure ⟨n.1, by subst he; rw [n.2, LExpr.substFvarsFromEnv_abs, rb.h]⟩
  | .quant m qk nm ty tr b => do
    let rt ← evalPtrCache tr (substFvarsFromEnvPC env tr)
    let rb ← evalPtrCache b (substFvarsFromEnvPC env b)
    let n := reuse2 e (.quant m qk nm ty) tr rt.output b rb.output (by rw [he])
    pure ⟨n.1, by subst he; rw [n.2, LExpr.substFvarsFromEnv_quant, rt.h, rb.h]⟩
  | .app m f a => do
    let rf ← evalPtrCache f (substFvarsFromEnvPC env f)
    let ra ← evalPtrCache a (substFvarsFromEnvPC env a)
    let n := reuse2 e (.app m) f rf.output a ra.output (by rw [he])
    pure ⟨n.1, by subst he; rw [n.2, LExpr.substFvarsFromEnv_app, rf.h, ra.h]⟩
  | .eq m a b => do
    let ra ← evalPtrCache a (substFvarsFromEnvPC env a)
    let rb ← evalPtrCache b (substFvarsFromEnvPC env b)
    let n := reuse2 e (.eq m) a ra.output b rb.output (by rw [he])
    pure ⟨n.1, by subst he; rw [n.2, LExpr.substFvarsFromEnv_eq, ra.h, rb.h]⟩
  | .ite m c t f => do
    let rc ← evalPtrCache c (substFvarsFromEnvPC env c)
    let rt ← evalPtrCache t (substFvarsFromEnvPC env t)
    let rf ← evalPtrCache f (substFvarsFromEnvPC env f)
    let n := reuse3 e (.ite m) c rc.output t rt.output f rf.output (by rw [he])
    pure ⟨n.1, by subst he; rw [n.2, LExpr.substFvarsFromEnv_ite, rc.h, rt.h, rf.h]⟩

omit [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta] [Traceable EvalProvenance TBase.Metadata]
  [BEq L] in
/-- `substFvarsFromEnv env e`, substituting each distinct subterm once (`substFvarsFromEnvPC`). -/
private def substFvarsFromEnvShared (env : S) (e : LExpr TBase.mono L) :
    Result (LExpr.substFvarsFromEnv env) e :=
  (evalPtrCache e (substFvarsFromEnvPC env e)).run' PtrCache.empty

/-! ## The memoized evaluator -/

section
variable (F : FactoryG TBase L) (env : S)

/-- The state of one memoized evaluation: the cache of `eval`, keyed by (fuel, pointer), the
    cache of `isValue`, and the number of subterms still to evaluate before the cache of `eval`
    is used (see `evalUncachedBudget`). -/
private structure EvalCaches where
  ev : PtrCacheI (fun (n : Nat) (e : LExpr TBase.mono L) => eval n F env e)
  iv : PtrCache (isValue (G := LMonoTy) F)
  uncached : Squash Nat

private instance : Subsingleton (EvalCaches F env) :=
  ⟨fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => by
    rw [Subsingleton.elim a1 a2, Subsingleton.elim b1 b2, Subsingleton.elim c1 c2]⟩

/-- The state monad of the memoized evaluation. -/
private abbrev EvalM := StateM (EvalCaches F env)

/-- A result of `eval n F env e`. -/
private abbrev EvalR (n : Nat) (e : LExpr TBase.mono L) :=
  Result ((fun (n : Nat) (e : LExpr TBase.mono L) => eval n F env e) n) e

omit [LawfulBEq TBase.mono.TypeType] [LawfulBEq L] in
/-- The output of an `EvalR` is `eval`'s result. -/
private theorem EvalR.eq {F env n e} (r : EvalR (TBase := TBase) (L := L) (S := S) F env n e) :
    eval n F env e = r.output :=
  r.h.symm

/-- `some (k - s)` when `e`, as a tree, has `s ≤ k` nodes, and `none` otherwise. Stops after
    `k` nodes, so it costs at most `k` steps. -/
private def treeFits : LExpr TBase.mono L → Nat → Option Nat
  | _, 0 => none
  | .const .., k + 1 | .op .., k + 1 | .bvar .., k + 1 | .read .., k + 1 => some k
  | .abs _ _ _ b, k + 1 => treeFits b k
  | .quant _ _ _ _ tr b, k + 1 => (treeFits tr k).bind (treeFits b)
  | .app _ f a, k + 1 => (treeFits f k).bind (treeFits a)
  | .ite _ c t f, k + 1 => ((treeFits c k).bind (treeFits t)).bind (treeFits f)
  | .eq _ a b, k + 1 => (treeFits a k).bind (treeFits b)

/-- How many subterms `evalShared` evaluates before it uses its cache: 256 on an input of at
    most 64 nodes as a tree, else 0. `noteTerm` ends the count early. -/
private def evalUncachedBudget (e : LExpr TBase.mono L) : Nat :=
  if (treeFits e 64).isSome then 256 else 0

/-- Whether `e` is a constant, an operator or a bound variable, which `eval` returns as
    itself. -/
@[inline] private def isEvalLeaf (e : LExpr TBase.mono L) : Bool :=
  match e with
  | .const .. | .op .. | .bvar .. => true
  | _ => false

/-- Look `eval n F env e` up in the cache, computing it with `k` on a miss; while the state's
    `uncached` count is positive, decrement it and compute with `k` instead. A result that
    `eval` rebuilt without changing is returned as `e` itself. -/
@[inline] private def cachedEval (n : Nat) (e : LExpr TBase.mono L) (k : EvalM F env (EvalR F env n e)) :
    EvalM F env (EvalR F env n e) :=
  if isEvalLeaf e then k
  else do
    let k' : EvalM F env (EvalR F env n e) := do
      let r ← k
      let s := reuseUnchanged e r.output.fst
      pure ⟨(s.1, r.output.snd), by rw [s.2]; exact r.h⟩
    let s ← get
    Squash.lift s.uncached fun u =>
      match u with
      | 0 =>
        evalPtrCacheIWith (fun (s : EvalCaches F env) => s.ev)
          (fun s g => { s with ev := g s.ev }) n e k'
      | u + 1 => do
        modify fun s => { s with uncached := Squash.mk u }
        k'

/-- Use the cache from now on if `e'`, a term the evaluation built (a factory function's
    result, an inlined body or a beta-reduct), has more than 64 nodes as a tree. -/
@[inline] private def noteTerm (e' : LExpr TBase.mono L) : EvalM F env Unit := do
  let s ← get
  Squash.lift s.uncached fun u =>
    match u with
    | 0 => pure ()
    | _ + 1 =>
      if (treeFits e' 64).isSome then pure ()
      else set { s with uncached := Squash.mk 0 }

/-- `isValue F e`, through the evaluation's `isValue` cache. -/
@[inline] private def isValueM (e : LExpr TBase.mono L) : EvalM F env (Result (isValue F) e) :=
  isValuePC F (fun (s : EvalCaches F env) => s.iv) (fun s g => { s with iv := g s.iv }) e

mutual
/-- `eval n F env e`, memoized by (fuel, pointer) in the state (see `evalShared`). -/
private def evalPC (n : Nat) (e : LExpr TBase.mono L) : EvalM F env (EvalR F env n e) :=
  match n with
  | 0 => do
    let v ← isValueM F env e
    if h : v.output then
      pure ⟨(e, .value true), by
        show _ = eval 0 F env e; rw [eval_zero_eq, ← v.h]; simp only [h, ↓reduceIte]⟩
    else
      let r := substFvarsFromEnvShared env e
      pure ⟨(r.output, .outOfFuel), by
        show _ = eval 0 F env e
        rw [eval_zero_eq, ← v.h, r.h]; simp only [h, Bool.false_eq_true, ↓reduceIte]⟩
  | n' + 1 => do
    let v ← isValueM F env e
    if h : v.output then
      pure ⟨(e, .value true), by
        show _ = eval (n' + 1) F env e; rw [eval_succ_eq, ← v.h]; simp only [h, ↓reduceIte]⟩
    else
      match hc : F.callOfLFunc e with
      | some (op_expr, args, lfunc) =>
        match hs : shortCircuitCall? lfunc args with
        | some (a, rest, ceval) => do
          let r ← evalShortCircuitPC n' e op_expr a rest ceval
          pure ⟨r.1, by
            show _ = eval (n' + 1) F env e
            rw [eval_succ_eq, ← v.h]; simp only [h, Bool.false_eq_true, ↓reduceIte]; simp only [hc, hs]; exact r.2⟩
        | none => do
          let rs ← mapResults (fun a => cachedEval F env n' a (evalPC n' a)) args
          have hrs : rs.1 = args.map (fun a => eval n' F env a) := rs.2
          have hpre : eval (n' + 1) F env e =
              (callStep F e op_expr lfunc rs.1).finish F (eval n' F env) := by
            rw [eval_succ_eq, ← v.h]; simp only [h, Bool.false_eq_true, ↓reduceIte]; simp only [hc, hs]
            rw [callBody_eq_finish]; simp only [hrs]
          match hst : callStep F e op_expr lfunc rs.1 with
          | .done r => pure ⟨r, by show _ = eval (n' + 1) F env e; rw [hpre, hst]; rfl⟩
          | .cont e' flag => do
            noteTerm F env e'
            let r ← cachedEval F env n' e' (evalPC n' e')
            pure ⟨combineEvalResValueFlag flag r.output, by
              show _ = eval (n' + 1) F env e; rw [hpre, hst, EvalStep.finish, r.eq]⟩
          | .classify e' flag =>
            pure ⟨combineEvalResValueFlag flag (e', if isValue F e' then .value true else .stuck), by
              show _ = eval (n' + 1) F env e; rw [hpre, hst, EvalStep.finish]⟩
      | none => do
        let r ← evalCorePC n' e
        pure ⟨r.1, by
          show _ = eval (n' + 1) F env e
          rw [eval_succ_eq, ← v.h]; simp only [h, Bool.false_eq_true, ↓reduceIte]; simp only [hc]; exact r.2⟩
  termination_by (n, 0)

/-- `evalShortCircuit`, memoized as `evalPC`. -/
private def evalShortCircuitPC (n' : Nat) (e op_expr a : LExpr TBase.mono L)
    (rest : List (LExpr TBase.mono L)) (ceval : ConcreteEvalG TBase L) :
    EvalM F env {r // r = evalShortCircuit n' F env e op_expr a rest ceval} := do
  let r1 ← cachedEval F env n' a (evalPC n' a)
  have hpre : evalShortCircuit n' F env e op_expr a rest ceval =
      match (if isValue F r1.output.fst then ceval e.metadata op_expr.opTy? (r1.output.fst :: rest) else none) with
      | some e' => combineEvalResValueFlag r1.output.snd.isFull (eval n' F env e')
      | none =>
        (mkApp (T := TBase.mono) e.metadata op_expr (r1.output.fst :: rest.map (fun x => (eval n' F env x).fst)),
          .nonvalue) := by
    rw [evalShortCircuit, r1.eq]; rfl
  match hm : (if isValue F r1.output.fst then ceval e.metadata op_expr.opTy? (r1.output.fst :: rest) else none) with
  | some e' => do
    noteTerm F env e'
    let r ← cachedEval F env n' e' (evalPC n' e')
    pure ⟨combineEvalResValueFlag r1.output.snd.isFull r.output, by
      rw [hpre]; simp only [hm]; rw [r.eq]⟩
  | none => do
    let rs ← mapResults (fun x => cachedEval F env n' x (evalPC n' x)) rest
    have hrs : rs.1 = rest.map (fun x => eval n' F env x) := rs.2
    pure ⟨(mkApp (T := TBase.mono) e.metadata op_expr (r1.output.fst :: rs.1.map Prod.fst), .nonvalue), by
      rw [hpre]; simp only [hm, hrs, List.map_map]; rfl⟩
  termination_by (n', 1)

/-- `evalCore`, memoized as `evalPC`. -/
private def evalCorePC (n' : Nat) (e : LExpr TBase.mono L) : EvalM F env {r // r = evalCore n' F env e} :=
  -- Unchanged terms are returned as `e` itself, not rebuilt, so that they stay shared.
  match he : e with
  | .const _ _ => pure ⟨(e, .value true), by subst he; rw [evalCore]⟩
  | .op _ _ _ => pure ⟨(e, .nonvalue), by subst he; rw [evalCore]⟩
  | .bvar _ _ => pure ⟨(e, .nonvalue), by subst he; rw [evalCore]⟩
  | .read m loc ty => do
    let rs ← mapResults (fun c => cachedEval F env n' c (evalPC n' c))
      (LocShape.children (T := TBase.mono) (I := TBase.IDMeta) loc)
    have hrs : rs.1 = (LocShape.children (T := TBase.mono) (I := TBase.IDMeta) loc).map
        (fun c => eval n' F env c) := rs.2
    match hr : LocEnv.read env loc (rs.1.map Prod.fst) with
    | some v =>
      pure ⟨(replaceMetadata1 m v, if isValue F (replaceMetadata1 m v) then .value true else .nonvalue), by
        rw [evalCore]; simp only [hrs, List.map_map] at hr; simp only [Function.comp_def] at hr ⊢
        rw [hr]⟩
    | none => pure ⟨(e, .nonvalue), by
        subst he; rw [evalCore]; simp only [hrs, List.map_map] at hr; simp only [Function.comp_def] at hr ⊢
        rw [hr]⟩
  | .abs _ _ _ _ =>
    let r := substFvarsFromEnvShared env e
    pure ⟨(r.output, if isValue F r.output then .value true else .nonvalue),
      by subst he; rw [evalCore, r.h]⟩
  | .quant _ _ _ _ _ _ =>
    let r := substFvarsFromEnvShared env e
    pure ⟨(r.output, .nonvalue), by subst he; rw [evalCore, r.h]⟩
  | .app _ e1 e2 => do
    let r ← evalAppPC n' e e1 e2
    pure ⟨r.1, by subst he; rw [evalCore]; exact r.2⟩
  | .eq m e1 e2 => do
    let r ← evalEqPC n' m e1 e2
    pure ⟨r.1, by rw [evalCore]; exact r.2⟩
  | .ite m c t f => do
    let r ← evalItePC n' m c t f
    pure ⟨r.1, by rw [evalCore]; exact r.2⟩
  termination_by (n', 2)

/-- `evalApp`, memoized as `evalPC`. -/
private def evalAppPC (n' : Nat) (e e1 e2 : LExpr TBase.mono L) :
    EvalM F env {r // r = evalApp n' F env e e1 e2} := do
  let r1 ← cachedEval F env n' e1 (evalPC n' e1)
  let r2 ← cachedEval F env n' e2 (evalPC n' e2)
  have hpre : evalApp n' F env e e1 e2 = (appStep e r1.output r2.output).finish F (eval n' F env) := by
    rw [evalApp_eq, r1.eq, r2.eq]
  match hst : appStep e r1.output r2.output with
  | .done r => pure ⟨r, by rw [hpre, hst]; rfl⟩
  | .cont e' flag => do
    noteTerm F env e'
    let r ← cachedEval F env n' e' (evalPC n' e')
    pure ⟨combineEvalResValueFlag flag r.output, by rw [hpre, hst, EvalStep.finish, r.eq]⟩
  | .classify e' flag =>
    pure ⟨combineEvalResValueFlag flag (e', if isValue F e' then .value true else .stuck), by
      rw [hpre, hst, EvalStep.finish]⟩
  termination_by (n', 1)

/-- `evalEq`, memoized as `evalPC`. -/
private def evalEqPC (n' : Nat) (m : TBase.Metadata) (e1 e2 : LExpr TBase.mono L) :
    EvalM F env {r // r = evalEq n' F env m e1 e2} := do
  let r1 ← cachedEval F env n' e1 (evalPC n' e1)
  let r2 ← cachedEval F env n' e2 (evalPC n' e2)
  let q := eqlFast F r1.output.fst r2.output.fst
  pure ⟨match q.1 with
    | some b => (.const m (.boolConst b), .value (r1.output.snd.isFull && r2.output.snd.isFull))
    | none => (.eq m r1.output.fst r2.output.fst, .nonvalue), by
    rw [evalEq, r1.eq, r2.eq, q.2]; rfl⟩
  termination_by (n', 1)

/-- `evalIte`, memoized as `evalPC`. -/
private def evalItePC (n' : Nat) (m : TBase.Metadata) (c t f : LExpr TBase.mono L) :
    EvalM F env {r // r = evalIte n' F env m c t f} := do
  let rc ← cachedEval F env n' c (evalPC n' c)
  match hb : boolLit? rc.output.fst with
  | some true => do
    let rt ← cachedEval F env n' t (evalPC n' t)
    pure ⟨(rt.output.fst, rt.output.snd.combineValueFlag rc.output.snd.isFull), by
      rw [evalIte_eq, rc.eq, hb, rt.eq]⟩
  | some false => do
    let rf ← cachedEval F env n' f (evalPC n' f)
    pure ⟨(rf.output.fst, rf.output.snd.combineValueFlag rc.output.snd.isFull), by
      rw [evalIte_eq, rc.eq, hb, rf.eq]⟩
  | none => do
    let rt ← cachedEval F env n' t (evalPC n' t)
    let rf ← cachedEval F env n' f (evalPC n' f)
    pure ⟨(.ite m rc.output.fst rt.output.fst rf.output.fst, EvalResult.stuck.combineValueFlag
        (rc.output.snd.isFull && rt.output.snd.isFull && rf.output.snd.isFull)), by
      rw [evalIte_eq, rc.eq, hb, rt.eq, rf.eq]⟩
  termination_by (n', 1)
end

end

/-- `eval`, memoized by (fuel, pointer) for the duration of the call: each distinct subterm is
    evaluated once per fuel at which it is reached, and a node `eval` rebuilds unchanged is
    returned as the same object. -/
def evalShared (n : Nat) (F : FactoryG TBase L) (env : S)
    (e : LExpr TBase.mono L) : LExpr TBase.mono L × EvalResult :=
  ((cachedEval F env n e (evalPC F env n e)).run'
    ⟨PtrCacheI.empty, PtrCache.empty, Squash.mk (evalUncachedBudget e)⟩).output

/-- `evalShared` is `eval`. -/
theorem evalShared_eq (n : Nat) (F : FactoryG TBase L) (env : S)
    (e : LExpr TBase.mono L) : evalShared n F env e = eval n F env e :=
  ((cachedEval F env n e (evalPC F env n e)).run'
    ⟨PtrCacheI.empty, PtrCache.empty, Squash.mk (evalUncachedBudget e)⟩).h

end LExpr

end -- public section

end Lambda
