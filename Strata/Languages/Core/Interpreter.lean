/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Interpreter
public import Strata.DL.Imperative.InterpreterCall
public import Strata.Languages.Core.StatementSemantics
public import Strata.Languages.Core.Env
public import Strata.DL.Lambda.LExprEval
public import Strata.DL.Lambda.LExprEvalCounted
public import Strata.DL.Lambda.LConstData
public import Std.Data.TreeMap.Lemmas
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Lambda.LExprEvalProps

/-! # Core's instantiation of the monadic interpreter

The Core language data the monad-generic engine (`Imperative.runInterp`) needs, and
Core's command stepper over it:

* the fuel-bounded evaluator `evalBounded`;
* Core's executable value checks (`replayValueOps`) and the `InterpLang Expression`
  instance;
* the `Command` stepper `replayStepCmd` and its run loop `runCoreInterp`, both generic
  over the effect monad `m`: abbreviations of the generic call-aware `Imperative.Calls.stepCmd`
  and `Imperative.Calls.runCallInterp` at `Expression`.

Lemmas about these definitions, among them the refinement of the specification evaluator
by `evalBounded` (`evalBounded_refines_evalFully`), are in `Core/InterpreterProps.lean`.

The stepper handles `.call` as an **exact run-to-completion** of the callee body in
the same monad (so callee nondeterminism resolves through that monad's `choose`).
The `.call` branch mirrors the reference semantics' `EvalCommandE.call_sem` (for an abstract
callee, `EvalCommandE.call_abstract_sem`).  The three properties the branch reproduces:

* **Spec clauses are emitted, never adjudicated.**  The preconditions are emitted at the
  callee entry snapshot (`Imperative.Calls.rPreconditionEvents`), clause by clause: a
  non-`free` one as an assert event with its site metadata at the call
  (`Imperative.Calls.checksAtCall`), then every one as an assume event.  The postconditions
  are emitted at the callee final snapshot (`Imperative.Calls.rPostconditionEvents`), clause by
  clause: a non-`free` one as an assert event, then every one as an assume event with its site
  metadata.  The trace order is `preconditions ++ bodyEvents ++ postconditions` (the callee
  body's own events land between the two batches because the body is run between them).
  Emission is exactly what `EvalCmdE`'s `eval_assert` and `eval_assume` already do for an
  ordinary `assert` or `assume`: capture the unevaluated condition with its factory/store and
  move on.  A clause that is false, non-Boolean, or non-reducing therefore does **not** make
  the call stuck — adjudicating it is the downstream checker's job.
* **The callee frame starts empty.**  `Calls.callEntryStore` builds `σAO` from the
  empty store, so a callee formal already bound in the caller cannot collide.
* **Only non-`free` clauses are asserted** (`check.attr = .Default` in
  `Imperative.Calls.rAssertThenAssumeEvents`); every clause, free ones included, is assumed.

Faithful-mirror choices:
* Unresolved callees are refused (`unsupportedCalleeNotFound`); a `.cfg` body runs from its
  entry block through the CFG driver.
* Call arguments are evaluated with the fuel-bounded `evalBounded`, for engine
  consistency, not the unbounded `Expression.eval`.
* The replay stepper runs in `CallMode.contract`: a call to an opaque callee (`Body.isOpaque`,
  an abstract one included) mirrors `EvalCommandE.call_abstract_sem` instead of running a
  body: its preconditions are emitted as for a body run, its output formals are
  havocked through `choose`, and its postconditions, free ones included, are emitted as assume
  events with their site metadata at the post-havoc snapshot.
  A `.structured []` body is an ordinary (trivial) body. -/

namespace Core

open Imperative

public section

/-- Whether the monomorphic type `τ` is ground (`Lambda.LMonoTy.IsGround`): it is the type of
    the sort it denotes, so it mentions no type variable. -/
@[expose] def isGroundTy (τ : Lambda.LMonoTy) : Bool :=
  decide ((τ.substTyVars Lambda.refTyVarVal).toMonoTy = τ)

/-- The type annotation a runtime store gives a variable: the type its runtime value type
    checks to. -/
@[expose] def runtimeAnn (σr : RStore Expression) : CoreIdent → Option Lambda.LMonoTy :=
  fun x => (σr x).bind (Lambda.LExpr.typeCheck [])

/-- Whether `e` lies in the domain of the reference evaluator `Lambda.LExpr.denoteEval` on the
    semantic stores the runtime store `σr` denotes: every free variable of `e` is bound in `σr`,
    and `e`, each free variable annotated with the type of its runtime value (`runtimeAnn`),
    type checks at a ground type. -/
@[expose, irreducible] def evalTypedDomain (σr : RStore Expression) (e : Expression.Expr) : Bool :=
  (Lambda.LExpr.LExpr.getVars e).all (fun x => (σr x).isSome) &&
    ((e.annotateFvars (runtimeAnn σr)).typeCheck []).any isGroundTy

/-- Whether every operator of `e` that names a function `fn` of `F` is annotated with the
    instance of `fn`'s type `inputs → output` under the substitution that unifying the annotation
    with that type finds (`Lambda.LFuncG.opTypeSubst`), and every datatype value in a constant of
    `e` names a constructor of `F` at its ground signature (`Lambda.LConst.ctorsIn`). -/
@[expose] def opsInstantiated (F : Lambda.Factory CoreLParams) : Expression.Expr → Bool
  | .const _ c => c.ctorsIn F
  | .op m name ty =>
    match F[name.name]? with
    | some fn =>
      match Lambda.LFuncG.opTypeSubst fn (.op m name ty), ty with
      | some S, some tyOp =>
        tyOp == (Lambda.LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)).subst S
      | _, _ => false
    | none => true
  | .app _ f a => opsInstantiated F f && opsInstantiated F a
  | .abs _ _ _ body => opsInstantiated F body
  | .ite _ c t f => opsInstantiated F c && opsInstantiated F t && opsInstantiated F f
  | .eq _ a b => opsInstantiated F a && opsInstantiated F b
  | .quant _ _ _ _ tr body => opsInstantiated F tr && opsInstantiated F body
  | _ => true

/-- Whether the operators of `e` and of the runtime values of its free variables are annotated
    with instances of their functions' types (`opsInstantiated`). -/
@[expose] def evalOpsChecked (F : Lambda.Factory CoreLParams) (σr : RStore Expression)
    (e : Expression.Expr) : Bool :=
  opsInstantiated F e &&
    (Lambda.LExpr.LExpr.getVars e).all (fun x => (σr x).all (opsInstantiated F))

/-- The fuel-bounded evaluator: on an expression in the reference evaluator's domain
    (`evalTypedDomain`) whose operators, and those of the runtime values of its free variables,
    are annotated with instances of their functions' types (`evalOpsChecked`), reduce `e` with
    `Lambda.LExpr.eval` at `fuel` and return the value only when it reduces to a fully-decided
    `.value true` that type checks against the factory (`typeCheckWith`, so its operator
    annotations agree with their signatures); otherwise, `none`. Every result this returns is
    the one the fixpoint evaluator `Lambda.LExpr.evalFully` (which retries at increasing fuel)
    returns; it denotes the value of the reference evaluator `Expression.eval`
    (`Lambda.LExpr.denoteEval`) at factories meeting `EvalFactoryWF` (`BoundedEvalSoundAt`). -/
@[expose] def evalBounded (fuel : Nat) :
    Lambda.Factory CoreLParams → RStore Expression → Expression.Expr → Option Expression.Expr :=
  fun F store e =>
    if evalTypedDomain store e && evalOpsChecked F store e then
      match Lambda.LExpr.eval fuel F store e with
      | (v, .value true) => if (v.typeCheckWith F []).isSome then some v else none
      | _ => none
    else none

/-- `evalBounded` with a budget of `budget` evaluator steps (`Lambda.LExpr.evalCounted` in place
    of `Lambda.LExpr.eval`): `none` when the evaluation needs more than `budget` steps, else the
    result `evalBounded` returns with the steps left. The domain and operator checks spend no
    steps; when they fail, the result is `none` with the whole budget left. -/
@[expose] def evalBoundedCounted (fuel budget : Nat) :
    Lambda.Factory CoreLParams → RStore Expression → Expression.Expr →
      Option (Option Expression.Expr × Nat) :=
  fun F store e =>
    if evalTypedDomain store e && evalOpsChecked F store e then
      (Lambda.LExpr.evalCounted fuel budget F store e).map fun
        | (v, .value true, b) => (if (v.typeCheckWith F []).isSome then some v else none, b)
        | (_, _, b) => (none, b)
    else some (none, budget)

/-- The work one *stage* of a counterexample lift may spend, in steps of the counted evaluator
    (`evalBoundedCounted`) and of the interpreter.

    **Design.** The lift of one failed obligation has one total budget `B`, the verify option
    `VerifyOptions.liftWorkBudget`. Its *stages* are the back-link of each linked phase that
    replays for this lift's target, `k` of them, and the lift's own runs: the VC check of the
    solver's model, the extraction's fuel check and replay, the replay that finds where the first
    slice stops, and the checks of the claim. The lift counts `k` per obligation, walking its
    chain from the obligation upward and counting the links
    whose phase replays at the target and procedure the walk reaches
    (`PipelinePhase.replaysAt`); a back-link that replays nothing there has no stage and is built
    with no steps (`PhaseRecord.link`). Each stage gets the share `liftShare B k`: `B / (k + 1)`
    steps. The count reads no share and no model, so the verifier counts `k` for each obligation
    once the pipeline has run, before the back end checks the obligation
    (`VerifyOptions.liftStageCounts`), and the VC check starts the lift's own stage. The runs of
    one stage share its steps in sequence:
    each run starts from the steps the runs before it left, and a fallback from the steps its
    primary left. A run that needs more steps than it is given supports no claim: the result is
    unknown (❓), with the reason "the replay ran out of its work budget (N steps)". N is the
    share of the stage when a replay of the lift runs out, and the steps the run started from
    when a check of the lift's claim runs out (the contract guard, the no-replay premise check).
    When the VC check runs out, the result is `cantValidate`.

    **Bound.** The shares sum to at most `B` when `B ≥ k + 1`. A share is never zero for a
    nonzero `B`: when `0 < B < k + 1`, every stage gets 1 step, so the stages spend at most
    `k + 1` steps in all. The bound holds by construction: each stage spends at most its share,
    and a back-link the count leaves out is built with no steps (`PhaseRecord.link`), so the
    bound does not rest on `replaysAt` being exact. It is not proved.

    There is no default instance: a definition that runs a metered replay takes one, and the
    lift binds it from the share. -/
class LiftWorkBudget where
  /-- The share, in steps. -/
  steps : Nat

/-- The share of the `LiftWorkBudget` instance, in steps. -/
abbrev liftWorkBudget [LiftWorkBudget] : Nat := LiftWorkBudget.steps

/-- The share of each stage of a lift that replays at `k` linked phases, from the total budget `B`:
    `B / (k + 1)` steps, one share for each such phase and one for the lift's own stage; 1 step
    when `0 < B < k + 1`, so that a nonzero budget gives no zero share. -/
abbrev liftShare (B k : Nat) : LiftWorkBudget := ⟨max (min B 1) (B / (k + 1))⟩

/-- `evalBounded` metered from the steps left in the state (`evalBoundedCounted`): its result,
    with the steps it leaves; `none`, with no steps left, when the evaluation needs more steps
    than are left. -/
@[expose] def evalBoundedW (fuel : Nat) (F : Lambda.Factory CoreLParams)
    (store : RStore Expression) (e : Expression.Expr) : StateM Nat (Option Expression.Expr) :=
  fun w => match evalBoundedCounted fuel w F store e with
    | some (r, w') => (r, w')
    | none => (none, 0)

/-- Whether `value` type-checks, with no bound type variables, to the ground monomorphic type
    `ty` under `factory`; a type with a type variable is never met (no value of the reference
    semantics has one). -/
def valueHasMonoType (factory : Lambda.Factory CoreLParams) (value : Expression.Expr)
    (ty : Lambda.LMonoTy) : Bool :=
  value.typeCheckWith factory [] == some ty && isGroundTy ty

/-- Whether `value` type-checks to `ty` under `factory`: `ty` must be monomorphic and ground, and
    `value` must type-check to it (`valueHasMonoType`); a polymorphic `ty` is never met. -/
def valueHasType (factory : Lambda.Factory CoreLParams) (value : Expression.Expr) (ty : Lambda.LTy) :
    Bool :=
  match Lambda.LTy.toMonoType? ty with
  | some monoTy => valueHasMonoType factory value monoTy
  | none => false

/-- Executable value operations for Core expressions. Two values have the same type when they
    type-check to the same type. -/
def replayValueOps : ReplayValueOps Expression (Lambda.Factory CoreLParams) where
  isValue factory value := Lambda.LExpr.isValue factory value
  hasType := valueHasType
  sameType factory left right :=
    left.typeCheckWith factory [] == right.typeCheckWith factory []

/-- Positional binding of names to values over a store: `Calls.bindPositional` at Core's
    identifiers. -/
abbrev bindPositional {V : Type _} (store : Expression.Ident → Option V)
    (names : List Expression.Ident) (values : List V) : Expression.Ident → Option V :=
  Calls.bindPositional store names values

/-- Reading a list of variables from a store: `Calls.readVarList` at Core's identifiers. -/
abbrev readVarList {V : Type _} (store : Expression.Ident → Option V)
    (names : List Expression.Ident) : Option (List V) :=
  Calls.readVarList store names

/-- The order of Core identifiers by name, the key order of the interpreter store's map. -/
abbrev identCmp : CoreIdent → CoreIdent → Ordering := compareOn Lambda.Identifier.name

/-- Identifiers with equal names are equal (their metadata is `Unit`). -/
instance instLawfulEqCmpIdentCmp : Std.LawfulEqCmp identCmp where
  eq_of_compare {a b} h := by
    cases a; cases b
    simpa using Std.LawfulEqCmp.eq_of_compare (cmp := (compare : String → String → Ordering)) h
  compare_self := Std.ReflCmp.compare_self

/-- The maps of the Core interpreter store's entries, ordered by `identCmp`. -/
abbrev StoreWrites := Std.TreeMap CoreIdent (Option Expression.Expr) identCmp

/-- The entry of a name. Irreducible, as are `StoreWrites.insert` and `StoreWrites.erase`:
    definitional unfolding of an interpreter store stops at its map. -/
@[irreducible] def StoreWrites.find? (w : StoreWrites) (x : CoreIdent) :
    Option (Option Expression.Expr) :=
  w[x]?

/-- The map with the entry of a name set. -/
@[irreducible] def StoreWrites.insert (w : StoreWrites) (x : CoreIdent)
    (e : Option Expression.Expr) : StoreWrites :=
  Std.TreeMap.insert w x e

/-- The map without an entry for a name. -/
@[irreducible] def StoreWrites.erase (w : StoreWrites) (x : CoreIdent) : StoreWrites :=
  Std.TreeMap.erase w x

/-- Core's language-fixed data for the monadic interpreter: the executable
    value predicates, the fuel-bounded evaluator, the denotation of runtime values (a runtime
    value denotes only if it passes `isValue` and type checks against the factory, so it is a
    value expression whose operator annotations agree with their signatures), and the
    interpreter store's entries in a `Std.TreeMap` ordered by `identCmp` (`StoreWrites`).
    The per-run knobs (`haltOn`/`oracleConfig`) stay in `ReplayCfg`. -/
instance : InterpLang Expression where
  RFactory := Lambda.Factory CoreLParams
  rfactory F := F.factory
  ops := replayValueOps
  boundedEval := evalBounded
  denote F r :=
    if Lambda.LExpr.isValue F.factory r && (r.typeCheckWith F.factory []).isSome then
      Lambda.LExpr.denoteEval F ((fun _ => none) : Lambda.ValStore CoreLParams) r
    else none
  typeOf := fun f v => (v.typeCheckWith f []).map (Lambda.LTy.forAll [])
  eqModuloMeta := Lambda.LExpr.eqModuloMeta
  Writes := StoreWrites
  writesEmpty := ∅
  writesFind? := StoreWrites.find?
  writesInsert := StoreWrites.insert
  writesErase := StoreWrites.erase
  writesFind?_empty _ := by unfold StoreWrites.find?; exact Std.TreeMap.getElem?_emptyc
  writesFind?_insert_self _ _ _ := by
    unfold StoreWrites.find? StoreWrites.insert; exact Std.TreeMap.getElem?_insert_self
  writesFind?_insert_ne _ _ _ _ h := by
    unfold StoreWrites.find? StoreWrites.insert
    rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare (Ne.symm h))]
  writesFind?_erase_self _ _ := by
    unfold StoreWrites.find? StoreWrites.erase; exact Std.TreeMap.getElem?_erase_self
  writesFind?_erase_ne _ _ _ h := by
    unfold StoreWrites.find? StoreWrites.erase
    rw [Std.TreeMap.getElem?_erase, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare (Ne.symm h))]

/-- Bounded evaluation of a list of expressions with `evalBounded`: `Calls.evalBoundedList` at
    `Expression`. -/
abbrev evalBoundedList (fuel : Nat) (factory : Lambda.Factory CoreLParams)
    (store : RStore Expression) (es : List Expression.Expr) : Option (List Expression.Expr) :=
  Calls.evalBoundedList fuel factory store es

/-- Core's command stepper, generic over the effect monad `m`: the call-aware stepper
    `Calls.stepCmd` at `Expression`, in `CallMode.contract` (an opaque callee runs as its
    contract, as in the reference semantics).  `depth` is the remaining call-depth budget. -/
abbrev replayStepCmd {m : Type → Type} [Monad m] [InterpEffects Expression m]
    [MonadExcept StopReason m] [InterpMeter Expression m] (π : String → Option Procedure)
    (depth : Nat) :
    StepCmdM Expression Command m :=
  Calls.stepCmd π .contract depth

/-- Core's run loop, generic over the effect monad `m`: the call-aware driver
    `Calls.runCallInterp` at `Expression` in `CallMode.contract`, nesting at most `maxCallDepth`
    calls.  Each instance
    only chooses `m` (for replay, `m := ReplayM Expression`). -/
abbrev runCoreInterp {m : Type → Type} [Monad m] [InterpEffects Expression m]
    [MonadExcept StopReason m] [InterpMeter Expression m] (π : String → Option Procedure)
    (fuel : Nat) (cfg : IConfig Expression Command)
    (maxCallDepth : Nat := defaultMaxCallDepth) : m (IConfig Expression Command) :=
  Calls.runCallInterp π .contract fuel cfg maxCallDepth

/-- Target-id match of an event (`Calls.targetReached` at `Expression`): an `.assert` or `.cover`
    whose `label` and metadata match `target`, with no evaluation of the condition. -/
abbrev targetReached (target : AssertId Expression) : IEvent Expression → Bool :=
  Calls.targetReached target

end -- public section

end Core
