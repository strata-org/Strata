/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.Model
public import Strata.Languages.Core.Interpreter
public import Strata.DL.Imperative.Counterexample.Valuation
import all Strata.DL.Imperative.Counterexample.Valuation

/-! # From level (c) to level (b): the valuation a solver model denotes, and its check

The `(c) → (b)` translation turns a lifted solver model (`FlaggedLExprModel`) into a
level-`(b)` counterexample, a runtime valuation of the obligation's variables
(`modelValuation`, self-completed with `valuationDefaults`), and decides it against the
obligation with the runtime VC check `runVCCheck`.  `runVCCheck` computes the verdict of the
shared genuineness implementation `Imperative.valuationObligationCheck'` instantiated with
the fuel-bounded evaluator `Core.evalBounded`, as one counted evaluation within a budget of
evaluator steps (`countedObligationCheck`, `cantValidate` when the budget runs out).  Its
verdict is an
`Imperative.CEValidationVerdict String`, printed by `CEValidationVerdict.describe`.  The
module has no dependency on the verification pipeline.

The values a model gives uninterpreted constants (a `ConstInterp`) enter the check through
the factory: `withConsts F I` is the factory in which each constant that `I` interprets has
its value as an inlined body, so evaluation under it reads the constant as that value and
every other operator as in `F`; `IsValuationObligationCexWith` is the level-`(b)`
counterexample property under it.

Key definitions: `flaggedModelToValuation`, `valuationDefaults`, `completeValuation`,
`modelValuation`, `countedObligationCheck`, `runVCCheck`, `runModelVCCheck`, `DistinctLiteralsAt`,
`withConsts`, `IsValuationObligationCexWith`.
-/

namespace Core

open _root_.Lambda Imperative

public section

/-- The `(c) → (b)` producer: turn the flagged solver model into the level-`(b)`
    counterexample — a runtime *valuation* (`RStore Expression`).  It keeps the
    bindings whose SMT term was successfully converted to a Core value (the
    `true`-flagged entries) and drops the flags; a name with no liftable binding
    is left unassigned (`none`).  Its self-completion `modelValuation` is the
    valuation that validity is decided against and that the `(b) → (a)`
    translation consumes. -/
def flaggedModelToValuation (model : FlaggedLExprModel) : RStore Expression :=
  fun name =>
    (model.find? fun (candidate, _, liftable) => liftable && candidate == name)
      |>.map (fun (_, value, _) => value)

/-- The defaults `completeValuation` binds for the obligation `obligation`: each name the
    obligation reads (`obligationReadVars`) mapped to the canonical value, in the factory `F`
    (`defaultValueIn`), of the type of its first typed read that has one. -/
def valuationDefaults (F : @Lambda.Factory CoreLParams) (obligation : ProofObligation Expression) :
    Std.HashMap Expression.Ident Expression.Expr :=
  (obligationReadVars obligation).foldl (fun m (name, mty) =>
    if m.contains name then m else
      match defaultValueIn F mty with
      | some v => m.insert name v
      | none => m) {}

/-- **Self-complete a level-`(b)` valuation.**  A solver model is *partial*: it
    assigns only what the query constrained, so a variable the verification
    condition happens to read may be absent (it is irrelevant to satisfiability, or
    its value was not liftable).  Reading it leaves the evaluation stuck, and the
    obligation check then reports `cantValidate` even though a counterexample
    exists.  Bind every such name to a canonical value of its annotated type.

    This cannot manufacture a false counterexample: validity is still *decided by
    evaluating* the assumptions and the goal under the completed valuation, so a
    completion that contradicts the model makes the assumptions reduce to `false`
    (`spurious`), never a spurious `genuine`.  It mirrors the self-completion
    `valuationToEnv` performs at level `(a)`, so both levels read the same store.

    `defaults` is the map `valuationDefaults` computes: a name the store leaves unbound
    gets its value in `defaults`, the canonical value of the type of its *first* typed
    read that has one. -/
def completeValuation (defaults : Std.HashMap Expression.Ident Expression.Expr)
    (store : RStore Expression) : RStore Expression :=
  fun name =>
    match store name with
    | some v => some v
    | none => defaults[name]?

/-- The level-`(b)` valuation a solver model denotes: the liftable bindings,
    self-completed with the defaults `defaults` of the obligation (`valuationDefaults`,
    `completeValuation`).  This is the store both the level-`(b)` check and the
    `(b) → (a)` reconstruction use, so the counterexample that is validated is the one
    that is lifted. -/
def modelValuation (defaults : Std.HashMap Expression.Ident Expression.Expr)
    (model : FlaggedLExprModel) : RStore Expression :=
  completeValuation defaults (flaggedModelToValuation model)

/-- The text of a runtime VC check's verdict: `genuine` (the model satisfies the obligation's
    satisfying condition), `spurious` (it does not), or `can't-validate` with the reason the
    evaluator got stuck. -/
def _root_.Imperative.CEValidationVerdict.describe : CEValidationVerdict String → String
  | .genuine => "genuine"
  | .spurious => "spurious"
  | .cantValidate reason => s!"can't-validate: {reason}"

/-! ## The counted VC check

The VC check `valuationObligationCheck'` at the runtime evaluator `evalBounded fuel`, with every
evaluation counted by `evalBoundedCounted` and one budget threaded through all of them in the
order the check performs them. Each piece returns `none` when the budget runs out, else what the
corresponding piece of the check returns with the steps left. -/

/-- The Boolean reduction (`reduceBool'`) of the result `r` of an evaluation under the runtime
    evaluator at fuel `fuel`: `.isTrue` or `.isFalse` for a value equal up to metadata to the
    true or false literal, `.stuck` for any other value and for no value. -/
def countedReduction (fuel : Nat) (F : @Lambda.Factory CoreLParams)
    (r : Option Expression.Expr) : BReduction :=
  r.elim .stuck fun v =>
    if (ObligationEvaluator.runtime (P := Expression) (evalBounded fuel)).isTt F v then .isTrue
    else if (ObligationEvaluator.runtime (P := Expression) (evalBounded fuel)).isFf F v then
      .isFalse
    else .stuck

/-- `reduceBool'` of `e` under the store `store`, counted from the budget `b`. -/
def countedReduceBool (F : @Lambda.Factory CoreLParams) (fuel : Nat) (store : RStore Expression)
    (e : Expression.Expr) (b : Nat) : Option (BReduction × Nat) :=
  (evalBoundedCounted fuel b F store e).map fun (r, b) => (countedReduction fuel F r, b)

/-- `extendWithVarDecls'` of the path condition `pc` from the store `store`, counted from the
    budget `b`: the extended store (`none` when a definition's value does not evaluate or fails
    the value check) and the steps left. -/
def countedExtend (F : @Lambda.Factory CoreLParams) (fuel : Nat) (store : RStore Expression) :
    PathCondition Expression → Nat → Option (Option (RStore Expression) × Nat)
  | [], b => some (some store, b)
  | .varDecl name ty (.det e) :: rest, b =>
    match evalBoundedCounted fuel b F store e with
    | none => none
    | some (none, b) => some (none, b)
    | some (some v, b) =>
      if (ObligationEvaluator.runtime (P := Expression) (evalBounded fuel)).valOk F v ty then
        countedExtend F fuel (fun y => if y = name then some v else store y) rest b
      else some (none, b)
  | _ :: rest, b => countedExtend F fuel store rest b

/-- The extension of the store `store` by the path conditions `pcs` in order (`countedExtend`
    of each), counted from the budget `b`; a failed extension ends it. -/
def countedExtendAll (F : @Lambda.Factory CoreLParams) (fuel : Nat) :
    RStore Expression → PathConditions Expression → Nat →
      Option (Option (RStore Expression) × Nat)
  | store, [], b => some (some store, b)
  | store, pc :: rest, b =>
    match countedExtend F fuel store pc b with
    | none => none
    | some (none, b) => some (none, b)
    | some (some store, b) => countedExtendAll F fuel store rest b

/-- The values of `es` under the store `store` (the `mapM` of the evaluator), counted from the
    budget `b`; the first expression with no value ends it with `none`. -/
def countedEvalList (F : @Lambda.Factory CoreLParams) (fuel : Nat) (store : RStore Expression) :
    List Expression.Expr → Nat → Option (Option (List Expression.Expr) × Nat)
  | [], b => some (some [], b)
  | e :: es, b =>
    match evalBoundedCounted fuel b F store e with
    | none => none
    | some (none, b) => some (none, b)
    | some (some v, b) =>
      (countedEvalList F fuel store es b).map fun (r, b) => (r.map (v :: ·), b)

/-- `entryHolds'` of the path-condition entry `x` under the store `store`, counted from the
    budget `b`. -/
def countedEntryHolds (F : @Lambda.Factory CoreLParams) (fuel : Nat) (store : RStore Expression)
    (x : PathConditionEntry Expression) (b : Nat) : Option (BReduction × Nat) :=
  match x with
  | .assumption _ e _ => countedReduceBool F fuel store e b
  | .varDecl _ _ _ => some (.isTrue, b)
  | .distinct _ es =>
    (countedEvalList F fuel store es b).map fun
      | (none, b) => (.stuck, b)
      | (some vs, b) =>
        (if vs.Pairwise fun v w =>
            (ObligationEvaluator.runtime (P := Expression) (evalBounded fuel)).sameVal F v w = false
          then .isTrue else .isFalse, b)

/-- The conjunction (`BReduction.and`) of `a` with `entryHolds'` of each entry of `xs` in order
    under the store `store`, counted from the budget `b`. -/
def countedAssumptionsHold (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (store : RStore Expression) :
    BReduction → List (PathConditionEntry Expression) → Nat → Option (BReduction × Nat)
  | a, [], b => some (a, b)
  | a, x :: xs, b =>
    match countedEntryHolds F fuel store x b with
    | none => none
    | some (r, b) => countedAssumptionsHold F fuel store (a.and r) xs b

/-- The part of `countedObligationCheck` after the `.det` definitions are threaded into the
    store: on the extended store `store`, the assumptions, then the goal, counted from the budget
    `b`; the verdict with the steps left, or `none` when the budget runs out. -/
def countedCheckOn (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (ob : ProofObligation Expression) (store : RStore Expression) (b : Nat)
    (isValidityCheck : Bool) : Option (CEValidationVerdict String × Nat) :=
    match countedAssumptionsHold F fuel store .isTrue ob.assumptions.flatten b with
    | none => none
    | some (a, b) =>
      match countedReduceBool F fuel store ob.obligation b with
      | none => none
      | some (q, b) => some
        ((match a, q with
          | .stuck, _ => .cantValidate "path condition did not reduce to a boolean"
          | _, .stuck => .cantValidate "goal did not reduce to a boolean"
          | .isTrue, qb =>
            if isValidityCheck then
              (match qb with | .isFalse => .genuine | _ => .spurious)
            else
              (match qb with | .isTrue => .genuine | _ => .spurious)
          | _, _ => .spurious), b)

/-- The VC check of the obligation `ob` under the valuation `σ` in the factory `F`, as
    `valuationObligationCheck'` at the runtime evaluator `evalBounded fuel` computes it (the
    `.det` definitions threaded into the store, then the assumptions, then the goal), with every
    evaluation counted by `evalBoundedCounted` from one budget `budget`: the verdict of that
    check with the steps it leaves, or `none` when the budget runs out. `isValidityCheck`
    selects the satisfying condition, as in `valuationObligationCheck'`. -/
def countedObligationCheck (F : @Lambda.Factory CoreLParams) (fuel budget : Nat)
    (ob : ProofObligation Expression) (σ : RStore Expression) (isValidityCheck : Bool) :
    Option (CEValidationVerdict String × Nat) :=
  match countedExtendAll F fuel σ ob.assumptions budget with
  | none => none
  | some (none, b) => some (.cantValidate "varDecl RHS did not reduce", b)
  | some (some store, b) => countedCheckOn F fuel ob store b isValidityCheck

/-! ## The runtime evaluator of the check -/

/-- The runtime evaluator of the VC check at fuel `fuel`. -/
abbrev bcRuntime (fuel : Nat) :
    ObligationEvaluator Expression (@Lambda.Factory CoreLParams) Expression.Expr :=
  .runtime (evalBounded fuel)

/-- The values the runtime check computes for the `.distinct` entries of `obligation` on the
    store `s` are primitive literals (`LConst.isPrimitive`), the literals whose values are equal
    only when the literals are. -/
@[expose] def DistinctLiteralsAt (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (s : RStore Expression) (obligation : ProofObligation Expression) : Prop :=
  ∀ l es, PathConditionEntry.distinct l es ∈ obligation.assumptions.flatten →
    ∀ rs, es.mapM (evalBounded fuel F s) = some rs → ∀ r ∈ rs,
      ∃ c, c.isPrimitive = true ∧ r = .const default c

/-- Whether a value of the runtime check is a primitive literal (`LConst.isPrimitive`), with
    any metadata: two such values are the same value exactly when they are equal up to
    metadata. -/
@[expose] def isDistinctLiteral : Expression.Expr → Bool
  | .const _ c => c.isPrimitive
  | _ => false

/-- Whether every value the runtime check computes for a `.distinct` entry of `obligation` on the
    store `s` is a primitive literal (`isDistinctLiteral`): the values on which the check, which
    compares values up to metadata, decides a `.distinct` fact. -/
@[expose] def distinctLiteralsAt (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (s : RStore Expression) (obligation : ProofObligation Expression) : Bool :=
  obligation.assumptions.flatten.all fun
    | .distinct _ es => (es.mapM (evalBounded fuel F s)).all (·.all isDistinctLiteral)
    | _ => true

/-- Whether some assumption of `obligation` is a `.distinct` entry. -/
@[expose] def hasDistinct (obligation : ProofObligation Expression) : Bool :=
  obligation.assumptions.flatten.any fun
    | .distinct _ _ => true
    | _ => false

/-- Whether every value computed for a `.distinct` entry of `xs` under the store `store` is a
    primitive literal (`isDistinctLiteral`), as `distinctLiteralsAt` decides it, counted from the
    budget `b` (`countedEvalList` of each entry's expressions): the answer and the steps left,
    `none` when the budget runs out. -/
def countedDistinctLiterals (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (store : RStore Expression) :
    List (PathConditionEntry Expression) → Nat → Option (Bool × Nat)
  | [], b => some (true, b)
  | .distinct _ es :: xs, b =>
    match countedEvalList F fuel store es b with
    | none => none
    | some (r, b) =>
      if r.all (·.all isDistinctLiteral) then countedDistinctLiterals F fuel store xs b
      else some (false, b)
  | _ :: xs, b => countedDistinctLiterals F fuel store xs b

/-- Run the VC check for a lifted model against an obligation under the
    fuel-bounded evaluator, from `w` steps of work.  `isValidityCheck = true` asks whether the
    model is a counterexample (`A ∧ ¬Q` satisfiable); `false` asks whether the point is
    coverable (`A ∧ Q` satisfiable).  The check cannot validate when a `.distinct` entry
    evaluates, on the store the check threads, to a value other than a primitive literal
    (`distinctLiteralsAt`): two such other values, for example two maps stored in different
    orders, can be the same value though they differ as expressions. The store is extended
    once, for the guard and the check, only when `obligation` has a `.distinct` entry
    (`hasDistinct`). The extension (`countedExtendAll`), the guard (`countedDistinctLiterals`)
    and the check (`countedCheckOn`; `countedObligationCheck` without a `.distinct` entry) draw
    on the `w` steps, each from what the one before leaves; a check that needs more is
    `cantValidate`. Returns the verdict and the steps left (`0` when the check runs out). -/
@[expose] def runVCCheckW (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (liftedModel : List (Expression.Ident × Lambda.LExpr CoreLParams.mono × Bool))
    (obligation : ProofObligation Expression)
    (isValidityCheck : Bool) (w : Nat) : CEValidationVerdict String × Nat :=
  let store := modelValuation (valuationDefaults F obligation) liftedModel
  let outOfWork : CEValidationVerdict String × Nat :=
    (.cantValidate s!"the check ran out of its work budget ({w} steps)", 0)
  if !hasDistinct obligation then
    (countedObligationCheck F fuel w obligation store isValidityCheck).getD outOfWork
  else
    match countedExtendAll F fuel store obligation.assumptions w with
    | none => outOfWork
    | some (none, b) => (.cantValidate "varDecl RHS did not reduce", b)
    | some (some s, b) =>
      match countedDistinctLiterals F fuel s obligation.assumptions.flatten b with
      | none => outOfWork
      | some (false, b) =>
        (.cantValidate "a distinct fact over a value other than a primitive literal", b)
      | some (true, b) => (countedCheckOn F fuel obligation s b isValidityCheck).getD outOfWork

/-- The verdict of the VC check of a lifted model (`runVCCheckW`) from the `liftWorkBudget` steps
    of the `LiftWorkBudget` instance. -/
@[expose] def runVCCheck [LiftWorkBudget] (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (liftedModel : List (Expression.Ident × Lambda.LExpr CoreLParams.mono × Bool))
    (obligation : ProofObligation Expression)
    (isValidityCheck : Bool) : CEValidationVerdict String :=
  (runVCCheckW F fuel liftedModel obligation isValidityCheck liftWorkBudget).1

/-- An advisory verdict record for one obligation: its label and the validator's
    verdict. -/
def formatVerdictRecord (label : String) (v : CEValidationVerdict String) : String :=
  s!"{label}: {v.describe}"

/-- Whether an expression holds a map literal (a `mapConst` constant). -/
def exprHoldsMapConst : Expression.Expr → Bool
  | .const _ (.mapConst ..) => true
  | .app _ f a => exprHoldsMapConst f || exprHoldsMapConst a
  | _ => false

/-- The variables the obligation reads (`obligationReadVars`) that the model gives no liftable value
    and whose default (`valuationDefaults`) holds a map literal. The query asks the solver for
    every constant it declares except defined and generated names (`SMT.isReportedName`), so
    such a variable either has a value the read-back lost (a long `store` chain, z3's
    `(_ as-array k!0)`) or is not declared by the query, because no term the query sends
    mentions it. A default would stand for a value the solver did not choose. -/
def unliftedMapInputs (F : @Lambda.Factory CoreLParams) (obligation : ProofObligation Expression)
    (liftedModel : List (Expression.Ident × Lambda.LExpr CoreLParams.mono × Bool)) :
    List Expression.Ident :=
  let defaults := valuationDefaults F obligation
  ((obligationReadVars obligation).map (·.1)).eraseDups.filter fun n =>
    !(liftedModel.any fun (m, _, l) => l && m == n) && (defaults[n]?.any exprHoldsMapConst)

/-- The VC check of a solver model: `runVCCheck`, except that it reports `cantValidate` when a
    variable the obligation reads has no liftable value in the model and a default holding a map
    literal (`unliftedMapInputs`), so the check gives no map input a default. -/
def runModelVCCheck [LiftWorkBudget] (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (liftedModel : List (Expression.Ident × Lambda.LExpr CoreLParams.mono × Bool))
    (obligation : ProofObligation Expression)
    (isValidityCheck : Bool) : CEValidationVerdict String :=
  match unliftedMapInputs F obligation liftedModel with
  | [] => runVCCheck F fuel liftedModel obligation isValidityCheck
  | n :: _ => .cantValidate s!"the model gives {n.name} no value that reads back as a map literal"

/-- `runModelVCCheck` from the `liftWorkBudget` steps, with the steps the check leaves (all of them
    when it reports a missing map input without evaluating). -/
def runModelVCCheckW [LiftWorkBudget] (F : @Lambda.Factory CoreLParams) (fuel : Nat)
    (liftedModel : List (Expression.Ident × Lambda.LExpr CoreLParams.mono × Bool))
    (obligation : ProofObligation Expression)
    (isValidityCheck : Bool) : CEValidationVerdict String × Nat :=
  match unliftedMapInputs F obligation liftedModel with
  | [] => runVCCheckW F fuel liftedModel obligation isValidityCheck liftWorkBudget
  | n :: _ =>
    (.cantValidate s!"the model gives {n.name} no value that reads back as a map literal",
      liftWorkBudget)


/-- `f` with the value `I` gives it as an inlined body, when `f` is an uninterpreted
    constant that `I` interprets; `f` itself otherwise. -/
@[expose] def interpretConst (I : ConstInterp) (f : LFunc CoreLParams) : LFunc CoreLParams :=
  match I.lookup f.name.name with
  | some v =>
    if isUninterpretedConst f then { f with body := some v, attr := f.attr.push .inline }
    else f
  | none => f

/-- `F` with every uninterpreted constant that `I` interprets given its value
    (`interpretConst`); every other function of `F` is unchanged. -/
@[expose] def withConsts (F : @Lambda.Factory CoreLParams) (I : ConstInterp) :
    @Lambda.Factory CoreLParams :=
  if I.isEmpty then F else Factory.ofArray (F.toArray.map (interpretConst I))

/-- A level-`(b)` counterexample with interpreted constants: the runtime valuation `store`
    violates the validity of `obligation` when the uninterpreted constants that `I` interprets
    take their values: for every factory `M` whose runtime factory is `withConsts F I`, every
    semantic valuation `store` denotes under `M` is a counterexample
    (`IsValuationObligationCex`). -/
@[expose] def IsValuationObligationCexWith (F : @Lambda.Factory CoreLParams) (I : ConstInterp)
    (store : RStore Expression) (obligation : ProofObligation Expression) : Prop :=
  ∀ M : Expression.Factory, InterpLang.rfactory M = withConsts F I →
    ∀ σ, StoreDenotes M store σ →
      Imperative.IsValuationObligationCex (P := Expression) M σ obligation

end -- public section

end Core
