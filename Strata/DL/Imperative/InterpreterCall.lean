/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.StmtCFGCallSemantics
public import Strata.DL.Imperative.InterpreterCallSimpAttr
public import Strata.DL.Imperative.InterpreterReplay
public import Strata.DL.Imperative.InterpreterCFG
import Strata.DL.Imperative.InterpreterReplayTactics
public import Strata.DL.Imperative.InterpreterReplayProps

/-! # The call-aware monadic-interpreter stepper, over any `PureExpr`

`Calls.stepCmd π` steps a `CmdExt P` command: a base command through the generic
`stepBaseCmdStore`, and a `.call` as an **exact run-to-completion** of the callee
body in the same effect monad, at strictly smaller fuel: a structured body through the
Imperative driver `runInterp`, a CFG body through the CFG driver `runInterpCFG`.  It follows the
reference rule `Calls.EvalCmdExtE.call_sem`: `callEntryStore` is its `InitCallFrame`, the
argument evaluation and `out` read its other `CallEntry` premises, the trailing
`readVarList`/`bindPositional` pair its `CallExit`, and the callee's pre- and postconditions
are **emitted** around the body run (never adjudicated), clause by clause: a non-`free` one as
a check event, then every one as an assumption event (`rPreconditionEvents`,
`rPostconditionEvents`).
A call whose callee runs as its contract in the stepper's `CallMode` (an opaque callee under
`CallMode.contract`, an abstract one under either mode) follows
`Calls.EvalCmdExtE.call_abstract_sem`: its preconditions are emitted as for a body run, its
output formals are havocked through `choose`, and its postconditions are emitted as assumption
events with their site metadata (`runAbstractCallee`). The replay theorems are stated at
`CallMode.contract`, the mode that matches the reference semantics.

An unresolved callee and a positional arity mismatch are refused.

It also defines, over this stepper, the target-event predicates `assertFailureHalt` and
`targetReached` and the replay verdicts `genuine`, `genuineFeasible`, `genuineEnforced`.

Lemmas about these definitions are in `InterpreterCallProps.lean`. -/

namespace Imperative

public section

namespace Calls

variable {P : PureExpr}

/-! ## Executable call helpers -/

/-- Evaluate a list of expressions with the language's fuel-bounded evaluator,
    short-circuiting to `none` if any does not reduce. -/
@[expose] def evalBoundedList [InterpLang P] (fuel : Nat) (factory : InterpLang.RFactory P)
    (store : RStore P) : List P.Expr → Option (List P.Expr)
  | [] => some []
  | expr :: rest =>
    match InterpLang.boundedEval (P := P) fuel factory store expr with
    | some value => (evalBoundedList fuel factory store rest).map (value :: ·)
    | none => none

/-- `evalBoundedList` through `InterpMeter.evalE`: evaluate the expressions in turn, each with
    `evalE`, stopping at the first that does not reduce, then continue `k` with the values, or
    with `none` if one does not reduce. -/
@[expose] def evalListE [InterpLang P] {m : Type → Type} [InterpMeter P m] {α : Type}
    (fuel : Nat) (factory : InterpLang.RFactory P) (store : RStore P) :
    List P.Expr → (Option (List P.Expr) → m α) → m α
  | [], k => k (some [])
  | expr :: rest, k => InterpMeter.evalE (P := P) fuel factory store expr fun r => match r with
    | some value => evalListE fuel factory store rest fun vs => k (vs.map (value :: ·))
    | none => k none

/-- Under the unmetered meter, `evalListE` continues with `evalBoundedList`'s result. -/
@[simp] theorem evalListE_unmetered [InterpLang P] {m : Type → Type} {α : Type} (fuel : Nat)
    (factory : InterpLang.RFactory P) (store : RStore P) (es : List P.Expr)
    (k : Option (List P.Expr) → m α) :
    evalListE (m := m) fuel factory store es k = k (evalBoundedList fuel factory store es) := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih => cases h : InterpLang.boundedEval (P := P) fuel factory store e <;>
      simp [evalListE, evalBoundedList, h, ih]

/-- A point update of a store of any value type (runtime or semantic). -/
@[expose] def storeUpdate [DecidableEq P.Ident] {V : Type _} (σ : P.Ident → Option V) (x : P.Ident)
    (v : V) : P.Ident → Option V :=
  fun y => if y = x then some v else σ y

/-- On semantic stores, `storeUpdate` is `SemanticStore.update`. -/
theorem storeUpdate_eq_update [DecidableEq P.Ident] (σ : SemanticStore P) (x : P.Ident)
    (v : P.Val) : storeUpdate σ x v = SemanticStore.update σ x v := rfl

/-- Positionally bind names to values on top of a store (point updates, in order).
    Extra names or extra values are dropped. -/
@[expose] def bindPositional [DecidableEq P.Ident] {V : Type _} (store : P.Ident → Option V)
    (names : List P.Ident) (values : List V) : P.Ident → Option V :=
  match names, values with
  | name :: names, value :: values =>
    bindPositional (storeUpdate store name value) names values
  | _, _ => store

/-- Read a list of variables from a store, short-circuiting to `none` if any is
    undefined. -/
@[expose] def readVarList {V : Type _} (store : P.Ident → Option V) :
    List P.Ident → Option (List V)
  | [] => some []
  | name :: rest =>
    match store name with
    | some value => (readVarList store rest).map (value :: ·)
    | none => none

/-- The typed write-back check of a call: every written-back value passes the runtime value check
    `isValue` and has the type of the value its target held before the call (`sameType`), pairing
    the targets' previous values `olds` with the written values `vals` positionally. -/
@[expose] def writeBackTyped {RF : Type} (ops : ReplayValueOps P RF) (f : RF)
    (olds vals : List P.Expr) : Bool :=
  (olds.zip vals).all fun (o, v) => ops.isValue f v && ops.sameType f o v

section Stepper

variable [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

/-- `withOldSnapshots` over stores of any value type (runtime or semantic): every name of
    `snapshot` is also readable under its `old` name. -/
@[expose] def withOldSnapshotsV {V : Type _} (snapshot : List P.Ident) (σ : P.Ident → Option V) :
    P.Ident → Option V :=
  fun id =>
    match snapshot.find? (fun g => HasOldIdent.mkOld g == id) with
    | some g => σ g
    | none   => σ id

/-- On semantic stores, `withOldSnapshotsV` is `withOldSnapshots`. -/
theorem withOldSnapshotsV_eq (snapshot : List P.Ident) (σ : SemanticStore P) :
    withOldSnapshotsV snapshot σ = withOldSnapshots snapshot σ := rfl

omit [ProcedureTypeInstantiation P Hdr] in
/-- The runtime counterpart of `assumeEvents`: every clause of `checks`, free clauses included,
    as a runtime assume event at the runtime snapshot `(rf, σ)`. -/
@[expose] def rAssumeEvents {RF : Type} (rf : RF) (σ : RStore P)
    (checks : ListMap String (Check P)) : List (REvent P RF) :=
  checks.toList.map fun (label, check) =>
    .assume { factory := rf, store := σ, label := label, expr := check.expr,
              metadata := check.md }

omit [ProcedureTypeInstantiation P Hdr] in
/-- The runtime counterpart of `assertThenAssumeEvents`: each clause of `checks` at the runtime
    snapshot `(rf, σ)`, a non-free one as a runtime check event with metadata
    `assertMd check.md`, then every one as a runtime assume event with metadata
    `assumeMd check.md`. -/
@[expose] def rAssertThenAssumeEvents {RF : Type} (rf : RF) (σ : RStore P)
    (assertMd assumeMd : MetaData P → MetaData P) (checks : ListMap String (Check P)) :
    List (REvent P RF) :=
  checks.toList.flatMap fun (label, check) =>
    (if check.attr = .Default then
      [.check { factory := rf, store := σ, label := label, expr := check.expr,
                metadata := assertMd check.md }]
    else []) ++
    [.assume { factory := rf, store := σ, label := label, expr := check.expr,
               metadata := assumeMd check.md }]

/-- The runtime counterpart of `preconditionEvents` at the runtime snapshot `(rf, σ)`. -/
@[expose] def rPreconditionEvents {RF : Type} (rf : RF) (σ : RStore P) (callMd : MetaData P)
    (pre : ListMap String (Check P)) : List (REvent P RF) :=
  rAssertThenAssumeEvents rf σ (·.setCallSiteFileRange callMd) id pre

/-- The runtime counterpart of `postconditionEvents` at the runtime snapshot `(rf, σ)`. -/
@[expose] def rPostconditionEvents {RF : Type} (rf : RF) (σ : RStore P) (callMd : MetaData P)
    (post : ListMap String (Check P)) : List (REvent P RF) :=
  rAssertThenAssumeEvents rf σ id (·.setCallSiteFileRange callMd) post

omit [ProcedureTypeInstantiation P Hdr] in
/-- The callee's entry frame `σAO`: a fresh, empty store in which the input formals
    hold the evaluated input values, the output-only formals hold the caller's
    `out`-actual values, and each inout formal is snapshotted under `old`.
    Executable counterpart of `InitCallFrame`. -/
@[expose] def callEntryStore {C : Type} (p : Procedure P C Hdr)
    {V : Type _} (inputVals outOnlyVals : List V) : P.Ident → Option V :=
  let σA := bindPositional (fun _ => none) (ProcedureHeader.inputParams (P := P) p.header)
    inputVals
  let σIO := bindPositional σA (outputOnlyParams (P := P) p.header) outOnlyVals
  withOldSnapshotsV (inoutParams (P := P) p.header) σIO

/-! ## The stepper -/

variable [HasBool P] [DecidableEq P.Expr] [InterpLang P] [HasFvar P]

/-- The callee body run of a `.call`, from the entry frame `entryStore` at the caller's factory
    `fac` and driver fuel `fuel`, over the command stepper `step`; it returns the body's final
    store.  A structured body `ss` runs as `.block "" ss` through `runInterp`, and its final
    store is the store of the terminal configuration.  A CFG body `g` runs through
    `runInterpCFG` from its entry block, each command through `step` at the running store, and
    its final store is the halting store projected through the entry frame (`projectStore`), as
    in `BigStepE`.  A body that does not end in a terminal configuration stops with
    `programCallBodyExited`.  An abstract body has no statements to run, and stops with
    `unsupportedAbstractBody`; `stepCmd` runs the contract of an abstract callee instead
    (`runAbstractCallee`), as it does for every callee its call mode runs as its contract
    (`CallMode.runsContract`). -/
@[expose] def runCallee {m : Type → Type} [Monad m] [InterpEffects P m] [MonadExcept StopReason m]
    [InterpMeter P m] {CmdT : Type} [CmdDefs P CmdT] (step : StepCmdM P CmdT m) (procName : String)
    (body : Body P CmdT)
    (fac : InterpLang.RFactory P) (fuel : Nat) (entryStore : RStore P) : m (RStore P) :=
  match body with
  | .structured ss _ => do
    let finalCfg ← runInterp step fuel
      (.stmt (.block "" ss #[])
        { store := .ofStore entryStore, factory := fac })
    let .terminal finalEnv := finalCfg
      | throw (.programCallBodyExited procName)
    pure finalEnv.store.get
  | .cfg g _ => do
    let finalCfg ← runInterpCFG step.toStore fuel (.atBlock g g.entry
        { store := .ofStore entryStore, factory := fac })
    let .terminal ρEnd := finalCfg
      | throw (.programCallBodyExited procName)
    pure (RStore.project entryStore ρEnd.store.get)
  | .abstract => throw (.unsupportedAbstractBody procName)

/-- Havoc the names `names` of the store `st` in turn, each as a nondeterministic `set`
    through `stepBaseCmdStore` at fuel `fuel` and factory `fac`: the executable counterpart of
    `Calls.HavocVars`. -/
@[expose] def havocVarList {m : Type → Type} [Monad m] [InterpEffects P m]
    [MonadExcept StopReason m] [InterpMeter P m] (fuel : Nat) (fac : InterpLang.RFactory P) :
    List P.Ident → IStore P → m (IStore P)
  | [], st => pure st
  | name :: names, st => do
    let st ← stepBaseCmdStore fuel fac st (.set (P.ofIdent name) .nondet MetaData.empty)
    havocVarList fuel fac names st

/-- The contract run of a call to a callee run as its contract, from its entry frame `entryStore` at the
    caller's factory `fac`: havoc the output formals `outputNames` (`havocVarList`, at fuel
    `fuel`), emit every clause of `post` as an assumption at the post-havoc frame, and return
    that frame.  The executable counterpart of the `HavocVars` and `assumeEvents` premises of
    `EvalCmdExtE.call_abstract_sem`. -/
@[expose] def runAbstractCallee {m : Type → Type} [Monad m] [InterpEffects P m]
    [MonadExcept StopReason m] [InterpMeter P m] (fuel : Nat) (fac : InterpLang.RFactory P)
    (outputNames : List P.Ident) (post : ListMap String (Check P)) (entryStore : RStore P) :
    m (RStore P) := do
  let havocked ← havocVarList fuel fac outputNames (.ofStore entryStore)
  (rAssumeEvents fac havocked.get post).forM (InterpEffects.emit (P := P))
  pure havocked.get

/-- What an extension command's run gives the stepper: the store it ends in, or a call of
    `procName`, from the environment `env` it reached, with the call's arguments, metadata and the
    instantiation `inst` of its callee, which the stepper runs as it runs a call. -/
inductive ExtStep (P : PureExpr) [InterpLang P] (CmdT : Type) (Hdr : Type) [DecidableEq Hdr]
    [Inhabited Hdr] where
  /-- The command ends in the store `store`. -/
  | done (store : IStore P)
  /-- The command resolves to a call from the environment `env`. -/
  | call (env : IEnv P) (procName : String) (args : List (CallArg P)) (md : MetaData P)
      (inst : Procedure P CmdT Hdr → Option (Procedure P CmdT Hdr))

inductive CmdView (P : PureExpr) [InterpLang P] (CmdT : Type) (Hdr : Type) [DecidableEq Hdr]
    [Inhabited Hdr] (m : Type → Type) where
  | base (c : Cmd P)
  | call (procName : String) (args : List (CallArg P)) (md : MetaData P)
      (inst : Procedure P CmdT Hdr → Option (Procedure P CmdT Hdr))
  | ext (run : Nat → IEnv P → m (ExtStep P CmdT Hdr))

@[expose] def CmdExt.view {m : Type → Type} :
    CmdExt P → CmdView P (CmdExt P) Hdr m
  | .cmd c => .base c
  | .call procName tyArgs args md =>
    .call procName args md fun p => ProcedureTypeInstantiation.instantiate p (tyArgs.getD [])

/-- How a language enters, runs, reads by contract and leaves a callee, for the call protocol
    `callBody` of the effect monad `m`: the entry frame of a call of `procName` to `p` from `env`
    with the arguments `args` (`enter`, at fuel `fuel`), the run of a callee body over the stepper
    `step` from its entry frame (`runBody`), the run of a callee that the call mode reads by its
    contract (`contract`), and the store the caller goes on in once the callee ended in its final
    store (`leave`). Core's protocol is `CallProtocol.core`; a language with more state, such as
    globals copied in and out of a call, or with exceptions that leave a callee body, gives its
    own. -/
class CallProtocol (P : PureExpr) [InterpLang P] (CmdT : Type) (Hdr : Type) [DecidableEq Hdr]
    [Inhabited Hdr] (m : Type → Type) where
  enter : Nat → IEnv P → Procedure P CmdT Hdr → String → List (CallArg P) →
    {α : Type} → (RStore P → m α) → m α
  runBody : StepCmdM P CmdT m → String → Body P CmdT → InterpLang.RFactory P → Nat → RStore P →
    m (RStore P)
  contract : Nat → InterpLang.RFactory P → Procedure P CmdT Hdr → MetaData P → RStore P →
    m (RStore P)
  leave : IEnv P → Procedure P CmdT Hdr → String → List (CallArg P) → RStore P →
    {α : Type} → (IStore P → m α) → m α

section CoreProtocol

omit [ProcedureTypeInstantiation P Hdr]

variable {m : Type → Type} [Monad m] [InterpEffects P m] [MonadExcept StopReason m]
  [InterpMeter P m] {CmdT : Type} [CmdDefs P CmdT]

/-- The entry of a call under Core's call protocol: evaluate the input arguments at fuel `fuel`,
    read the `out` arguments and build the callee frame (`callEntryStore`). -/
@[expose, core_protocol] def coreEnter (fuel : Nat) (env : IEnv P) (p : Procedure P CmdT Hdr)
    (procName : String) (args : List (CallArg P)) {α : Type} (k : RStore P → m α) : m α := do
  let inArgs := getInputExprs args
  let outArgs := CallArg.getOutArgs args
  let inputNames := ProcedureHeader.inputParams (P := P) p.header
  let outOnlyNames := outputOnlyParams (P := P) p.header
  evalListE fuel env.factory env.store.get inArgs fun inputVals? => do
  let some inputVals := inputVals?
    | throw .expressionDidNotEvaluate
  if inputVals.length ≠ inputNames.length then
    throw (.programCallInputArityMismatch procName)
  let some outOnlyVals := readVarList env.store.get outArgs
    | throw (.programCallLhsUndefined procName)
  if outOnlyVals.length ≠ outOnlyNames.length then
    throw (.programCallOutputArityMismatch procName)
  k (callEntryStore p inputVals outOnlyVals)

/-- The contract run of a callee under Core's call protocol: `runAbstractCallee`, which havocs the
    output formals of the entry frame and emits every postcondition as an assumption at the
    post-havoc frame, following `EvalCmdExtE.call_abstract_sem`. -/
@[expose, core_protocol] def coreContract (fuel : Nat) (fac : InterpLang.RFactory P)
    (p : Procedure P CmdT Hdr) (md : MetaData P) (entryStore : RStore P) : m (RStore P) :=
  runAbstractCallee fuel fac (ProcedureHeader.outputParams (P := P) p.header)
    (checksAtCall md p.spec.postconditions) entryStore

/-- Leaving a callee under Core's call protocol: check that each output has the type of the value
    its target held (`writeBackTyped`) and write the outputs back. -/
@[expose, core_protocol] def coreLeave (env : IEnv P) (p : Procedure P CmdT Hdr)
    (procName : String) (args : List (CallArg P)) (finalStore : RStore P) {α : Type}
    (k : IStore P → m α) : m α := do
  let lhs := CallArg.getLhs args
  let outputNames := ProcedureHeader.outputParams (P := P) p.header
  let some modvals := readVarList finalStore outputNames
    | throw (.programCallOutputUndefinedOnReturn procName)
  if lhs.length ≠ outputNames.length then
    throw (.programCallOutputArityMismatch procName)
  let some oldVals := readVarList env.store.get lhs
    | throw (.programCallLhsUndefined procName)
  if !writeBackTyped (InterpLang.ops (P := P)) env.factory oldVals modvals then
    throw .illTypedValue
  k (env.store.bindPositional lhs modvals)

@[expose, instance_reducible] def CallProtocol.core : CallProtocol P CmdT Hdr m where
  enter := coreEnter
  runBody := runCallee
  contract := coreContract
  leave := coreLeave

end CoreProtocol

omit [ProcedureTypeInstantiation P Hdr] in
/-- Core's call protocol is the call protocol of every effect monad that does not give its own. A
monad that gives its own gets none of Core's theorems about `callBody`, `dispatchCall` and
`stepCmdWith`: they are stated at this instance, and at that monad they are about another stepper
than the one that runs. A proof about such a monad has to take the protocol as an argument. -/
instance (priority := low) instCallProtocolCore {m : Type → Type} [Monad m] [InterpEffects P m]
    [MonadExcept StopReason m] [InterpMeter P m] {CmdT : Type} [CmdDefs P CmdT] :
    CallProtocol P CmdT Hdr m :=
  CallProtocol.core

section CoreProtocolEqs

omit [ProcedureTypeInstantiation P Hdr]

variable {m : Type → Type} [Monad m] [InterpEffects P m] [MonadExcept StopReason m]
  [InterpMeter P m] {CmdT : Type} [CmdDefs P CmdT]

/-- The entry of a call under the default call protocol is `coreEnter`. -/
@[core_protocol] theorem CallProtocol.enter_core (fuel : Nat) (env : IEnv P)
    (p : Procedure P CmdT Hdr) (procName : String) (args : List (CallArg P)) {α : Type}
    (k : RStore P → m α) :
    @CallProtocol.enter P _ CmdT Hdr ‹_› ‹_› m _ fuel env p procName args α k =
      coreEnter fuel env p procName args k := rfl

/-- The body run of a callee under the default call protocol is `runCallee`. -/
@[core_protocol] theorem CallProtocol.runBody_core (step : StepCmdM P CmdT m) (procName : String)
    (body : Body P CmdT) (fac : InterpLang.RFactory P) (fuel : Nat) (σ : RStore P) :
    @CallProtocol.runBody P _ CmdT Hdr ‹_› ‹_› m _ step procName body fac fuel σ =
      runCallee step procName body fac fuel σ := rfl

/-- The contract run of a callee under the default call protocol is `coreContract`. -/
@[core_protocol] theorem CallProtocol.contract_core (fuel : Nat) (fac : InterpLang.RFactory P)
    (p : Procedure P CmdT Hdr) (md : MetaData P) (σ : RStore P) :
    @CallProtocol.contract P _ CmdT Hdr ‹_› ‹_› m _ fuel fac p md σ =
      coreContract fuel fac p md σ := rfl

/-- Leaving a callee under the default call protocol is `coreLeave`. -/
@[core_protocol] theorem CallProtocol.leave_core (env : IEnv P) (p : Procedure P CmdT Hdr)
    (procName : String) (args : List (CallArg P)) (σ : RStore P) {α : Type} (k : IStore P → m α) :
    @CallProtocol.leave P _ CmdT Hdr ‹_› ‹_› m _ env p procName args σ α k =
      coreLeave env p procName args σ k := rfl

end CoreProtocolEqs

omit [ProcedureTypeInstantiation P Hdr] in
/-- The call protocol of a call of `procName` to `p` from `env` in mode `mode`, once its fuel and
    call-depth budget are spent: enter the callee (`CallProtocol.enter`, at fuel `fuel`), emit the
    precondition events (`rPreconditionEvents`: clause by clause, a non-free precondition with the
    call's site metadata, then every precondition as an assumption) at the entry frame, run the
    body (`CallProtocol.runBody`) over `step` at driver fuel `fuel'` and emit the postcondition
    events at the callee's final store (`rPostconditionEvents`), and leave the callee
    (`CallProtocol.leave`). A callee that `mode` runs as its contract (`CallMode.runsContract`)
    runs `CallProtocol.contract` instead of its body; Core's follows
    `EvalCmdExtE.call_abstract_sem`. -/
@[expose] def callBody {m : Type → Type} [Monad m] [InterpEffects P m] [MonadExcept StopReason m]
    {CmdT : Type} [CmdDefs P CmdT] [CallProtocol P CmdT Hdr m] (mode : CallMode)
    (step : StepCmdM P CmdT m) (fuel fuel' : Nat)
    (p : Procedure P CmdT Hdr) (env : IEnv P) (procName : String) (args : List (CallArg P))
    (md : MetaData P) : m (IConfig P CmdT) :=
  CallProtocol.enter fuel env p procName args fun entryStore => do
  (rPreconditionEvents env.factory entryStore md
      p.spec.preconditions).forM (InterpEffects.emit (P := P))
  let finalStore ← if mode.runsContract p.body then
      CallProtocol.contract (CmdT := CmdT) fuel' env.factory p md entryStore
    else do
      let finalStore ← CallProtocol.runBody (Hdr := Hdr) step procName p.body env.factory fuel'
        entryStore
      (rPostconditionEvents env.factory finalStore md p.spec.postconditions).forM
        (InterpEffects.emit (P := P))
      pure finalStore
  CallProtocol.leave env p procName args finalStore fun store' =>
    return .terminal { env with store := store' }

omit [ProcedureTypeInstantiation P Hdr] in
/-- The call dispatch of `stepCmdWith`, shared by a call and by an extension command that resolves
    to one: stop at fuel `0` (`replayFuelExhausted`) or call-depth budget `0` (`callDepthExceeded`),
    look the callee up in `π` and instantiate it with `inst`, and run `callBody` in mode `mode`
    over the stepper `step` at the decremented budget and fuel. `step` takes a proof that the fuel
    decreased, so that `stepCmdWith` can pass itself. -/
@[expose] def dispatchCall {m : Type → Type} [Monad m] [InterpEffects P m]
    [MonadExcept StopReason m] {CmdT : Type} [CmdDefs P CmdT] [CallProtocol P CmdT Hdr m]
    (π : String → Option (Procedure P CmdT Hdr)) (mode : CallMode) (fuel depth : Nat)
    (step : (d k : Nat) → k < fuel → StepCmdM P CmdT m) (env : IEnv P) (procName : String)
    (args : List (CallArg P)) (md : MetaData P)
    (inst : Procedure P CmdT Hdr → Option (Procedure P CmdT Hdr)) : m (IConfig P CmdT) :=
  match fuel, step with
  | 0, _ => throw .replayFuelExhausted
  | fuel' + 1, step =>
    match depth with
    | 0 => throw .callDepthExceeded
    | depth' + 1 =>
    match π procName with
    | none => throw (.unsupportedCalleeNotFound procName)
    | some p₀ =>
    match inst p₀ with
    | none => throw (.programCallTypeArgsMismatch procName)
    | some p =>
      callBody mode (step depth' fuel' (Nat.lt_succ_self _)) (fuel' + 1) fuel' p env procName args
        md

omit [ProcedureTypeInstantiation P Hdr] in
/-- The call-aware command stepper over any command type `CmdT`, generic over the effect monad
    `m`, with `view` telling it what each command is.  `depth` is the remaining call-depth
    budget: how many more calls may nest inside this one.  `around c` wraps the step of each
    command `c` of a callee body; whoever steps a command itself wraps it.  A base command goes
    through `stepBaseCmdStore` (presented as `.terminal`).  A call, and an extension command
    that resolves to a call from the environment it reached, go through `dispatchCall`, which
    runs the call protocol `callBody` in mode `mode` with this stepper baked at the decremented
    budget and fuel; for `CmdExt.view` the callee is instantiated at the call's type arguments, as
    in `Calls.typeInstantiatedCallee`.  An extension command that ends in a store becomes
    `.terminal` at that store. -/
def stepCmdWith {m : Type → Type} [Monad m] [InterpEffects P m] [MonadExcept StopReason m]
    [InterpMeter P m] {CmdT : Type} [CmdDefs P CmdT] [CallProtocol P CmdT Hdr m]
    (view : CmdT → CmdView P CmdT Hdr m)
    (around : CmdT → m (IConfig P CmdT) → m (IConfig P CmdT))
    (π : String → Option (Procedure P CmdT Hdr)) (mode : CallMode) (depth : Nat)
    (fuel : Nat) (env : IEnv P) (cmd : CmdT) : m (IConfig P CmdT) :=
  match view cmd with
  | .base base => do
    let store ← stepBaseCmdStore fuel env.factory env.store base
    return .terminal { env with store }
  | .call procName args md inst =>
    dispatchCall π mode fuel depth
      (fun d k _ _ e c => around c (stepCmdWith view around π mode d k e c)) env procName args md
      inst
  | .ext run => do
    match ← run fuel env with
    | .done store => return .terminal { env with store }
    | .call env' procName args md inst =>
      dispatchCall π mode fuel depth
        (fun d k _ _ e c => around c (stepCmdWith view around π mode d k e c)) env' procName args
        md inst
termination_by fuel
decreasing_by all_goals omega

abbrev stepCmd {m : Type → Type} [Monad m] [InterpEffects P m] [MonadExcept StopReason m]
    [InterpMeter P m] (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (depth : Nat)
    (fuel : Nat) (env : IEnv P) (cmd : CmdExt P) : m (IConfig P (CmdExt P)) :=
  stepCmdWith CmdExt.view (fun _ x => x) π mode depth fuel env cmd

/-- The call-aware driver: `runInterp` over `stepCmd π mode maxCallDepth`, nesting at most
    `maxCallDepth` calls. -/
@[expose] def runCallInterp {m : Type → Type} [Monad m] [InterpEffects P m]
    [MonadExcept StopReason m] [InterpMeter P m] (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (fuel : Nat) (cfg : IConfig P (CmdExt P))
    (maxCallDepth : Nat := defaultMaxCallDepth) : m (IConfig P (CmdExt P)) :=
  runInterp (stepCmd π mode maxCallDepth) fuel cfg

end Stepper

/-! ## Target-event predicates -/

variable [HasBool P] [DecidableEq P.Expr] [DecidableEq P.Ident] [InterpLang P]

/-- The halting predicate: fire on the event matching the target obligation id
    (`label` and `md`) whose recorded condition evaluates, under the bounded
    evaluator, to the literal that witnesses the obligation, up to metadata
    (`InterpLang.eqModuloMeta`): `ff` (a failing assertion) for an `.assert` or a `.check`, `tt`
    (a reached cover) for a `.cover`. -/
@[expose] def assertFailureHalt (target : AssertId P) (fuel : Nat) : IEvent P → Bool
  | .assert arg | .check arg =>
      target.label == arg.label && decide (target.md = arg.metadata) &&
      (match InterpLang.boundedEval (P := P) fuel arg.factory arg.store arg.expr with
       | some v => InterpLang.eqModuloMeta v (HasBool.ff (P := P))
       | none => false)
  | .cover arg =>
      target.label == arg.label && decide (target.md = arg.metadata) &&
      (match InterpLang.boundedEval (P := P) fuel arg.factory arg.store arg.expr with
       | some v => InterpLang.eqModuloMeta v (HasBool.tt (P := P))
       | none => false)
  | .assume _ => false

/-- Does `e` evaluate under the bounded evaluator at fuel `fuel`, with factory `factory` and
    store `store`, to the false literal, up to metadata (`InterpLang.eqModuloMeta`)? It is the
    condition check `assertFailureHalt` applies to an `.assert` event. -/
@[expose] def evalsFalse (fuel : Nat) (factory : InterpLang.RFactory P) (store : RStore P)
    (e : P.Expr) : Bool :=
  match InterpLang.boundedEval (P := P) fuel factory store e with
  | some v => InterpLang.eqModuloMeta v (HasBool.ff (P := P))
  | none => false

/-- Target-id match of an event (an `.assert`/`.check`/`.cover` with the target's label and
    metadata), with no evaluation of the condition. -/
@[expose] def targetReached (target : AssertId P) : IEvent P → Bool
  | .assert arg | .check arg | .cover arg =>
      target.label == arg.label && decide (target.md = arg.metadata)
  | .assume _ => false

/-- Target-id match of a semantic event, with no evaluation of the condition: the semantic
    counterpart of `targetReached`. -/
@[expose] def targetReachedE (target : AssertId P) : Event P → Bool
  | .assert arg | .check arg | .cover arg =>
      target.label == arg.label && decide (target.md = arg.metadata)
  | .assume _ => false

/-! ## Replay verdicts over the call-aware stepper -/

/-- Production stop hook, interrupt only: throw `.interrupted` at a failing target
    occurrence. -/
@[expose] def targetInterrupt (target : AssertId P) (fuel : Nat) : IEvent P → Option StopReason :=
  fun ev => if assertFailureHalt target fuel ev then some (.interrupted "target failure reached")
    else none

/-- Production stop hook: `targetInterrupt`, plus a throw on an `.assume` not evaluating to `tt`
    up to metadata (`InterpLang.boolLit?`). -/
@[expose] def enforceInterrupt (target : AssertId P) (fuel : Nat) :
    IEvent P → Option StopReason :=
  fun ev => match ev with
    | .assume arg =>
      match InterpLang.boundedEval (P := P) fuel arg.factory arg.store arg.expr with
      | some v =>
        match InterpLang.boolLit? v with
        | some true => none
        | some false => some (.assumptionFalseUnderReplay arg.label)
        | none => some .expressionWasNotBoolean
      | none => some .expressionDidNotEvaluate
    | .assert _ | .check _ | .cover _ =>
      if assertFailureHalt target fuel ev then some (.interrupted "target failure reached")
      else none

/-- Path-feasibility of a replay trace: every `.assume` event evaluates under the bounded
    evaluator to `tt` up to metadata (`InterpLang.boolLit?`). -/
@[expose] def PathFeasible (fuel : Nat) (evs : List (IEvent P)) : Prop :=
  ∀ arg, REvent.assume arg ∈ evs →
    (InterpLang.boundedEval (P := P) fuel arg.factory arg.store arg.expr).bind
      InterpLang.boolLit? = some true

/-- Whether the condition of an assumption holds, from its value `r` (`none` when it does not
    evaluate): `some b` when the value is the Boolean literal `b` (`InterpLang.boolLit?`), `none`
    when it is not a Boolean literal or does not evaluate. -/
@[expose] def assumeHolds? (r : Option P.Expr) : Option Bool :=
  r.bind InterpLang.boolLit?

/-- The decision procedure of `PathFeasible`: every `.assume` event of `evs` evaluates under
    the bounded evaluator at fuel `fuel` to `tt` up to metadata (`assumeHolds?`). -/
@[expose] def PathFeasibleB (fuel : Nat) (evs : List (IEvent P)) : Bool :=
  evs.all fun ev =>
    match ev with
    | .assume arg =>
      assumeHolds? (InterpLang.boundedEval (P := P) fuel arg.factory arg.store arg.expr) ==
        some true
    | .assert _ | .check _ | .cover _ => true

variable [HasOldIdent P] [HasFvar P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

/-- Strict record-only replay of `cex` through `runCallInterp π` at fuel `fuel` and call-depth
    limit `maxCallDepth`, halting on the target id. -/
@[expose] def replayWith (cex : CexA P (CmdExt P)) (target : AssertId P)
    (fuel : Nat)
    (π : String → Option (Procedure P (CmdExt P) Hdr) := fun _ => none)
    (maxCallDepth : Nat := defaultMaxCallDepth) :
    CEValidationVerdict StopReason :=
  let cfg : ReplayCfg P := { oracleConfig := .strict }
  (runReplay (runCallInterp (m := ReplayM P) π .contract fuel cex.cfg maxCallDepth) cfg
    (assertFailureHalt target fuel) cex.oracle).1

/-- Genuineness: `cex` replays, at fuel `fuel` and call-depth limit `maxCallDepth`, to the
    target failure. -/
@[expose] def genuine (π : String → Option (Procedure P (CmdExt P) Hdr)) (target : AssertId P)
    (fuel : Nat) (cex : CexA P (CmdExt P)) (maxCallDepth : Nat := defaultMaxCallDepth) : Prop :=
  replayWith cex target fuel π maxCallDepth = .genuine

/-- Genuineness with path-feasibility of the enforcing production run's trace. -/
@[expose] def genuineFeasible (π : String → Option (Procedure P (CmdExt P) Hdr))
    (target : AssertId P) (fuel : Nat) (cex : CexA P (CmdExt P))
    (maxCallDepth : Nat := defaultMaxCallDepth) : Prop :=
  genuine π target fuel cex maxCallDepth ∧
    PathFeasible fuel
      (runReplayRun (runCallInterp (m := ReplayM P) π .contract fuel cex.cfg maxCallDepth)
        { oracleConfig := .strict, interruptOn := enforceInterrupt target fuel }
        cex.oracle).2.traceRev

/-- Genuineness of the enforcing production run. -/
@[expose] def genuineEnforced (π : String → Option (Procedure P (CmdExt P) Hdr))
    (target : AssertId P) (fuel : Nat) (cex : CexA P (CmdExt P))
    (maxCallDepth : Nat := defaultMaxCallDepth) : Prop :=
  (runReplay (runCallInterp (m := ReplayM P) π .contract fuel cex.cfg maxCallDepth)
    { oracleConfig := .strict, interruptOn := enforceInterrupt target fuel }
    (assertFailureHalt target fuel) cex.oracle).1 = .genuine

end Calls

end -- public section

end Imperative
