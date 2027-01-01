/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Config
public import Strata.DL.Semantics.Monadic

/-! # The machine of the monadic semantics

A *machine* is a stack of call frames over an active configuration of either body kind. Its
step function `Machine.step` is not recursive: a call in body mode pushes a frame and runs the
callee's body as the active configuration, and a finished callee pops its frame. So one
`iter` covers nested and recursive calls. The callee of a call is the procedure of the table
instantiated at the call's type arguments (`Calls.typeInstantiatedCallee`). A call of an opaque
callee is not pushed: it runs as the callee's contract, in one command step.

The events of a command are *delivered* once all of the command's premises have been computed.
At top level (no frames) they are *committed*: appended to the trace and checked in order, a
rejected assertion ending the run with `failed` and a rejected assumption with `blocked`. Inside
a callee they are kept as pending events of the innermost frame, and delivered to its caller
when the callee returns, after the callee's preconditions and before its postconditions. So a
callee's events exist only if the callee finishes, as in `EvalCmdExtE.call_sem`.

Every nondeterministic choice reads the oracle at its site and visit number (`pick`,
`pickBranch`). A value choice uses the oracle value when it has the required type, and a typed
fallback otherwise, so the run is stuck only when no value of the required type exists. The
havoc of the output formals of a call run as its callee's contract reads one candidate value
per formal and keeps the candidates when they give a havoc and a write-back, else keeps the formals'
current values when these give one, and otherwise uses values that the runtime chooses among
those that do (`opaqueCall`), so it is stuck only when no such values exist.

Key definitions: `Frame`, `Machine`, `pick`, `pickBranch`, `commit`, `deliver`, `callEntry`,
`callExit`, `havocWith`, `opaqueStores`, `havocCandidates`, `opaqueCall`, `contractCall`,
`cmdStep`, `MConfig.step`, `MCFGConfig.step`, `MAnyConfig.step`, `bodyStart`, `Machine.step`,
`Machine.advance`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

/-- A call frame: the caller's configuration and scope, the called procedure with its
    arguments, the callee's entry store, and the callee's pending events. -/
structure Frame (P : PureExpr.{u}) (R : Runtime.{u, v} P) (Hdr : Type) [DecidableEq Hdr]
    [Inhabited Hdr] :
    Type v where
  /-- The caller's configuration, whose active command is the call. -/
  caller : MAnyConfig P R (CmdExt P)
  /-- The caller's scope. -/
  callerScope : String
  /-- The called procedure. -/
  proc : Procedure P (CmdExt P) Hdr
  /-- The call's arguments. -/
  callArgs : List (CallArg P)
  /-- The callee's entry store. A CFG callee's final store is projected through it. -/
  entry : RStore P R
  /-- The events emitted so far by the call: its preconditions, then its body's events. -/
  pending : List R.Event

/-- The machine: a stack of call frames, innermost first, the scope of the active
    configuration, and the active configuration. -/
structure Machine (P : PureExpr.{u}) (R : Runtime.{u, v} P) (Hdr : Type) [DecidableEq Hdr]
    [Inhabited Hdr] :
    Type v where
  /-- The call frames, innermost first. -/
  frames : List (Frame P R Hdr)
  /-- The procedure the active configuration belongs to. -/
  scope : String
  /-- The active configuration. -/
  cur : MAnyConfig P R (CmdExt P)

/-- The monad of the machine over the runtime `R`. -/
abbrev MachM {P : PureExpr.{u}} (R : Runtime.{u, v} P) (α : Type v) : Type v :=
  M (MState P R) PEmpty.{v + 1} R.Event α

/-- The result of one command: its final store and events, or a call to run in body mode. -/
inductive CmdStep (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v where
  | done (σ' : RStore P R) (evs : List R.Event)
  | call (n : String) (tyArgs : Option (List P.Ty)) (args : List (CallArg P)) (md : MetaData P)
      (ρ : REnv P R)

/-- The result of one configuration step: the next configuration and its events, or a call to
    run in body mode. -/
inductive CfgStep (P : PureExpr.{u}) (R : Runtime.{u, v} P) (C : Type v) : Type v where
  | next (c' : C) (evs : List R.Event)
  | call (n : String) (tyArgs : Option (List P.Ty)) (args : List (CallArg P)) (md : MetaData P)
      (ρ : REnv P R)

variable {P : PureExpr.{u}} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

/-- The state after one more visit of `site`. -/
@[expose] def MState.visit {R : Runtime.{u, v} P} (s : MState P R) (site : Site P) : MState P R :=
  { s with visits := fun t => if t = site then s.visits site + 1 else s.visits t }

section Primitives
variable (R : Runtime.{u, v} P)

/-- Continue when `b` holds, and end with `stuck` otherwise. -/
@[expose] def require (b : Bool) : MachM R PUnit := if b then pure ⟨⟩ else M.stuck

/-- A value choice at `site`: the oracle value at the site's next visit when it satisfies `ok`,
    and `fallback` otherwise; `stuck` when neither exists. The site's visit count increases. -/
@[expose] def pick (site : Site P) (ok : R.Val → Bool) (fallback : Option R.Val) :
    MachM R R.Val := do
  let st ← get
  set (st.visit site)
  let w := st.oracle.value site (st.visits site)
  if ok w then pure w else M.ofOption fallback

/-- A branch choice at `site`: the oracle branch at the site's next visit. The site's visit
    count increases. -/
@[expose] def pickBranch (site : Site P) : MachM R (ULift.{v} Bool) := do
  let st ← get
  set (st.visit site)
  pure ⟨st.oracle.branch site (st.visits site)⟩

/-- The fallback of a choice that replaces the value `prev` under the factory `f`: `prev`
    itself, when it has a type of the value it replaces. -/
@[expose] def keepFallback (f : R.Fac) (prev : R.Val) : Option R.Val :=
  if R.storedTy f prev prev then some prev else none

/-- Check one committed event by its kind: an assertion or a check-only assertion with
    `M.check`, an assumption with `M.assume`, a cover not at all. -/
@[expose] def checkEvent (chk : R.Event → Bool) (e : R.Event) : MachM R PUnit :=
  match R.kind e with
  | .assert | .check => M.check (chk e) e
  | .assume => M.assume (chk e) e
  | .cover => pure ⟨⟩

/-- Commit events at top level: each is appended to the trace, then checked. -/
@[expose] def commit (chk : R.Event → Bool) : List R.Event → MachM R PUnit
  | [] => pure ⟨⟩
  | e :: es => do
    modify fun st => { st with trace := st.trace ++ [e] }
    checkEvent R chk e
    commit chk es

/-- Deliver the events of a completed command: commit them at top level, and append them to the
    innermost frame's pending events otherwise. -/
@[expose] def deliver (chk : R.Event → Bool) (evs : List R.Event) (m : Machine P R Hdr) :
    MachM R (Machine P R Hdr) :=
  match m.frames with
  | [] => do commit R chk evs; pure m
  | fr :: rest => pure { m with frames := { fr with pending := fr.pending ++ evs } :: rest }

/-- The value of a Boolean condition, `stuck` when it has none. -/
@[expose] def evalBool (ρ : REnv P R) (e : P.Expr) : MachM R (ULift.{v} Bool) :=
  match R.eval ρ.factory ρ.store e with
  | some w => match R.asBool ρ.factory w with
    | some b => pure ⟨b⟩
    | none => M.stuck
  | none => M.stuck

/-- Evaluate expressions whose free variables are all bound (as `EvalExpressions`). -/
@[expose] def evalExprs (f : R.Fac) (σ : RStore P R) : List P.Expr → MachM R (List R.Val)
  | [] => pure []
  | e :: es => do
    require R ((HasFvars.getFvars e).all fun x => (σ x).isSome)
    let w ← M.ofOption (R.eval f σ e)
    let ws ← evalExprs f σ es
    pure (w :: ws)

/-- Read the values of store slots (as `ReadValues`). -/
@[expose] def readValues (f : R.Fac) (σ : RStore P R) : List P.Ident → MachM R (List R.Val)
  | [] => pure []
  | x :: xs => do
    let w ← M.ofOption (σ x)
    require R (R.isVal f w)
    let ws ← readValues f σ xs
    pure (w :: ws)

/-- Initialize unbound slots positionally (as `InitStates`). -/
@[expose] def initStates : RStore P R → List P.Ident → List R.Val → MachM R (RStore P R)
  | σ, [], [] => pure σ
  | σ, x :: xs, w :: ws => do
    require R (σ x).isNone
    initStates (σ.update x w) xs ws
  | _, _, _ => M.stuck

/-- Update bound slots positionally (as `UpdateStates`). -/
@[expose] def updateStates : RStore P R → List P.Ident → List R.Val → MachM R (RStore P R)
  | σ, [], [] => pure σ
  | σ, x :: xs, w :: ws => do
    require R (σ x).isSome
    updateStates (σ.update x w) xs ws
  | _, _, _ => M.stuck

/-- Every written-back value has a type of the value its target holds in `σ` (as
    `List.Rel₂ (HasVal.valueOfStoredTy f σ)`). -/
@[expose] def storedTys (f : R.Fac) (σ : RStore P R) : List P.Ident → List R.Val → Bool
  | [], [] => true
  | x :: xs, w :: ws =>
    (match σ x with | some prev => R.storedTy f prev w | none => false) && storedTys f σ xs ws
  | _, _ => false

/-- The callee's entry store of a call (as `Calls.CallEntry`). -/
@[expose] def callEntry (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) : MachM R (RStore P R) := do
  let inputVals ← evalExprs R f σ (Calls.getInputExprs args)
  let outOnlyVals ← readValues R f σ (CallArg.getOutArgs args)
  let σA ← initStates R (fun _ => none) (ProcedureHeader.inputParams (P := P) p.header) inputVals
  let σIO ← initStates R σA (Calls.outputOnlyParams (P := P) p.header) outOnlyVals
  pure (RStore.withOld (Calls.inoutParams (P := P) p.header) σIO)

/-- The caller's store after a call whose callee ends with the store `σEnd` (as
    `Calls.CallExit`). -/
@[expose] def callExit (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) (σEnd : RStore P R) : MachM R (RStore P R) := do
  require R (decide (CallArg.getLhs args).Nodup)
  let outputVals ← readValues R f σEnd (ProcedureHeader.outputParams (P := P) p.header)
  require R (storedTys R f σ (CallArg.getLhs args) outputVals)
  updateStates R σ (CallArg.getLhs args) outputVals

/-- Each clause of `checks` at `(f, σ)`, in order: a non-free clause as a check event with
    metadata `assertMd check.md`, then every clause, free ones included, as an assumption event
    with metadata `assumeMd check.md` (as `Calls.assertThenAssumeEvents`). -/
@[expose] def assertThenAssumeEventsR (f : R.Fac) (σ : RStore P R)
    (assertMd assumeMd : MetaData P → MetaData P) (checks : ListMap String (Check P)) :
    List R.Event :=
  checks.toList.flatMap fun (label, check) =>
    (if check.attr = .Default then [R.event .check label check.expr (assertMd check.md) f σ]
    else []) ++ [R.event .assume label check.expr (assumeMd check.md) f σ]

/-- The precondition events of a call with metadata `md` at the callee's entry store (as
    `Calls.preconditionEvents`): each non-free precondition as a check with its site
    metadata at the call, then every precondition as an assumption with its own metadata. -/
@[expose] def preEvents (f : R.Fac) (σAO : RStore P R) (md : MetaData P)
    (p : Procedure P (CmdExt P) Hdr) : List R.Event :=
  assertThenAssumeEventsR R f σAO (·.setCallSiteFileRange md) id p.spec.preconditions

/-- The postcondition events of a call with metadata `md` at the callee's final store (as
    `Calls.postconditionEvents`): each non-free postcondition as a check with its own
    metadata, then every postcondition as an assumption with its site metadata at the call. -/
@[expose] def postEvents (f : R.Fac) (σ : RStore P R) (md : MetaData P)
    (p : Procedure P (CmdExt P) Hdr) : List R.Event :=
  assertThenAssumeEventsR R f σ id (·.setCallSiteFileRange md) p.spec.postconditions

/-- Every clause of `checks` as an assumption event at `(f, σ)` (as `Calls.assumeEvents`). -/
@[expose] def assumeEventsR (f : R.Fac) (σ : RStore P R) (checks : ListMap String (Check P)) :
    List R.Event :=
  checks.toList.map fun (label, check) => R.event .assume label check.expr check.md f σ

/-- The `Option` form of `readValues`. -/
@[expose] def readValuesO (f : R.Fac) (σ : RStore P R) : List P.Ident → Option (List R.Val)
  | [] => some []
  | x :: xs => (σ x).bind fun w => if R.isVal f w then (readValuesO f σ xs).map (w :: ·) else none

/-- The `Option` form of `updateStates`. -/
@[expose] def updateStatesO : RStore P R → List P.Ident → List R.Val → Option (RStore P R)
  | σ, [], [] => some σ
  | σ, x :: xs, w :: ws => if (σ x).isSome then updateStatesO (σ.update x w) xs ws else none
  | _, _, _ => none

/-- The `Option` form of `callExit`. -/
@[expose] def callExitO (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) (σEnd : RStore P R) : Option (RStore P R) :=
  if decide (CallArg.getLhs args).Nodup then
    (readValuesO R f σEnd (ProcedureHeader.outputParams (P := P) p.header)).bind fun outputVals =>
      if storedTys R f σ (CallArg.getLhs args) outputVals then
        updateStatesO R σ (CallArg.getLhs args) outputVals
      else none
  else none

/-- Havoc the slots `xs` of `σ` positionally to the values `ws`, left to right: each slot must be
    bound, in the store reached so far, to a value of which the new value has a stored type (as
    `Calls.HavocVars` with these values). `none` when a slot is unbound, a value has no stored
    type of the slot's value, or the lengths differ. -/
@[expose] def havocWith (f : R.Fac) : RStore P R → List P.Ident → List R.Val → Option (RStore P R)
  | σ, [], [] => some σ
  | σ, x :: xs, w :: ws => match σ x with
    | some prev => if R.storedTy f prev w then havocWith f (σ.update x w) xs ws else none
    | none => none
  | _, _, _ => none

/-- The stores of a call run as the contract of its callee `p` from the caller's store `σ` and
    the callee's entry store `σAO`, whose output formals are havocked to `ws`: the post-havoc
    callee store (as `Calls.HavocVars`) and the caller's store after the write-back (as
    `Calls.CallExit`). -/
@[expose] def opaqueStores (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) (σAO : RStore P R) (ws : List R.Val) :
    Option (RStore P R × RStore P R) :=
  (havocWith R f σAO (ProcedureHeader.outputParams (P := P) p.header) ws).bind fun σO =>
    (callExitO R f σ p args σO).map (σO, ·)

/-- The oracle values of the havoc sites of the output formals `xs` of a call, in order, each at
    its site's next visit. Each site's visit count increases. -/
@[expose] def havocCandidates (scope : String) (call : CmdExt P) :
    List P.Ident → MachM R (List R.Val)
  | [] => pure []
  | x :: xs => do
    let w ← pick R (.havoc scope call x) (fun _ => true) none
    let ws ← havocCandidates scope call xs
    pure (w :: ws)

/-- The havoc and write-back of a call run as the contract of its callee `p` from the caller's
    store `σ` and the callee's entry store `σAO`: the output formals take the oracle values of
    their havoc sites when these give a havoc and a write-back (`opaqueStores`), else their
    values in `σAO` when these give one, and otherwise values that the runtime chooses among
    those that do; `stuck` when the runtime chooses none. Returns the post-havoc callee store and
    the caller's store after the write-back. -/
@[expose] def opaqueCall (scope : String) (call : CmdExt P) (f : R.Fac) (σ : RStore P R)
    (p : Procedure P (CmdExt P) Hdr) (args : List (CallArg P)) (σAO : RStore P R) :
    MachM R (RStore P R × RStore P R) := do
  let outs := ProcedureHeader.outputParams (P := P) p.header
  let ws ← havocCandidates R scope call outs
  match (opaqueStores R f σ p args σAO ws).or
      ((readValuesO R f σAO outs).bind (opaqueStores R f σ p args σAO)) with
  | some r => pure r
  | none => M.ofOption ((R.choose fun ws => (opaqueStores R f σ p args σAO ws).isSome).bind
      (opaqueStores R f σ p args σAO))

end Primitives

section Steps
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (scope : String)

/-- One base command (as `EvalCmdE`): its final store and its events. -/
@[expose] def baseStep (c : Cmd P) (ρ : REnv P R) : MachM R (RStore P R × List R.Event) :=
  let f := ρ.factory
  let σ := ρ.store
  let site : Site P := .stmt scope (.cmd (.cmd c))
  match c with
  | .init x ty (.det e) _ => do
    let w ← M.ofOption (R.eval f σ e)
    require R ((σ x).isNone && R.ofTy f w ty)
    pure (σ.update x w, [])
  | .init x ty .nondet _ => do
    require R (σ x).isNone
    let w ← pick R site (R.ofTy f · ty) (R.inhabitant f ty)
    pure (σ.update x w, [])
  | .set l (.det e) _ => do
    let some x := P.toIdent? l | M.stuck
    let w ← M.ofOption (R.eval f σ e)
    let prev ← M.ofOption (σ x)
    require R (R.storedTy f prev w)
    pure (σ.update x w, [])
  | .set l .nondet _ => do
    let some x := P.toIdent? l | M.stuck
    let prev ← M.ofOption (σ x)
    let w ← pick R site (R.storedTy f prev ·) (keepFallback R f prev)
    pure (σ.update x w, [])
  | .assert l e md => pure (σ, [R.event .check l e md f σ, R.event .assume l e md f σ])
  | .check l e md => pure (σ, [R.event .check l e md f σ])
  | .assume l e md => pure (σ, [R.event .assume l e md f σ])
  | .cover l e md => pure (σ, [R.event .cover l e md f σ])

/-- A call run as the contract of its callee `p`, instantiated at the call's type arguments
    (as `EvalCmdExtContractE.call_sem` and `EvalCmdExtE.call_abstract_sem`): the callee's entry
    store, the havoc of the output formals and the write-back (`opaqueCall`), with the
    precondition events at the entry store and the postconditions as assumption events at the
    post-havoc callee store. -/
@[expose] def contractCall (n : String) (tyArgs : Option (List P.Ty)) (args : List (CallArg P))
    (md : MetaData P) (ρ : REnv P R) (p : Procedure P (CmdExt P) Hdr) : MachM R (CmdStep P R) :=
  do
  let σAO ← callEntry R ρ.factory ρ.store p args
  let (σO, σ') ← opaqueCall R scope (.call n tyArgs args md) ρ.factory ρ.store p args σAO
  pure (.done σ' (preEvents R ρ.factory σAO md p ++
    assumeEventsR R ρ.factory σO (Calls.checksAtCall md p.spec.postconditions)))

/-- One command: a base command, a call run as its callee's contract (`contractCall`, in contract
    mode, or in body mode when the callee is opaque), or a call to run in body mode. The callee of
    a call is the procedure of `π` instantiated at the call's type arguments
    (`Calls.typeInstantiatedCallee`). -/
@[expose] def cmdStep (c : CmdExt P) (ρ : REnv P R) : MachM R (CmdStep P R) :=
  match c, mode with
  | .cmd c, _ => do
    let (σ', evs) ← baseStep R scope c ρ
    pure (.done σ' evs)
  | .call n tyArgs args md, .body =>
    match Calls.typeInstantiatedCallee π n tyArgs with
    | some p =>
      if p.body.isOpaque then contractCall R scope n tyArgs args md ρ p
      else pure (.call n tyArgs args md ρ)
    | none => pure (.call n tyArgs args md ρ)
  | .call n tyArgs args md, .contract =>
    match Calls.typeInstantiatedCallee π n tyArgs with
    | none => M.stuck
    | some p => contractCall R scope n tyArgs args md ρ p

/-- Map the configuration of a step result. -/
@[expose] def CfgStep.map {C D : Type v} (g : C → D) : CfgStep P R C → CfgStep P R D
  | .next c' evs => .next (g c') evs
  | .call n tyArgs args md ρ => .call n tyArgs args md ρ

/-- The result of a command step at a configuration rebuilt by `g` from the final environment. -/
@[expose] def CmdStep.toCfg {C : Type v} (ρ : REnv P R) (g : REnv P R → C) :
    CmdStep P R → CfgStep P R C
  | .done σ' evs => .next (g { ρ with store := σ' }) evs
  | .call n tyArgs args md ρ' => .call n tyArgs args md ρ'

/-- One structured-configuration step, one case per `StepStmtE` rule. -/
@[expose] def MConfig.step : MConfig P R (CmdExt P) → MachM R (CfgStep P R (MConfig P R (CmdExt P)))
  | .stmt (.cmd c) ρ => CmdStep.toCfg R ρ .terminal <$> cmdStep R π mode scope c ρ
  | .stmt (.block l ss _) ρ => pure (.next (.block (some l) ρ.store (.stmts ss ρ)) [])
  | .stmt (.ite (.det c) tss ess _) ρ => do
    let b ← evalBool R ρ c
    pure (.next (.block none ρ.store (.stmts (if b.down then tss else ess) ρ)) [])
  | .stmt s@(.ite .nondet tss ess _) ρ => do
    let b ← pickBranch R (.stmt scope s)
    pure (.next (.block none ρ.store (.stmts (if b.down then tss else ess) ρ)) [])
  | .stmt s@(.loop g _ _ body _) ρ => do
    let b ← match g with
      | .det g => evalBool R ρ g
      | .nondet => pickBranch R (.stmt scope s)
    pure (.next (if b.down then .seq (.block none ρ.store (.stmts body ρ)) [s] else .terminal ρ) [])
  | .stmt (.exit l _) ρ => pure (.next (.exiting l ρ) [])
  | .stmts [] ρ => pure (.next (.terminal ρ) [])
  | .stmts (s :: ss) ρ => pure (.next (.seq (.stmt s ρ) ss) [])
  | .seq (.terminal ρ') ss => pure (.next (.stmts ss ρ') [])
  | .seq (.exiting l ρ') _ => pure (.next (.exiting l ρ') [])
  | .seq inner ss => CfgStep.map R (.seq · ss) <$> MConfig.step inner
  | .block _ σp (.terminal ρ') =>
    pure (.next (.terminal { ρ' with store := σp.project ρ'.store }) [])
  | .block lbl σp (.exiting l ρ') =>
    pure (.next (if lbl = some l then .terminal { ρ' with store := σp.project ρ'.store }
      else .exiting l { ρ' with store := σp.project ρ'.store }) [])
  | .block lbl σp inner => CfgStep.map R (.block lbl σp ·) <$> MConfig.step inner
  | .terminal _ | .exiting _ _ => M.stuck

/-- One CFG-configuration step, one case per `StepCFGE` rule. -/
@[expose] def MCFGConfig.step :
    MCFGConfig P R (CmdExt P) → MachM R (CfgStep P R (MCFGConfig P R (CmdExt P)))
  | .atBlock g t ρ =>
    match g.blocks.lookup t with
    | some b => pure (.next (.inBlock g t b.cmds b.transfer ρ) [])
    | none => M.stuck
  | .inBlock g t (c :: cs) tr ρ =>
    CmdStep.toCfg R ρ (.inBlock g t cs tr) <$> cmdStep R π mode scope c ρ
  | .inBlock g _ [] (.condGoto e lt lf _) ρ => do
    let b ← evalBool R ρ e
    pure (.next (.atBlock g (if b.down then lt else lf) ρ) [])
  | .inBlock g t [] (.nondetGoto lt lf _) ρ => do
    let b ← pickBranch R (.jump scope t)
    pure (.next (.atBlock g (if b.down then lt else lf) ρ) [])
  | .inBlock _ _ [] (.finish _) ρ => pure (.next (.terminal ρ) [])
  | .terminal _ => M.stuck

/-- One step of a configuration of either kind. -/
@[expose] def MAnyConfig.step :
    MAnyConfig P R (CmdExt P) → MachM R (CfgStep P R (MAnyConfig P R (CmdExt P)))
  | .stmt c => CfgStep.map R .stmt <$> MConfig.step R π mode scope c
  | .cfg c => CfgStep.map R .cfg <$> MCFGConfig.step R π mode scope c

end Steps

/-- The configuration a procedure body starts in from the entry environment `ρ`. An abstract body
    starts as an empty structured body. -/
@[expose] def bodyStart (R : Runtime.{u, v} P) : Body P (CmdExt P) → REnv P R →
    MAnyConfig P R (CmdExt P)
  | .structured ss _, ρ => .stmt (.stmt (Stmt.block "" ss #[]) ρ)
  | .cfg g _, ρ => .cfg (.atBlock g g.entry ρ)
  | .abstract, ρ => .stmt (.stmt (Stmt.block "" [] #[]) ρ)

/-- The metadata of a call command, the call site of its pre- and postcondition events; empty
    metadata for a base command. -/
@[expose] def callMd : CmdExt P → MetaData P
  | .call _ _ _ md => md
  | .cmd _ => .empty

/-- Return from the innermost call: write the callee's outputs back with `callExit`, complete
    the caller's call command, and deliver the call's events to the caller, the postcondition
    events at the call site of the caller's active command. -/
@[expose] def Machine.pop (R : Runtime.{u, v} P) (chk : R.Event → Bool) (fr : Frame P R Hdr)
    (rest : List (Frame P R Hdr)) (σEnd : RStore P R) :
    M (MState P R) PEmpty.{v + 1} R.Event (Machine P R Hdr ⊕ Outcome P R) := do
  let (c, ρc) ← M.ofOption fr.caller.active
  let σ' ← callExit R ρc.factory ρc.store fr.proc fr.callArgs σEnd
  let m' : Machine P R Hdr := ⟨rest, fr.callerScope, fr.caller.plug { ρc with store := σ' }⟩
  .inl <$> deliver R chk (fr.pending ++ postEvents R ρc.factory σEnd (callMd c) fr.proc) m'

section Advance
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))

/-- Push a frame for a call in body mode from the machine `m`, whose active command is the call:
    compute the entry store of the callee instantiated at the call's type arguments, start the
    callee's body there, and keep the precondition events pending in the new frame. -/
@[expose] def Machine.push (m : Machine P R Hdr) (n : String) (tyArgs : Option (List P.Ty))
    (args : List (CallArg P)) (md : MetaData P) (ρ : REnv P R) :
    MachM R (Machine P R Hdr ⊕ Outcome P R) :=
  match Calls.typeInstantiatedCallee π n tyArgs with
  | none => M.stuck
  | some p => do
    let σAO ← callEntry R ρ.factory ρ.store p args
    let fr : Frame P R Hdr := ⟨m.cur, m.scope, p, args, σAO, preEvents R ρ.factory σAO md p⟩
    pure (.inl ⟨fr :: m.frames, n, bodyStart R p.body ⟨σAO, ρ.factory⟩⟩)

/-- Continue the machine `m` after one step of its active configuration: deliver the step's
    events at the next configuration, or push a frame for a call. -/
@[expose] def Machine.afterStep (chk : R.Event → Bool) (m : Machine P R Hdr) :
    CfgStep P R (MAnyConfig P R (CmdExt P)) → MachM R (Machine P R Hdr ⊕ Outcome P R)
  | .next c' evs => .inl <$> deliver R chk evs { m with cur := c' }
  | .call n tyArgs args md ρ => Machine.push R π m n tyArgs args md ρ

/-- The machine step at an active configuration that has not finished: step the configuration,
    then continue with `Machine.afterStep`. -/
@[expose] def Machine.advance (mode : CallMode) (chk : R.Event → Bool) (m : Machine P R Hdr) :
    MachM R (Machine P R Hdr ⊕ Outcome P R) :=
  MAnyConfig.step R π mode m.scope m.cur >>= Machine.afterStep R π chk m

end Advance

/-- One machine step: finish at top level, return from a call, or advance the active
    configuration (`Machine.advance`). -/
@[expose] def Machine.step (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (chk : R.Event → Bool) (m : Machine P R Hdr) :
    M (MState P R) PEmpty.{v + 1} R.Event (Machine P R Hdr ⊕ Outcome P R) :=
  match m.frames, m.cur with
  | [], .stmt (.terminal ρ') => pure (.inr (.normal ρ'))
  | [], .cfg (.terminal ρ') => pure (.inr (.normal ρ'))
  | [], .stmt (.exiting l ρ') => pure (.inr (.exiting l ρ'))
  | _ :: _, .stmt (.exiting _ _) => M.stuck
  | fr :: rest, .stmt (.terminal ρ') => Machine.pop R chk fr rest ρ'.store
  | fr :: rest, .cfg (.terminal ρ') => Machine.pop R chk fr rest (fr.entry.project ρ'.store)
  | _, _ => Machine.advance R π mode chk m

end -- public section

end Imperative.Monadic
