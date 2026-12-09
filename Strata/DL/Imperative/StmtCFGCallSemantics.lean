/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFGSemantics
public import Strata.DL.Imperative.CmdCallFormals
public import Strata.DL.Imperative.StmtSemantics

/-! # Reference semantics of procedure calls, over any `PureExpr`

This file gives the event-producing meaning of procedure calls for any expression language
`P` and any command type `CmdT`. A command semantics `Calls.CmdSem` tells, per command, whether
it is a base command, a call, or an extension command, which `Calls.CmdSem.ExtE` relates to the
store it ends in or to a call it resolves to. `EvalCmdViewE` (one command) and `BigStepViewE`
(one procedure body) are the call-aware semantics over a command semantics. The semantics of
`CmdExt P`, a base command or a procedure call, is the one at `Calls.CmdExt.sem`:
`EvalCmdExtE` and `BigStepE`, with the rules `EvalCmdExtE.cmd_sem`, `EvalCmdExtE.call_sem`,
`EvalCmdExtE.call_abstract_sem`, `BigStepE.structured` and `BigStepE.cfg`, and the case analyses
`EvalCmdExtE.casesOn'` and `BigStepE.casesOn'`.

A call `call n<tyArgs> args` runs the procedure `π n` instantiated at the call's type
arguments (`Calls.typeInstantiatedCallee`, through the dialect's `ProcedureTypeInstantiation`),
written `p` below, to completion in one command step:
- *Entry* (`Calls.CallEntry`): evaluate the input and inout arguments in the
  caller's store, read the caller's `out` variables, and build a fresh callee
  frame binding the input formals and the output-only formals.  Every inout
  formal `g` is also bound under `HasOldIdent.mkOld g` to its entry value (its
  *old snapshot*), so that postconditions can refer to it.
- *Precondition events* (`Calls.preconditionEvents`), evaluated in the entry frame, clause
  by clause: a non-free precondition is emitted as an assertion event with its *site
  metadata*: the clause's metadata with the call statement's provenance as primary provenance
  (`Calls.checksAtCall`), so that the checks of two calls at different source positions are
  different assertions; then every precondition, free ones included, is emitted as an
  assumption event with the clause's own metadata, so that the body's assertions, and the
  later preconditions, hold under it.
- *Body*: the body runs from the entry frame until it terminates, emitting its own
  events.  An opaque callee (`Body.isOpaque`: an abstract body, or a body marked opaque) is
  not run: after the precondition events, its call havocs the output formals and emits every
  postcondition as an assumption event with its site metadata, as `EvalCmdExtContractE` does
  (`EvalCmdExtE.call_abstract_sem`).
- *Postcondition events* (`Calls.postconditionEvents`), evaluated in the callee's final
  frame, clause by clause: a non-free postcondition is emitted as an assertion event with its
  own metadata, then every postcondition, free ones included, as an assumption event with its
  site metadata, so that the caller's later assertions hold under it.
- *Exit* (`Calls.CallExit`): read the output formals in the final frame and write
  them back to the caller's `out`/`inout` variables.
The call's trace is the precondition events, then the body events, then the
postcondition events; for an opaque callee it is the precondition events, then the
postcondition assumption events.  A requires clause thus acts at every call as an assertion
followed by an assumption, and an ensures clause of a callee whose body runs does too, as call
elimination and the procedure's own verification together check and use them; call elimination
also assumes a free requires at the call, with no assertion.

`EvalCmdViewE` (one command) and `BigStepViewE` (one procedure body) are mutually
inductive: a call's derivation contains a `BigStepViewE` derivation of the callee body. A
structured body is a multi-step run of `StepStmtE`; a CFG body is a multi-step run of
`StepCFGE`. Both relations thread a global value of the command semantics' type `G` (a heap,
say) that blocks and calls do not frame: a structured run records each command step with the
global values around it (`EvalCmdStepE`, `Calls.GChain`; `GChain.nil`, `GChain.single`,
`GChain.append`, `GChain.unique` and `GChain.unit_flat` are its laws, and `Calls.GStepRel` the
command relation that records the steps), and a CFG run steps over the state `Env P × G`
(`StepCFGGE`). Core's command semantics has no global state (`G := Unit`); `stepStmtE_sim`,
`reflTransTrace_sim` and `reflTransTrace_map` carry a run from one command relation to another.
Both relations obtain
their execution environment from their configurations, and both evaluate commands
with `EvalCmdViewE` itself. Nested calls therefore nest derivations.

`EvalCmdExtContractE` is the modular alternative for a call: it uses the same
entry and exit, but replaces the body by havocking the output formals
(`Calls.HavocVars`) and emitting every postcondition as an assumption event with its
site metadata (`Calls.assumeEvents` of `Calls.checksAtCall`).

The CFG and Kleene event relations (`StepCFGE`, `StepKleeneE`) are parameterized
by a command relation.  `CallAwareSemantics.lean` instantiates them with
`EvalCmdExtE`, so a call in a CFG block or a Kleene command runs its callee body,
structured or CFG, through `BigStepE`, with no CFG- or Kleene-specific call rule. -/

namespace Imperative

public section

namespace Calls

variable {P : PureExpr}

/-- Nondeterministically update the existing slots `xs`, each to a value of its
    stored runtime type. -/
inductive HavocVars [HasVal P] :
    P.Factory → SemanticStore P → List P.Ident → SemanticStore P → Prop where
  | update_none :
    HavocVars f σ [] σ
  | update_some :
    UpdateState P σ x v σ' →
    HasVal.valueOfStoredTy (P := P) f σ x v →
    HavocVars f σ' xs σ'' →
    HavocVars f σ (x :: xs) σ''

/-- Extend a store with `old` snapshots: every `g ∈ snapshot` gains a binding of
    `HasOldIdent.mkOld g` to `g`'s current value.  All other lookups, `g` itself
    included, are unchanged. -/
@[expose] def withOldSnapshots [DecidableEq P.Ident] [HasOldIdent P]
    (snapshot : List P.Ident) (σ : SemanticStore P) : SemanticStore P :=
  fun id =>
    match snapshot.find? (fun g => HasOldIdent.mkOld g == id) with
    | some g => σ g
    | none   => σ id

variable [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]

/-- The procedure a call to `n` with type arguments `tyArgs` runs: `π`'s procedure `n`,
    instantiated at `tyArgs`.  A call without type arguments (`none`) instantiates at `[]`,
    so it runs a monomorphic callee as it is and has no callee if `n` is polymorphic.  The type
    checker records type arguments on every call to a polymorphic procedure, so such a call
    arises only in a program that was not type-checked; there it has no step, and a theorem
    about the program says nothing about what follows the call. -/
@[expose] def typeInstantiatedCallee [ProcedureTypeInstantiation P Hdr]
    (π : String → Option (Procedure P (CmdExt P) Hdr)) (n : String)
    (tyArgs : Option (List P.Ty)) : Option (Procedure P (CmdExt P) Hdr) :=
  (π n).bind (ProcedureTypeInstantiation.instantiate · (tyArgs.getD []))

/-- Initialize a callee-local frame without colliding with caller names: starting
    from the empty store, the input formals are bound to `inputVals`, the
    output-only formals to `outOnlyVals`, and every inout formal is snapshotted
    under its `old` name. -/
@[expose] def InitCallFrame
    {C : Type} (p : Procedure P C Hdr) (inputVals : List P.Val) (outOnlyVals : List P.Val)
    (σAO : SemanticStore P) : Prop :=
  ∃ σA σIO,
    InitStates emptyStore (ProcedureHeader.inputParams (P := P) p.header) inputVals σA ∧
    InitStates σA (outputOnlyParams (P := P) p.header) outOnlyVals σIO ∧
    σAO = withOldSnapshots (inoutParams (P := P) p.header) σIO

/-- Capture the non-free specification clauses `checks` as assertion events at the
    semantic snapshot `(fac, σ)`.  Free clauses are not call-site obligations. -/
@[expose] def defaultAssertEvents
    (fac : P.Factory) (σ : SemanticStore P) (checks : ListMap String (Check P)) : Trace P :=
  checks.toList.filterMap fun (label, check) =>
    if check.attr = .Default then
      some (.assert { factory := fac, store := σ, label := label, expr := check.expr,
                      metadata := check.md })
    else
      none

/-- The specification clauses `checks` as checked at a call whose statement has metadata
    `callMd`: each clause's metadata takes the call site as its primary provenance
    (`MetaData.setCallSiteFileRange`), the metadata call elimination gives the assertion it
    generates for the clause, so that the checks of two calls at different source positions
    are different assertions. -/
@[expose] def checksAtCall (callMd : MetaData P)
    (checks : ListMap String (Check P)) : ListMap String (Check P) :=
  checks.toList.map fun (label, check) =>
    (label, { check with md := check.md.setCallSiteFileRange callMd })

/-- Capture every specification clause in `checks` as an assumption event at the
    semantic snapshot `(fac, σ)`, free clauses included: a caller relying on a
    contract assumes all of the callee's postconditions. -/
@[expose] def assumeEvents
    (fac : P.Factory) (σ : SemanticStore P) (checks : ListMap String (Check P)) : Trace P :=
  checks.toList.map fun (label, check) =>
    .assume { factory := fac, store := σ, label := label, expr := check.expr,
              metadata := check.md }

/-- Each clause of `checks` at the semantic snapshot `(fac, σ)`, in order: a non-free clause as an
    assertion with metadata `assertMd check.md`, then every clause, free ones included, as an
    assumption with metadata `assumeMd check.md`.  A clause that is checked is thus relied on
    by the events after it, as by the clauses after it. -/
@[expose] def assertThenAssumeEvents (fac : P.Factory) (σ : SemanticStore P)
    (assertMd assumeMd : MetaData P → MetaData P) (checks : ListMap String (Check P)) :
    Trace P :=
  checks.toList.flatMap fun (label, check) =>
    (if check.attr = .Default then
      [.assert { factory := fac, store := σ, label := label, expr := check.expr,
                 metadata := assertMd check.md }]
    else []) ++
    [.assume { factory := fac, store := σ, label := label, expr := check.expr,
               metadata := assumeMd check.md }]

/-- The events of the preconditions `pre` of a call whose statement has metadata `callMd`, at
    the callee's entry snapshot `(fac, σ)`
    (`assertThenAssumeEvents`): each non-free precondition as an assertion with its site
    metadata at the call (the call site as primary provenance, the clause as secondary, as
    `checksAtCall callMd` gives it), the caller's obligation, then as an assumption with the
    clause's own metadata, which the callee's body, or the contract of an opaque callee, relies
    on.  A free precondition is only
    assumed: it is trusted at every call, never checked. -/
@[expose] def preconditionEvents (fac : P.Factory) (σ : SemanticStore P) (callMd : MetaData P)
    (pre : ListMap String (Check P)) : Trace P :=
  assertThenAssumeEvents fac σ (·.setCallSiteFileRange callMd) id pre

/-- The events of the postconditions `post` of a call whose statement has metadata `callMd` and
    whose callee's body runs, at the callee's final snapshot `(fac, σ)`
    (`assertThenAssumeEvents`): each non-free postcondition as an assertion with the clause's own
    metadata, the callee's obligation, then as an assumption with its site metadata at the call,
    which the code after the call relies on.  A free postcondition is only assumed. -/
@[expose] def postconditionEvents (fac : P.Factory) (σ : SemanticStore P) (callMd : MetaData P)
    (post : ListMap String (Check P)) : Trace P :=
  assertThenAssumeEvents fac σ id (·.setCallSiteFileRange callMd) post

section Entry

variable [HasFvar P] [HasFvars P] [HasVal P]

/-- Shared prologue of the call rule: evaluate the input and inout arguments, read
    the caller's `out` variables, and build the collision-free callee frame. -/
@[expose] def CallEntry (fac : P.Factory) (σ : SemanticStore P)
    {C : Type} (p : Procedure P C Hdr) (callArgs : List (CallArg P)) (σAO : SemanticStore P) :
    Prop :=
  ∃ inputVals outOnlyVals,
    EvalExpressions fac σ (getInputExprs callArgs) inputVals ∧
    ReadValues fac σ (CallArg.getOutArgs callArgs) outOnlyVals ∧
    InitCallFrame p inputVals outOnlyVals σAO

/-- Shared epilogue of the call rule: read the callee's output formals in its final
    store and write them back positionally to the caller's `out`/`inout` variables,
    which must be distinct.  Each value written back must have the type of the value the
    caller variable held (`HasVal.valueOfStoredTy`), as for `set`.  This restricts the
    semantics: a call whose output value has another type than the caller variable has no
    exit, so its runs stop at the call.  It keeps the caller's variables at their types
    across the call. -/
@[expose] def CallExit (fac : P.Factory) (σ : SemanticStore P)
    {C : Type} (p : Procedure P C Hdr) (callArgs : List (CallArg P))
    (σEnd σ' : SemanticStore P) : Prop :=
  (CallArg.getLhs callArgs).Nodup ∧
  ∃ outputVals,
    ReadValues fac σEnd (ProcedureHeader.outputParams (P := P) p.header) outputVals ∧
    UpdateStates σ (CallArg.getLhs callArgs) outputVals σ' ∧
    List.Rel₂ (HasVal.valueOfStoredTy (P := P) fac σ) (CallArg.getLhs callArgs) outputVals

end Entry

end Calls

/-! ## Call-aware command semantics -/

namespace Calls

/-- What a command is, to the call-aware semantics: a base command, a call of
    `procName` with its arguments, its metadata and the instantiation `inst` of the callee it
    runs (at the call's type arguments), or an extension command, related by `CmdSem.ExtE`. -/
inductive CmdKind (P : PureExpr) (CmdT : Type) (Hdr : Type) [DecidableEq Hdr] [Inhabited Hdr]
    where
  /-- A base command, evaluated by `EvalCmdE`. -/
  | base (c : Cmd P)
  /-- A call of `procName` with its arguments and metadata, whose callee is instantiated by
      `inst`. -/
  | call (procName : String) (args : List (CallArg P)) (md : MetaData P)
      (inst : Procedure P CmdT Hdr → Option (Procedure P CmdT Hdr))
  /-- An extension command, related to its outcome by `CmdSem.ExtE`. -/
  | ext

/-- What an extension command ends in: a store and a global value, or a call of `procName` that
    it resolves to from the store `σ'` and the global value `γ'` it reached, with the call's
    arguments, metadata and callee instantiation. The global value has the type `G` of the command
    semantics (`CmdSem`). -/
inductive ExtOutcome (P : PureExpr) (CmdT : Type) (Hdr : Type) [DecidableEq Hdr] [Inhabited Hdr]
    (G : Type) where
  /-- The extension command ends in the store `σ'` and the global value `γ'`. -/
  | done (σ' : SemanticStore P) (γ' : G)
  /-- The extension command resolves to a call of `procName`, run from the store `σ'` and the
      global value `γ'` it reached; the call's outputs are written back into `σ'`. -/
  | call (σ' : SemanticStore P) (γ' : G) (procName : String) (args : List (CallArg P))
      (md : MetaData P) (inst : Procedure P CmdT Hdr → Option (Procedure P CmdT Hdr))

/-- A command semantics for the command type `CmdT` with the global component `G`: what each
    command is (`kind`), and the relation `ExtE fac σ γ c o evs` of an extension command `c`, run
    at the factory `fac` from the store `σ` and the global value `γ`, to its outcome `o` with the
    events `evs`.

    The global component is the part of the state that the whole run shares and that blocks and
    calls do not frame: a callee reads and writes the caller's global value, and leaving a block
    keeps it. A heap is one. Base commands and calls keep the global value; only extension
    commands change it. A language with no global state takes `G := Unit`. -/
structure CmdSem (P : PureExpr) (CmdT : Type) (Hdr : Type) [DecidableEq Hdr] [Inhabited Hdr]
    (G : Type) where
  kind : CmdT → CmdKind P CmdT Hdr
  ExtE : P.Factory → SemanticStore P → G → CmdT → ExtOutcome P CmdT Hdr G → Trace P → Prop

section CmdExtSem

variable {P : PureExpr} {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr]
  [ProcedureTypeInstantiation P Hdr]

/-- The command semantics of `CmdExt P`: a `.cmd` is a base command, a `.call` is a call whose
    callee is instantiated at its type arguments (`ProcedureTypeInstantiation.instantiate`), and
    there is no extension command. It has no global state (`G := Unit`). -/
@[expose] def CmdExt.sem : CmdSem P (CmdExt P) Hdr Unit where
  kind
    | .cmd c => .base c
    | .call procName tyArgs args md =>
      .call procName args md fun p => ProcedureTypeInstantiation.instantiate p (tyArgs.getD [])
  ExtE _ _ _ _ _ _ := False


/-- A `CmdExt` command that `CmdExt.sem` takes for the base command `b` is `.cmd b`. -/
theorem CmdExt.sem_kind_base {c : CmdExt P} {b : Cmd P}
    (h : (CmdExt.sem (Hdr := Hdr)).kind c = .base b) : c = .cmd b := by
  cases c <;> simp_all [CmdExt.sem]

/-- A `CmdExt` command that `CmdExt.sem` takes for a call is that call, with the instantiation
    at its type arguments. -/
theorem CmdExt.sem_kind_call {c : CmdExt P} {n : String} {args : List (CallArg P)}
    {md : MetaData P} {inst : Procedure P (CmdExt P) Hdr → Option (Procedure P (CmdExt P) Hdr)}
    (h : (CmdExt.sem (Hdr := Hdr)).kind c = .call n args md inst) :
    ∃ tyArgs, c = .call n tyArgs args md ∧
      inst = fun p => ProcedureTypeInstantiation.instantiate p (tyArgs.getD []) := by
  cases c with
  | cmd => simp [CmdExt.sem] at h
  | call n' tyArgs args' md' =>
    simp only [CmdExt.sem, CmdKind.call.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨tyArgs, rfl, rfl⟩

/-- A command that `CmdExt.sem` takes for a call of `n` whose callee `π n` instantiates to `p` is
    a call of `n` at type arguments for which `p` is the instantiated callee. -/
theorem CmdExt.sem_kind_call_callee {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {c : CmdExt P} {n : String} {args : List (CallArg P)} {md : MetaData P}
    {inst : Procedure P (CmdExt P) Hdr → Option (Procedure P (CmdExt P) Hdr)}
    {p₀ p : Procedure P (CmdExt P) Hdr}
    (hk : (CmdExt.sem (Hdr := Hdr)).kind c = .call n args md inst)
    (h₀ : π n = some p₀) (h : inst p₀ = some p) :
    ∃ tyArgs, c = .call n tyArgs args md ∧ typeInstantiatedCallee π n tyArgs = some p := by
  obtain ⟨tyArgs, rfl, rfl⟩ := CmdExt.sem_kind_call hk
  exact ⟨tyArgs, rfl, by simp [typeInstantiatedCallee, h₀, h]⟩

/-- No `CmdExt` command is an extension command under `CmdExt.sem`. -/
theorem CmdExt.sem_kind_ne_ext (c : CmdExt P) : (CmdExt.sem (Hdr := Hdr)).kind c ≠ .ext := by
  cases c <;> simp [CmdExt.sem]

end CmdExtSem

end Calls

namespace Calls

/-- `GChain γ steps γ' evs`: the command steps `steps` of a structured run, each recorded as the
    global value it starts from, its events and the global value it ends in, thread the global
    value from `γ` to `γ'`, each step starting from the value the previous one ended in, and their
    events, in order, are `evs`. -/
@[expose] def GChain {P : PureExpr} {G : Type} : G → List (G × Trace P × G) → G → Trace P → Prop
  | γ, [], γ', evs => γ' = γ ∧ evs = []
  | γ, (γ₁, e, γ₂) :: rest, γ', evs => γ₁ = γ ∧ ∃ evs', evs = e ++ evs' ∧ GChain γ₂ rest γ' evs'

/-- The command relation over recorded steps that a command relation `E` over the global value
    gives: a command step from `σ` to `σ'` records the one step `(γ, evs, γ')` with
    `E fac σ γ c σ' γ' evs`. A structured run over it, with `GChain`, threads the global value
    through `E`. -/
@[expose] def GStepRel {P : PureExpr} {CmdT : Type} {G : Type}
    (E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop) :
    EvalCmdParamE P CmdT (G × Trace P × G) :=
  fun fac σ c σ' steps => ∃ γ evs γ', steps = [(γ, evs, γ')] ∧ E fac σ γ c σ' γ' evs

end Calls

/-- One CFG step over the state `Env P × G`, an environment and a global value, for a command
    relation `EvalCmd` that relates the global value before and after a command: `StepCFGStateE`
    with the CFG as the frame. A command updates the store and the global value; fetching a block,
    a jump and `finish` keep both. At `G := Unit` it is `StepCFGE` up to the pairing. -/
abbrev StepCFGGE {l CmdT : Type} {G : Type} {EventT : Type _} [BEq l] (P : PureExpr) [HasBool P]
    (EvalCmd : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → List EventT → Prop) :
    CFGConfig l CmdT P × G → List EventT → CFGConfig l CmdT P × G → Prop :=
  StepCFGStateE P (fun g => g) (fun _ b => b.cmds) (fun s : Env P × G => s.1.factory)
    (fun s c => P.eval s.1.factory s.1.store c)
    (fun s c (r : SemanticStore P × G) evs => EvalCmd s.1.factory s.1.store s.2 c r.1 r.2 evs)
    (fun s (r : SemanticStore P × G) => ({ s.1 with store := r.1 }, r.2))
    (fun g t s => (CFGConfig.atBlock g t s.1, s.2))
    (fun g t cs tr s => (CFGConfig.inBlock g t cs tr s.1, s.2))
    (fun _ _ => []) (fun _ s => (CFGConfig.terminal s.1, s.2))

section ViewSemantics

variable {P : PureExpr}
  [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [HasBool P]

mutual

/-- Event-producing execution of a procedure body, structured or CFG, over `EvalCmdViewE S π`,
    as `BigStepE` is over `EvalCmdExtE π`, from the environment `ρ` and the global value `γ` to the
    final store and global value. A structured body runs as `.block "" ss` to a terminal
    configuration over `EvalCmdStepE S π`, which records each command step with the global values
    around it, and `Calls.GChain` threads the global value through those steps. A CFG body runs
    from its entry block to `finish` over the state `Env P × G` (`StepCFGGE`). The final store is
    projected through the entry store; the global value is not. -/
inductive BigStepViewE [HasBoolOps P] [HasFvar P] [HasFvars P] {CmdT : Type} {G : Type}
    (S : Calls.CmdSem P CmdT Hdr G)
    (π : String → Option (Procedure P CmdT Hdr)) :
    Body P CmdT → Env P → G → SemanticStore P → G → Trace P → Prop where
  | structured :
      ReflTransTrace (StepStmtE P (EvalCmdStepE S π))
        (.stmt (Stmt.block "" ss #[]) ρ)
        steps
        (.terminal ρ') →
      Calls.GChain γ steps γ' emitted →
      ----
      BigStepViewE S π (.structured ss opq) ρ γ ρ'.store γ' emitted
  | cfg :
      ReflTransTrace (StepCFGStateE P (fun g => g) (fun _ b => b.cmds)
          (fun s : Env P × G => s.1.factory)
          (fun s c => P.eval s.1.factory s.1.store c)
          (fun s c (r : SemanticStore P × G) evs =>
            EvalCmdViewE S π s.1.factory s.1.store s.2 c r.1 r.2 evs)
          (fun s (r : SemanticStore P × G) => ({ s.1 with store := r.1 }, r.2))
          (fun g t s => (CFGConfig.atBlock g t s.1, s.2))
          (fun g t cs tr s => (CFGConfig.inBlock g t cs tr s.1, s.2))
          (fun _ _ => []) (fun _ s => (CFGConfig.terminal s.1, s.2)))
        (.atBlock g g.entry ρ, γ)
        emitted
        (.terminal ρ', γ') →
      ----
      BigStepViewE S π (.cfg g opq) ρ γ (projectStore ρ.store ρ'.store) γ' emitted

/-- Event-producing semantics of the commands of `CmdT` under the command semantics `S` and the
    callee table `π`, as `EvalCmdExtE` is for `CmdExt P`, from the store `σ` and the global value
    `γ` to the store `σ'` and the global value `γ'`. A base command delegates to `EvalCmdE` and
    keeps the global value, a call runs as in `EvalCmdExtE.call_sem` and its callee body reads and
    writes the caller's global value, or runs as its contract when its callee is opaque
    (`EvalCmdExtE.call_abstract_sem`), keeping the global value, and an extension command follows
    `S.ExtE`. -/
inductive EvalCmdViewE [HasBoolOps P] [HasFvar P] [HasFvars P] {CmdT : Type} {G : Type}
    (S : Calls.CmdSem P CmdT Hdr G)
    (π : String → Option (Procedure P CmdT Hdr)) :
    P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop where
  /-- A base command `b` evaluates as `EvalCmdE` evaluates `b`, and keeps the global value. -/
  | base_sem {fac σ γ c b σ' emitted} :
      S.kind c = .base b →
      EvalCmdE (P := P) fac σ b σ' emitted →
      ----
      EvalCmdViewE S π fac σ γ c σ' γ emitted
  /-- A call of `n` runs the callee `p₀` of `π`, instantiated by `inst` to a `p` that is not
      opaque: entry frame, precondition events (`Calls.preconditionEvents`), body from the
      caller's global value, postcondition events (`Calls.postconditionEvents`), write-back. -/
  | call_sem {σ γ c n inst p₀ p callArgs σ' σ_final γ' bodyEvents md fac σAO} :
      S.kind c = .call n callArgs md inst →
      π n = .some p₀ →
      inst p₀ = .some p →
      p.body.isOpaque = false →
      Calls.CallEntry fac σ p callArgs σAO →
      BigStepViewE S π p.body ⟨σAO, fac⟩ γ σ_final γ' bodyEvents →
      Calls.CallExit fac σ p callArgs σ_final σ' →
      ----
      EvalCmdViewE S π fac σ γ c σ' γ'
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          bodyEvents ++
          Calls.postconditionEvents fac σ_final md p.spec.postconditions)
  /-- A call of `n` whose callee `p₀` of `π`, instantiated by `inst` to `p`, is opaque runs as its
      contract: entry frame, precondition events (`Calls.preconditionEvents`), havoc of the
      output formals, every postcondition as an assumption with its site metadata at the
      post-havoc frame, write-back. It keeps the global value: a callee run as its contract is
      taken not to change the global state. The contract does not state this frame assumption.
      It holds trivially at `G := Unit` (Core), and Cortex does not use this rule, as it runs
      every callee body (`Cortex.Interp.modeOk_of`). A language whose global state is a heap and
      whose opaque callees may write it must not rely on this rule; it needs a rule that havocs
      the part of the global value the callee may write. -/
  | call_contract_sem {σ γ σO c n inst p₀ p callArgs σ' md fac σAO} :
      S.kind c = .call n callArgs md inst →
      π n = .some p₀ →
      inst p₀ = .some p →
      p.body.isOpaque = true →
      Calls.CallEntry fac σ p callArgs σAO →
      Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO →
      Calls.CallExit fac σ p callArgs σO σ' →
      ----
      EvalCmdViewE S π fac σ γ c σ' γ
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions))
  /-- An extension command that ends in the store `σ'` and the global value `γ'` steps to them
      with its own events. -/
  | ext_sem {fac σ γ c σ' γ' emitted} :
      S.kind c = .ext →
      S.ExtE fac σ γ c (.done σ' γ') emitted →
      ----
      EvalCmdViewE S π fac σ γ c σ' γ' emitted
  /-- An extension command that resolves to a call of `n` from the store `σ₁` and the global value
      `γ₁` it reached runs that call as `call_sem` does, from `σ₁` and `γ₁` and at the same
      factory: the callee frame is built from `σ₁`, the body runs from `γ₁`, and the outputs are
      written back into `σ₁`. Its events are its own, then the call's. -/
  | ext_call_sem {σ γ σ₁ γ₁ c n inst p₀ p callArgs σ' σ_final γ' extEvents bodyEvents md fac
      σAO} :
      S.kind c = .ext →
      S.ExtE fac σ γ c (.call σ₁ γ₁ n callArgs md inst) extEvents →
      π n = .some p₀ →
      inst p₀ = .some p →
      p.body.isOpaque = false →
      Calls.CallEntry fac σ₁ p callArgs σAO →
      BigStepViewE S π p.body ⟨σAO, fac⟩ γ₁ σ_final γ' bodyEvents →
      Calls.CallExit fac σ₁ p callArgs σ_final σ' →
      ----
      EvalCmdViewE S π fac σ γ c σ' γ'
        (extEvents ++
          Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          bodyEvents ++
          Calls.postconditionEvents fac σ_final md p.spec.postconditions)
  /-- An extension command that resolves to a call of `n` from the store `σ₁` and the global value
      `γ₁` it reached, whose callee is opaque, runs that call as its contract, as
      `call_contract_sem` does, from `σ₁`, and ends in `γ₁`. Its events are its own, then the
      call's. Ending in `γ₁` is the same frame assumption as in `call_contract_sem`: the opaque
      callee is taken not to change the global value, which a language with heap-writing opaque
      callees must not rely on. -/
  | ext_call_contract_sem {σ γ σ₁ γ₁ σO c n inst p₀ p callArgs σ' extEvents md fac σAO} :
      S.kind c = .ext →
      S.ExtE fac σ γ c (.call σ₁ γ₁ n callArgs md inst) extEvents →
      π n = .some p₀ →
      inst p₀ = .some p →
      p.body.isOpaque = true →
      Calls.CallEntry fac σ₁ p callArgs σAO →
      Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO →
      Calls.CallExit fac σ₁ p callArgs σO σ' →
      ----
      EvalCmdViewE S π fac σ γ c σ' γ₁
        (extEvents ++
          Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions))

/-- A command step of a structured body, recorded with the global values around it: an
    `EvalCmdViewE S π` step from `σ` and `γ` to `σ'` and `γ'` emitting `evs` records the single
    step `(γ, evs, γ')`. `BigStepViewE.structured` runs `StepStmtE` over it and threads the global
    value through the recorded steps with `Calls.GChain`. -/
inductive EvalCmdStepE [HasBoolOps P] [HasFvar P] [HasFvars P] {CmdT : Type} {G : Type}
    (S : Calls.CmdSem P CmdT Hdr G)
    (π : String → Option (Procedure P CmdT Hdr)) :
    P.Factory → SemanticStore P → CmdT → SemanticStore P → List (G × Trace P × G) → Prop where
  | mk {fac σ γ c σ' γ' evs} :
      EvalCmdViewE S π fac σ γ c σ' γ' evs →
      ----
      EvalCmdStepE S π fac σ c σ' [(γ, evs, γ')]

end

end ViewSemantics

/-! ## Recorded steps and the global value -/

namespace Calls

variable {P : PureExpr} {G : Type}

/-- No step threads `γ` to itself with no event. -/
theorem GChain.nil (γ : G) : GChain (P := P) γ [] γ [] := ⟨rfl, rfl⟩

/-- One step from `γ` to `γ'` threads `γ` to `γ'` with its events. -/
theorem GChain.single (γ γ' : G) (evs : Trace P) : GChain γ [(γ, evs, γ')] γ' evs :=
  ⟨rfl, [], by simp, rfl, rfl⟩

/-- Threading composes along the concatenation of the recorded steps and of their events. -/
theorem GChain.append {γ₁ γ₂ γ₃ : G} {s₁ s₂ : List (G × Trace P × G)} {e₁ e₂ : Trace P}
    (h₁ : GChain γ₁ s₁ γ₂ e₁) (h₂ : GChain γ₂ s₂ γ₃ e₂) : GChain γ₁ (s₁ ++ s₂) γ₃ (e₁ ++ e₂) := by
  induction s₁ generalizing γ₁ e₁ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h₁
    exact h₂
  | cons hd tl ih =>
    obtain ⟨a, e, b⟩ := hd
    obtain ⟨rfl, evs', rfl, h⟩ := h₁
    exact ⟨rfl, evs' ++ e₂, by simp, ih h⟩


/-- The recorded steps determine the events they thread and the value they end in. -/
theorem GChain.unique {γ γ' γ'' : G} {s : List (G × Trace P × G)} {e e' : Trace P}
    (h : GChain γ s γ' e) (h' : GChain γ s γ'' e') : e = e' ∧ γ' = γ'' := by
  induction s generalizing γ e e' with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    obtain ⟨a, x, b⟩ := hd
    obtain ⟨rfl, e₁, rfl, h⟩ := h
    obtain ⟨-, e₂, rfl, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := ih h h'
    exact ⟨rfl, rfl⟩

/-- With no global state, recorded steps thread `()` with their events in order. -/
theorem GChain.unit_flat (steps : List (Unit × Trace P × Unit)) :
    GChain () steps () (steps.flatMap fun s => s.2.1) := by
  induction steps with
  | nil => exact GChain.nil _
  | cons hd tl ih => exact ⟨rfl, _, by simp, ih⟩

variable [HasBool P] [HasBoolOps P] {CmdT : Type}

omit [HasBoolOps P] in
/-- A statement step over a command relation `E` is a statement step over `E'`, with its events
    related by `R`, when every command step over `E` is one over `E'` with related events and `R`
    relates the empty event lists. -/
theorem stepStmtE_sim {EvT EvT' : Type _} {E : EvalCmdParamE P CmdT EvT}
    {E' : EvalCmdParamE P CmdT EvT'} (R : List EvT → List EvT' → Prop) (hnil : R [] [])
    (hcmd : ∀ f σ c σ' evs, E f σ c σ' evs → ∃ evs', E' f σ c σ' evs' ∧ R evs evs')
    {c : Config P CmdT} {evs : List EvT} {c' : Config P CmdT} (h : StepStmtE P E c evs c') :
    ∃ evs', StepStmtE P E' c evs' c' ∧ R evs evs' := by
  induction h with
  | step_cmd hE =>
    obtain ⟨evs', hE', hR⟩ := hcmd _ _ _ _ _ hE
    exact ⟨evs', .step_cmd hE', hR⟩
  | step_seq_inner _ ih =>
    obtain ⟨evs', h', hR⟩ := ih
    exact ⟨evs', .step_seq_inner h', hR⟩
  | step_block_body _ ih =>
    obtain ⟨evs', h', hR⟩ := ih
    exact ⟨evs', .step_block_body h', hR⟩
  | step_ite_true h => exact ⟨[], .step_ite_true h, hnil⟩
  | step_ite_false h => exact ⟨[], .step_ite_false h, hnil⟩
  | step_loop_enter h => exact ⟨[], .step_loop_enter h, hnil⟩
  | step_loop_exit h => exact ⟨[], .step_loop_exit h, hnil⟩
  | step_block_exit_match h => exact ⟨[], .step_block_exit_match h, hnil⟩
  | step_block_exit_mismatch h => exact ⟨[], .step_block_exit_mismatch h, hnil⟩
  | _ => exact ⟨[], by constructor, hnil⟩

omit [HasBool P] [HasBoolOps P] in
/-- A run of `r` is a run of `r'`, with its events related by `R`, when every step of `r` is one of
    `r'` with related events and `R` relates the empty lists and is closed under concatenation. -/
theorem reflTransTrace_sim {A : Type _} {EvT EvT' : Type _} {r : A → List EvT → A → Prop}
    {r' : A → List EvT' → A → Prop} (R : List EvT → List EvT' → Prop) (hnil : R [] [])
    (happ : ∀ a b a' b', R a a' → R b b' → R (a ++ b) (a' ++ b'))
    (hstep : ∀ x e y, r x e y → ∃ e', r' x e' y ∧ R e e') {x y : A} {evs : List EvT}
    (h : ReflTransTrace r x evs y) : ∃ evs', ReflTransTrace r' x evs' y ∧ R evs evs' := by
  induction h with
  | refl => exact ⟨[], .refl _, hnil⟩
  | step x e y rest z hs _ ih =>
    obtain ⟨e', hs', hR⟩ := hstep _ _ _ hs
    obtain ⟨rest', hr', hR'⟩ := ih
    exact ⟨e' ++ rest', .step _ _ _ _ _ hs' hr', happ _ _ _ _ hR hR'⟩

omit [HasBool P] [HasBoolOps P] in
/-- A run of `r` maps along `f` to a run of `r'` with the same events, when every step of `r`
    does. -/
theorem reflTransTrace_map {A B : Type _} {EvT : Type _} {r : A → List EvT → A → Prop}
    {r' : B → List EvT → B → Prop} (f : A → B) (hstep : ∀ x e y, r x e y → r' (f x) e (f y))
    {x y : A} {evs : List EvT} (h : ReflTransTrace r x evs y) :
    ReflTransTrace r' (f x) evs (f y) := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ _ _ hs _ ih => exact .step _ _ _ _ _ (hstep _ _ _ hs) ih

end Calls

variable {P : PureExpr}
  [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  [HasBool P] [HasBoolOps P] [HasFvar P] [HasFvars P]

/-- Event-producing execution of a procedure body of `CmdExt P`, structured or CFG, from its
    entry environment to normal termination: `BigStepViewE` at `Calls.CmdExt.sem`, which has no
    global state, at `()`.  Inner scoping does not leak past the call: variables initialized by
    the body are dropped from the final store. -/
@[expose] def BigStepE (π : String → Option (Procedure P (CmdExt P) Hdr)) :
    Body P (CmdExt P) → Env P → SemanticStore P → Trace P → Prop :=
  fun b ρ σ' evs => BigStepViewE (Calls.CmdExt.sem (Hdr := Hdr)) π b ρ () σ' () evs

/-- Event-producing command semantics of `CmdExt P`: `EvalCmdViewE` at `Calls.CmdExt.sem`, which
    has no global state, at `()`.
    Base commands delegate to `EvalCmdE`.  A call emits the precondition events at the callee
    entry frame (`Calls.preconditionEvents`), executes its body from that frame, and emits the
    postcondition events at the callee's final frame (`Calls.postconditionEvents`). The call
    runs its body and interprets each contract clause with the active factory `fac`. A call
    to an opaque procedure uses its contract instead (`call_abstract_sem`). -/
@[expose] def EvalCmdExtE (π : String → Option (Procedure P (CmdExt P) Hdr)) :
    P.Factory → SemanticStore P → CmdExt P → SemanticStore P → Trace P → Prop :=
  fun fac σ c σ' evs => EvalCmdViewE (Calls.CmdExt.sem (Hdr := Hdr)) π fac σ () c σ' () evs

/-- A structured run over `EvalCmdExtE π` is a run over the recorded steps of `Calls.CmdExt.sem`
    that threads `()`, and back. -/
private theorem stepStmtStarE_ext_iff {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {c c' : Config P (CmdExt P)} {evs : Trace P} :
    ReflTransTrace (StepStmtE P (EvalCmdExtE π)) c evs c' ↔
      ∃ steps, ReflTransTrace (StepStmtE P (EvalCmdStepE (Calls.CmdExt.sem (Hdr := Hdr)) π))
        c steps c' ∧ Calls.GChain () steps () evs := by
  constructor
  · intro h
    exact Calls.reflTransTrace_sim (fun evs steps => Calls.GChain () steps () evs)
      (Calls.GChain.nil _) (fun _ _ _ _ h₁ h₂ => h₁.append h₂)
      (fun _ _ _ hs => Calls.stepStmtE_sim
        (E' := EvalCmdStepE (Calls.CmdExt.sem (Hdr := Hdr)) π)
        (fun evs steps => Calls.GChain () steps () evs)
        (Calls.GChain.nil _)
        (fun _ _ _ _ evs hE => ⟨[((), evs, ())], .mk hE, Calls.GChain.single _ _ _⟩) hs) h
  · rintro ⟨steps, h, hc⟩
    obtain ⟨evs', h', hc'⟩ := Calls.reflTransTrace_sim
      (fun steps evs => Calls.GChain () steps () evs)
      (Calls.GChain.nil _) (fun _ _ _ _ h₁ h₂ => h₁.append h₂)
      (fun _ _ _ hs => Calls.stepStmtE_sim (E' := EvalCmdExtE π)
        (fun steps evs => Calls.GChain () steps () evs)
        (Calls.GChain.nil _) (fun _ _ _ _ _ hE => by
          cases hE with
          | mk hE => exact ⟨_, hE, Calls.GChain.single _ _ _⟩) hs) h
    obtain ⟨rfl, -⟩ := hc.unique hc'
    exact h'

/-- A CFG run over `EvalCmdExtE π` is a run of `Calls.CmdExt.sem` over the state `Env P × Unit`,
    and back. -/
private theorem stepCFGStarE_ext_iff {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {c c' : CFGConfig String (CmdExt P) P} {evs : Trace P} :
    ReflTransTrace (StepCFGE P (EvalCmdExtE π)) c evs c' ↔
      ReflTransTrace (StepCFGGE P (EvalCmdViewE (Calls.CmdExt.sem (Hdr := Hdr)) π))
        (c, ()) evs (c', ()) := by
  constructor
  · intro h
    refine Calls.reflTransTrace_map (fun c => (c, ())) (fun _ _ _ hs => ?_) h
    cases hs with
    | fetch h => exact StepCFGStateE.fetch (s := (_, ())) h
    | step_cmd h => exact StepCFGStateE.step_cmd (s := (_, ())) (r := (_, ())) h
    | goto_true h => exact StepCFGStateE.goto_true (s := (_, ())) h
    | goto_false h => exact StepCFGStateE.goto_false (s := (_, ())) h
    | finish => exact StepCFGStateE.finish (s := (_, ()))
  · intro h
    refine Calls.reflTransTrace_map
      (r := StepCFGGE P (EvalCmdViewE (Calls.CmdExt.sem (Hdr := Hdr)) π))
      Prod.fst (fun _ _ _ hs => ?_) h
    cases hs with
    | fetch h => exact .fetch h
    | step_cmd h => exact .step_cmd h
    | goto_true h => exact .goto_true h
    | goto_false h => exact .goto_false h
    | finish => exact .finish

/-- A structured body runs wrapped in `Stmt.block "" ss #[]`, which scopes `init`s and catches
    `exit ""`. -/
theorem BigStepE.structured {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {ss : List (Stmt P (CmdExt P))} {opq : Bool} {ρ ρ' : Env P} {emitted : Trace P}
    (h : ReflTransTrace (StepStmtE P (EvalCmdExtE π)) (.stmt (Stmt.block "" ss #[]) ρ) emitted
      (.terminal ρ')) :
    BigStepE π (.structured ss opq) ρ ρ'.store emitted :=
  let ⟨_, h', hc⟩ := stepStmtStarE_ext_iff.1 h
  BigStepViewE.structured h' hc

/-- A CFG body runs from its entry block to `finish`; the final store is projected through the
    entry store to drop body-local variables. -/
theorem BigStepE.cfg {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {g : DetCFG P (CmdExt P)} {opq : Bool} {ρ ρ' : Env P} {emitted : Trace P}
    (h : ReflTransTrace (StepCFGE P (EvalCmdExtE π)) (.atBlock g g.entry ρ) emitted
      (.terminal ρ')) :
    BigStepE π (.cfg g opq) ρ (projectStore ρ.store ρ'.store) emitted :=
  BigStepViewE.cfg (stepCFGStarE_ext_iff.1 h)

/-- A base command evaluates as `EvalCmdE` evaluates it. -/
theorem EvalCmdExtE.cmd_sem {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {fac : P.Factory} {σ σ' : SemanticStore P} {c : Cmd P} {emitted : Trace P}
    (h : EvalCmdE (P := P) fac σ c σ' emitted) :
    EvalCmdExtE π fac σ (.cmd c) σ' emitted :=
  EvalCmdViewE.base_sem rfl h

/-- Arguments are matched positionally in three alignments:
    `Calls.getInputExprs callArgs` ↔ `ProcedureHeader.inputParams p.header`;
    `CallArg.getLhs callArgs` ↔ `ProcedureHeader.outputParams p.header`; and
    `CallArg.getOutArgs callArgs` ↔ `Calls.outputOnlyParams p.header`.  The third alignment
    follows from the second because every inout formal is passed as `.inoutArg`.  The callee `p`
    is `π`'s procedure `n` instantiated at the call's type arguments
    (`Calls.typeInstantiatedCallee`).  This rule applies to a callee whose body is not opaque; a
    call to an opaque procedure uses its contract instead (`call_abstract_sem`). -/
theorem EvalCmdExtE.call_sem {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {σ : SemanticStore P} {n : String} {tyArgs : Option (List P.Ty)}
    {p : Procedure P (CmdExt P) Hdr} {callArgs : List (CallArg P)} {σ' σ_final : SemanticStore P}
    {bodyEvents : Trace P} {md : MetaData P} {fac : P.Factory} {σAO : SemanticStore P}
    (hπ : Calls.typeInstantiatedCallee π n tyArgs = .some p)
    (hno : p.body.isOpaque = false)
    (hentry : Calls.CallEntry fac σ p callArgs σAO)
    (hbody : BigStepE π p.body ⟨σAO, fac⟩ σ_final bodyEvents)
    (hexit : Calls.CallExit fac σ p callArgs σ_final σ') :
    EvalCmdExtE π fac σ (.call n tyArgs callArgs md) σ'
      (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
        bodyEvents ++
        Calls.postconditionEvents fac σ_final md p.spec.postconditions) := by
  obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hπ
  exact EvalCmdViewE.call_sem rfl hp₀ hinst hno hentry hbody hexit

/-- A call to an opaque procedure (`Body.isOpaque`) has the meaning of its contract, as in
    `EvalCmdExtContractE.call_sem`: it emits the precondition events at the callee entry frame
    (`Calls.preconditionEvents`), havocs the output formals,
    emits every postcondition as an assumption with its site metadata at the post-havoc frame,
    and writes the outputs back to the caller.  Arguments are matched
    positionally, and the callee is instantiated at the call's type arguments, as in
    `call_sem`. -/
theorem EvalCmdExtE.call_abstract_sem {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {σ σO : SemanticStore P} {n : String} {tyArgs : Option (List P.Ty)}
    {p : Procedure P (CmdExt P) Hdr} {callArgs : List (CallArg P)} {σ' : SemanticStore P}
    {md : MetaData P} {fac : P.Factory} {σAO : SemanticStore P}
    (hπ : Calls.typeInstantiatedCallee π n tyArgs = .some p)
    (ho : p.body.isOpaque = true)
    (hentry : Calls.CallEntry fac σ p callArgs σAO)
    (hhavoc : Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
    (hexit : Calls.CallExit fac σ p callArgs σO σ') :
    EvalCmdExtE π fac σ (.call n tyArgs callArgs md) σ'
      (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
        Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions)) := by
  obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hπ
  exact EvalCmdViewE.call_contract_sem rfl hp₀ hinst ho hentry hhavoc hexit

/-- Case analysis on `EvalCmdExtE` by its three rules, a base command (`cmd_sem`), a call
    (`call_sem`) and a call to an opaque callee (`call_abstract_sem`), as for an inductive with
    those constructors. -/
@[elab_as_elim, cases_eliminator]
theorem EvalCmdExtE.casesOn' {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {motive : ∀ fac σ c σ' evs, EvalCmdExtE π fac σ c σ' evs → Prop}
    {fac : P.Factory} {σ : SemanticStore P} {c : CmdExt P} {σ' : SemanticStore P}
    {evs : Trace P} (h : EvalCmdExtE π fac σ c σ' evs)
    (cmd_sem : ∀ {fac σ c σ' emitted} (h : EvalCmdE (P := P) fac σ c σ' emitted),
      motive fac σ (.cmd c) σ' emitted (EvalCmdExtE.cmd_sem h))
    (call_sem : ∀ {σ n tyArgs p callArgs σ' σ_final bodyEvents md fac σAO}
      (hπ : Calls.typeInstantiatedCallee π n tyArgs = .some p)
      (hno : p.body.isOpaque = false)
      (hentry : Calls.CallEntry fac σ p callArgs σAO)
      (hbody : BigStepE π p.body ⟨σAO, fac⟩ σ_final bodyEvents)
      (hexit : Calls.CallExit fac σ p callArgs σ_final σ'),
      motive fac σ (.call n tyArgs callArgs md) σ'
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          bodyEvents ++
          Calls.postconditionEvents fac σ_final md p.spec.postconditions)
        (EvalCmdExtE.call_sem hπ hno hentry hbody hexit))
    (call_abstract_sem : ∀ {σ σO n tyArgs p callArgs σ' md fac σAO}
      (hπ : Calls.typeInstantiatedCallee π n tyArgs = .some p)
      (ho : p.body.isOpaque = true)
      (hentry : Calls.CallEntry fac σ p callArgs σAO)
      (hhavoc : Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
      (hexit : Calls.CallExit fac σ p callArgs σO σ'),
      motive fac σ (.call n tyArgs callArgs md) σ'
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions))
        (EvalCmdExtE.call_abstract_sem hπ ho hentry hhavoc hexit)) :
    motive fac σ c σ' evs h := by
  cases h with
  | base_sem hk hb =>
    cases Calls.CmdExt.sem_kind_base hk
    exact cmd_sem hb
  | call_sem hk hπ hinst hno hentry hbody hexit =>
    obtain ⟨tyArgs, rfl, hcallee⟩ := Calls.CmdExt.sem_kind_call_callee hk hπ hinst
    exact call_sem hcallee hno hentry hbody hexit
  | call_contract_sem hk hπ hinst ho hentry hhavoc hexit =>
    obtain ⟨tyArgs, rfl, hcallee⟩ := Calls.CmdExt.sem_kind_call_callee hk hπ hinst
    exact call_abstract_sem hcallee ho hentry hhavoc hexit
  | ext_sem hk => exact absurd hk (Calls.CmdExt.sem_kind_ne_ext _)
  | ext_call_sem hk => exact absurd hk (Calls.CmdExt.sem_kind_ne_ext _)
  | ext_call_contract_sem hk => exact absurd hk (Calls.CmdExt.sem_kind_ne_ext _)

/-- Case analysis on `BigStepE` by its two rules, a structured body and a CFG body. -/
@[elab_as_elim, cases_eliminator]
theorem BigStepE.casesOn' {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {motive : ∀ b ρ σ' evs, BigStepE π b ρ σ' evs → Prop}
    {b : Body P (CmdExt P)} {ρ : Env P} {σ' : SemanticStore P} {evs : Trace P}
    (h : BigStepE π b ρ σ' evs)
    (structured : ∀ {ss opq ρ ρ' emitted}
      (h : ReflTransTrace (StepStmtE P (EvalCmdExtE π)) (.stmt (Stmt.block "" ss #[]) ρ) emitted
        (.terminal ρ')),
      motive (.structured ss opq) ρ ρ'.store emitted (BigStepE.structured h))
    (cfg : ∀ {g opq ρ ρ' emitted}
      (h : ReflTransTrace (StepCFGE P (EvalCmdExtE π)) (.atBlock g g.entry ρ) emitted
        (.terminal ρ')),
      motive (.cfg g opq) ρ (projectStore ρ.store ρ'.store) emitted (BigStepE.cfg h)) :
    motive b ρ σ' evs h := by
  cases h with
  | structured R hc => exact structured (stepStmtStarE_ext_iff.2 ⟨_, R, hc⟩)
  | cfg R => exact cfg (stepCFGStarE_ext_iff.2 R)

/-! ## Contract-based command semantics -/

/-- Event-producing contract abstraction of `CmdExt P`: a call is replaced by its
    specification instead of running its body.  Base commands delegate to
    `EvalCmdE`.  A call emits the precondition events at the callee entry frame
    (`Calls.preconditionEvents`), havocs the output formals, emits every postcondition as an
    assumption with its site metadata at the post-havoc frame, and writes the outputs back to
    the caller.
    No procedure body is executed. -/
inductive EvalCmdExtContractE [HasVal P]
    (π : String → Option (Procedure P (CmdExt P) Hdr)) :
    P.Factory → SemanticStore P → CmdExt P → SemanticStore P → Trace P → Prop where
  | cmd_sem {fac σ c σ' emitted} :
      EvalCmdE (P := P) fac σ c σ' emitted →
      ----
      EvalCmdExtContractE π fac σ (.cmd c) σ' emitted

  /-- Arguments are matched positionally, and the callee instantiated, as in
      `EvalCmdExtE.call_sem`. -/
  | call_sem {σ σO n tyArgs p callArgs σ' md fac σAO} :
      Calls.typeInstantiatedCallee π n tyArgs = .some p →
      Calls.CallEntry fac σ p callArgs σAO →
      Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO →
      Calls.CallExit fac σ p callArgs σO σ' →
      ----
      EvalCmdExtContractE π fac σ (.call n tyArgs callArgs md) σ'
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions))

/-- Reflexive-transitive statement execution over the call-aware command relation,
    with chronological events. -/
abbrev StepStmtExtStarE
    (π : String → Option (Procedure P (CmdExt P) Hdr)) :=
  ReflTransTrace (StepStmtE P (EvalCmdExtE π))

/-- One statement step over the call-aware command relation. -/
abbrev StepStmtExtE
    (π : String → Option (Procedure P (CmdExt P) Hdr)) :=
  StepStmtE P (EvalCmdExtE π)

end

end Imperative
