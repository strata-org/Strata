/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.ContractToHoareTripleProps
public import Strata.DL.Imperative.Logic.TraceRelations
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.InterpreterCallProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import all Strata.Languages.Core.Logic.ContractToHoareTripleProps

/-! # Hoare rule for Core procedure calls

This module turns a proven `Procedure.contractTriple` into a Hoare triple for a call to that
procedure. `Procedure.storeFrame` states agreement outside the callee's declared outputs,
`Procedure.bodyFrame` requires every body execution to establish that relation, and
`Procedure.bodyFrameFrom` every execution from an entry its gate admits;
`Procedure.bodyFrameFrom_of_writesAllowed` derives the latter from the type checker's check that a
body writes only its outputs and locals. `Procedure.bodyOutputsTyped` guarantees canonical values
for declared output types; `Procedure.outputAsPredicate_of_run` shows that every run keeps the
outputs at the types they hold at entry. `Procedure.InitEnvWFHoldsAtEntry` says that the gate of
the callee's body holds at the entry frames calls build. `Procedure.call_of_contract` transports
these facts and the semantic contract to the caller; like `Procedure.contractStep_of_contract`, it
takes the gated frame `Procedure.bodyFrameFrom`, and `Procedure.bodyFrameFrom_of_bodyFrame`
supplies it from `Procedure.bodyFrame`.  `Procedure.call_of_contract_of_extends` and
`Procedure.contractStep_of_contract` read the call over any factory extending the callee's preceding
one, such as the factory of a caller declared after functions the callee does not see: the callee's
body runs at the caller's runtime factory, and its restriction to the callee's factory
(`Lambda.ModeledFactory.restrictTo`, `BigStepE.mapFactory`) is a run the callee's triple covers.
`HoareTotal.Procedure.call_of_contract` is its total-correctness counterpart: it gives a
`HoareTotal.Triple` for the call when the call can also execute.
Supporting contract-event and statement-run metatheory lives in the corresponding
property modules.
-/

public section

namespace Core.Logic

open Core Imperative Strata.Logic Imperative.Logic

namespace Hoare


/-! ### A contract-aware rule for procedure calls

A `call` executes its callee's body; if that body meets the callee's contract, the
call satisfies a Hoare triple whose pre/postcondition are related to the contract by
two side conditions. -/

/-- Entry and exit stores of `proc` agree at every variable except its declared
outputs. Since inout parameters occur among `header.outputs`, they are included in
the permitted write set. -/
@[expose] def Procedure.storeFrame (proc : Procedure)
    (σ_entry σ_exit : CoreStore) : Prop :=
  Imperative.invStoresExcept σ_entry σ_exit (ListMap.keys proc.header.outputs)

/-- Every event-producing execution of `proc`'s body respects the write set
specified by its signature. -/
@[expose] def Procedure.bodyFrame
    (π : String → Option Procedure)
    (proc : Procedure) : Prop :=
  ∀ σ_entry fac σ_exit emitted,
    CoreBodyExecE π proc.body ⟨σ_entry, fac⟩ σ_exit emitted →
    Procedure.storeFrame proc σ_entry σ_exit

/-- The gate of a procedure body at an entry environment: `BlockInitEnvWF` of a structured
    body as a block, `CFGInitEnvWF` of a CFG body, and nothing of an abstract body. -/
@[expose] def Procedure.Body.GateHolds (params : InitEnvWFParams) (body : Procedure.Body)
    (ρ : Imperative.Env Expression) : Prop :=
  match body with
  | .structured bss _ => BlockInitEnvWF params [Imperative.Stmt.block "" bss #[]] ρ
  | .cfg cfg _ => CFGInitEnvWF params cfg ρ
  | .abstract => True

/-- Every event-producing execution of `proc`'s body from an entry meeting the body's gate at
    `params` respects the write set specified by its signature.  An abstract body has no
    execution. -/
@[expose] def Procedure.bodyFrameFrom (params : InitEnvWFParams)
    (π : String → Option Procedure) (proc : Procedure) : Prop :=
  ∀ σ_entry fac σ_exit emitted,
    Procedure.Body.GateHolds params proc.body { store := σ_entry, factory := fac } →
    CoreBodyExecE π proc.body ⟨σ_entry, fac⟩ σ_exit emitted →
    Procedure.storeFrame proc σ_entry σ_exit

/-- A body that respects its frame from every entry respects it from the entries its gate
    admits. -/
theorem Procedure.bodyFrameFrom_of_bodyFrame (params : InitEnvWFParams)
    {π : String → Option Procedure} {proc : Procedure} (h : Procedure.bodyFrame π proc) :
    Procedure.bodyFrameFrom params π proc :=
  fun σ fac σ' evs _ hrun => h σ fac σ' evs hrun

/-- **A body that writes only its outputs and its own locals respects its frame** from every
    entry its gate admits.  The premise is the check of type checking
    (`WF.WFProcedureProp.writesAllowed`). -/
theorem Procedure.bodyFrameFrom_of_writesAllowed (params : InitEnvWFParams)
    (π : String → Option Procedure) {proc : Procedure}
    (h : ∀ v ∈ HasVarsImp.modifiedVars (P := Expression) proc.body,
      v ∈ ListMap.keys proc.header.outputs ∨
        v ∈ HasVarsImp.definedVars (P := Expression) proc.body false) :
    Procedure.bodyFrameFrom params π proc := by
  /-
  Proof: let `y` be no output; show `σ_exit y = σ_entry y`.
    1. The body's exit store is the store its inner run ends in, projected through the entry
       store: `σ_exit y = σ_in y` when `σ_entry` binds `y`, and `none` otherwise
       by `stmt_block_reaches_doneE` (structured) or the CFG rule of `CoreBodyExecE`.
    2. case `σ_entry y = none`: done by 1.
    3. case `σ_entry y = some v`:
       3.1. `y` is no local, by the gate's `defsUndefined`.
       3.2. `y` is not modified, by `h`, 3.1 and `y` being no output.
       3.3. `σ_in y = some v`, by 3.2: a run keeps a variable it does not modify
            (`stmts_run_keeps_of_not_modified`, `cfg_run_keeps_of_not_modified`).
       3.4. done by 1 and 3.3.
  -/
  intro σ fac σ' evs hgate hrun
  refine Imperative.invStoresExcept_of_agree fun y hy => ?_
  cases hb : proc.body with
  | abstract =>
    rw [hb] at hrun
    cases hrun
  | structured ss opq =>
    rw [hb] at hrun hgate h
    cases hrun with
    | structured hr =>
      obtain ⟨ρin, hin, hρ'⟩ := Imperative.stmt_block_reaches_doneE (P := Expression)
        (EvalCmd := EvalCommandE π) (.inl hr)
      rw [hρ']
      show σ y = Imperative.projectStore σ ρin.store y
      unfold Imperative.projectStore
      cases hσy : σ y with
      | none => simp
      | some v =>
        have hnl : y ∉ Block.definedVars ss false := fun hm => by
          have hu := hgate.defsUndefined y
            (by simpa [Block.definedVars, Stmt.definedVars] using hm)
          simp [hσy] at hu
        have hnm : y ∉ Block.modifiedVars ss := fun hm => (h y hm).elim hy hnl
        simp only [Option.isSome_some, ite_true]
        exact (stmts_run_keeps_of_not_modified π hin hσy hnm).symm
  | cfg g opq =>
    rw [hb] at hrun hgate h
    cases hrun with
    | cfg hr =>
      rename_i ρ'
      show σ y = Imperative.projectStore σ ρ'.store y
      unfold Imperative.projectStore
      cases hσy : σ y with
      | none => simp
      | some v =>
        have hnl : y ∉ HasVarsImp.definedVars (P := Expression) g false := fun hm => by
          have hu := hgate.defsUndefined y hm
          simp [hσy] at hu
        have hnm : y ∉ HasVarsImp.modifiedVars (P := Expression) g := fun hm =>
          (h y hm).elim hy hnl
        simp only [Option.isSome_some, ite_true]
        exact (cfg_run_keeps_of_not_modified (EvalCmd := EvalCommandE π)
          (c := .atBlock g g.entry ⟨σ, fac⟩) (evalCommandE_keeps_of_not_modified π)
          (fun t b hbm c hcm hyc => hnm (by
            simp only [HasVarsImp.modifiedVars, List.mem_flatMap]
            exact ⟨(t, b), hbm, c, hcm, hyc⟩)) hr ⟨rfl, hσy⟩).symm

/-- **A run of a body keeps its outputs at their declared types**, when they hold values of
    those types at an entry store that holds only values of the runtime factory. -/
theorem Procedure.outputAsPredicate_of_run (π : String → Option Procedure) {proc : Procedure}
    {σ : CoreStore} {fac : Expression.Factory} {σ' : CoreStore} {evs : Trace Expression}
    (hwf : WellFormedStore σ fac)
    (hout : Procedure.outputAsPredicate proc { store := σ, factory := fac })
    (hrun : CoreBodyExecE π proc.body ⟨σ, fac⟩ σ' evs) :
    Procedure.outputAsPredicate proc { store := σ', factory := fac } := by
  /-
  Proof: let `(y, ty)` be an output; `σ y = some v` with `v` of sort `ty`.
    1. `v` has type `ty` at `fac` (`valueOfTy`), since `σ` holds only values.
    2. The inner run keeps `y` at type `ty`: every command does (`evalCommandE_preserves_typedAt`),
       and so does every run (`core_stmt_preserves_typedAtE`, `cfg_run_preserves_typedAt`).
    3. The exit store reads `y` as the inner run's final store does: directly (structured), or
       through `projectStore`, which keeps the slots `σ` binds (CFG).
    4. done by 2, 3 and `valueHasType_of_valueOfTy`.
  -/
  intro y ty hmem
  obtain ⟨v, hv, hvt⟩ := hout y ty hmem
  have hy : ∃ v, σ y = some v ∧ HasVal.valueOfTy fac v (.forAll [] ty) :=
    ⟨v, hv, Procedure.valueOfTy_of_valueHasType (hwf y v hv) hvt⟩
  suffices h : ∃ w, σ' y = some w ∧ ∃ f, HasVal.valueOfTy f w (.forAll [] ty) by
    obtain ⟨w, hw, _, hwt⟩ := h
    exact ⟨w, hw, Procedure.valueHasType_of_valueOfTy hwt⟩
  cases hb : proc.body with
  | abstract =>
    rw [hb] at hrun
    cases hrun
  | structured ss opq =>
    rw [hb] at hrun
    cases hrun with
    | structured hr =>
      obtain ⟨w, hw, hwt⟩ := core_stmt_preserves_typedAtE π hr hy
      exact ⟨w, hw, _, hwt⟩
  | cfg g opq =>
    rw [hb] at hrun
    cases hrun with
    | cfg hr =>
      rename_i ρ'
      obtain ⟨w, hw, hwt⟩ := cfg_run_preserves_typedAt
        (fun he hs => evalCommandE_preserves_typedAt π he hs) hr hy
      refine ⟨w, ?_, _, hwt⟩
      show (if (σ y).isSome = Bool.true then ρ'.store y else none) = some w
      rw [show σ y = some v from hv]
      exact hw

/-- Every event-producing execution of `proc`'s body binds its declared outputs
    to values matching their types, provided its inputs do so at entry. -/
@[expose] def Procedure.bodyOutputsTyped
    (factory : Lambda.Factory CoreLParams)
    (π : String → Option Procedure) (proc : Procedure) : Prop :=
  ∀ σ_entry fac σ_exit emitted,
    fac.factory = factory →
    Procedure.inputAsPredicate proc
        { store := σ_entry, factory := fac } →
    CoreBodyExecE π proc.body ⟨σ_entry, fac⟩ σ_exit emitted →
    Procedure.outputAsPredicate proc
      { store := σ_exit, factory := fac }

/-- **The gate of `proc`'s body holds at every entry frame a call builds.**  For every runtime
    factory over `factory` meeting the factory laws (`WellFormedSemanticEval`), every
    well-formed caller store `σ` and every list of call arguments, the callee entry frame `σAO`
    the call builds (`CallEntry`), when it binds the formals to values of their types, satisfies
    the gate of the body at `params`: `BlockInitEnvWF` of the body wrapped in its procedure
    block, or `CFGInitEnvWF` of a CFG body.

    `contractTriple` speaks only of entries satisfying the gate, so relating a call to its
    callee's contract needs the gate at the entry frames calls build.  The gate asks more of an
    entry than the contract's precondition does (for instance, that the frame binds no reserved
    name), which a caller knows of the frames its calls build but the callee's contract does not
    give.  The callee's triple is read over its own factory, so `factory` is the callee's
    `p.factoryBeforeProcedure` from the base factory its contract is read over:
    `Procedure.contractStep_of_contract` asks for the gate at the
    restriction of the call's runtime factory to it.  For a structured callee of a well-typed
    program it follows from the typing (`CallElim.initEnvWFHoldsAtEntry_of_wellTyped`). -/
@[expose] def Procedure.InitEnvWFHoldsAtEntry (params : InitEnvWFParams)
    (factory : Lambda.Factory CoreLParams) (proc : Procedure) : Prop :=
  ∀ (fac : Expression.Factory) (σ σAO : CoreStore) (args : List (Imperative.CallArg Expression)),
    fac.factory = factory → WellFormedSemanticEval (P := Expression) fac →
    WellFormedStore σ fac → CallEntry fac σ proc args σAO →
    Procedure.inputAsPredicate proc { store := σAO, factory := fac } →
    Procedure.outputAsPredicate proc { store := σAO, factory := fac } →
    Procedure.Body.GateHolds params proc.body { store := σAO, factory := fac }

/-- A havoc keeps the declared sort of every variable: a value of sort `ty` before the havoc
    becomes a value of the same sort after it, since each havocked value shares a type with the
    value it replaces. -/
private theorem sortAt_of_havocVars {fac : Expression.Factory} {σ σ' : CoreStore}
    {xs : List Expression.Ident} (h : HavocVars fac σ xs σ') :
    ∀ id ty, (∃ v, σ id = some v ∧ Procedure.valueHasType ty v) →
      ∃ v, σ' id = some v ∧ Procedure.valueHasType ty v := by
  induction h with
  | update_none => exact fun _ _ h => h
  | @update_some τ x v τ' _ _ _ hu hst _ ih =>
    intro id ty ⟨w, hw, hty⟩
    refine ih id ty ?_
    obtain ⟨_, hx', hfr⟩ := hu
    rcases Classical.em (x = id) with rfl | hne
    · obtain ⟨prev, ty', hprev, ⟨-, hp⟩, ⟨-, hv⟩⟩ := hst
      cases hprev.symm.trans hw
      exact ⟨v, hx', (Option.some.inj (hv.symm.trans hp)).trans hty⟩
    · exact ⟨w, (hfr id hne).trans hw, hty⟩

/-- **A procedure call meets a Hoare triple built from its callee's contract**, over a factory
    `F` extending the callee's `p.factoryBeforeProcedure procName` (`hext`), such as the factory
    before a caller declared after the callee (`Program.factoryBeforeProcedure_extends`).

    When the callee named `procName` meets its `contractTriple`, every execution from an entry
    its gate admits respects the output write set (`hframe`, `Procedure.bodyFrameFrom`), and
    every execution respects the declared output types, the call satisfies a
    `Triple` over `F`.  The call runs the instance of the callee at its type arguments
    (`Calls.typeInstantiatedCallee`), and the premises below are stated of that instance, which
    meets the contract as `contractTriple` requires of every instance.
    `hentry` establishes the contract precondition shared by both body kinds,
    which includes the callee's output typing at entry, and, depending on the resolved
    body, the structured block gate or the CFG gate.
    `haxioms` establishes, at the callee's entry, the axioms and `distinct`
    declarations visible to the callee, which its `contractTriple` assumes;
    `Core.Specification.AxiomsBeforeProcedureDecl.callee` gives it from the caller's
    entry when the program's declaration formulas read no variable
    (`Core.Specification.Analysis.Program.formulasTypedB`) and the callee is declared no
    later.
    `hexit` receives caller command well-formedness, `CallEntry`, the callee entry
    store, output typing, `Procedure.storeFrame`, and restoration of the entry factory,
    so it may relate caller actuals to preserved input-only formals before deriving the
    caller's postcondition. The CFG `contractTriple` already checks its
    postcondition on the projected final store, so no separate projection
    hypothesis is needed. For an opaque callee (`Body.isOpaque`) the call havocs the outputs and
    assumes the postconditions: the havoc keeps the declared output types that `contractPre`
    gives at the entry store, and the assumed postconditions give the contract postcondition, so
    `hentry` asks nothing more of an opaque callee.

    The contract precondition `hentry` gives and the postcondition `hexit` receives are read
    over `F`, at the call's runtime factory. The callee's triple is read over its own factory:
    the proof restricts the run of the callee's body to it (`Lambda.ModeledFactory.restrictTo`,
    `BigStepE.mapFactory`), so `houtputs` is stated at runtime factories over the callee's
    factory. `Procedure.call_of_contract` is the case `F = p.factoryBeforeProcedure procName`. -/
theorem Procedure.call_of_contract_of_extends (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) {tyArgs : Option (List Expression.Ty)}
    (callArgs : List (Imperative.CallArg Expression)) (md : Imperative.MetaData Expression)
    (Pre Post : Imperative.Env Expression → Prop)
    (hcontract : Procedure.contractTriple p params procName)
    {F : Lambda.Factory CoreLParams} (hext : (p.factoryBeforeProcedure procName).Extends F)
    (hframe : ∀ proc,
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Procedure.bodyFrameFrom params p.findProcByString? proc)
    (houtputs : ∀ proc,
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Procedure.bodyOutputsTyped (p.factoryBeforeProcedure procName)
        p.findProcByString? proc)
    (hentry : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Procedure.contractPre F proc { store := σAO, factory := ρ₀.factory } ∧
        if proc.body.isOpaque = Bool.true then True
        else Procedure.Body.GateHolds params proc.body { store := σAO, factory := ρ₀.factory })
    (haxioms : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Core.Specification.AxiomsBeforeProcedureDecl procName p
        { store := σAO, factory := ρ₀.factory })
    (hexit : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (ρ' : Imperative.Env Expression) (σ' σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Procedure.contractPost F proc ρ' →
      Procedure.outputAsPredicate proc ρ' →
      ρ'.factory = ρ₀.factory →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Procedure.storeFrame proc σAO ρ'.store →
      CallExit ρ₀.factory ρ₀.store proc callArgs ρ'.store σ' →
      Post { ρ₀ with store := σ' }) :
    Triple p.findProcByString? params Pre
      [Statement.call procName tyArgs callArgs md] Post
      (factory := F) := by
  obtain ⟨cproc₀, hcproc₀, hinsts⟩ := hcontract
  refine cmd (factory := F)
    p.findProcByString? params
    (Imperative.CmdExt.call procName tyArgs callArgs md)
    Pre Post (fun ρ₀ σ' emitted hpre hwf hstep => ?_)
  let I := DenoteBasedInterp F
  let Fn := p.factoryBeforeProcedure procName
  cases hstep with
  | @call_sem _ _ _ cproc _ _ σ_final bodyEvents _ _ σAO hcproc hno hcallentry hbodyE
      hcallexit =>
    -- The call runs an instance of the callee, which meets the callee's contract.
    obtain ⟨-, htriple⟩ : Procedure.contractChecksTyped cproc ∧ _ := by
      have hinst := hcproc
      simp only [Calls.typeInstantiatedCallee, hcproc₀, Option.bind_some] at hinst
      exact hinsts _ _ hinst
    obtain ⟨hcontractPre, hbodyWF⟩ :=
      hentry ρ₀ cproc _ hpre hwf hcproc hcallentry
    simp only [hno, Bool.false_eq_true, ↓reduceIte] at hbodyWF
    have hframeRel := hframe cproc hcproc _ _ _ _ hbodyWF hbodyE
    have hax := haxioms ρ₀ cproc _ hpre hwf hcproc hcallentry
    -- The callee's body runs at the call's factory; restricted to the callee's factory `Fn`,
    -- the run is one its triple covers.
    let fac := ρ₀.factory
    let φ := Lambda.ModeledFactory.restrictTo Fn
    have hφ : FactoryMapPreservesSemantics (P := Expression) φ :=
      factoryMapPreservesSemantics_restrictTo Fn
    have hfac : fac.factory = F := hcontractPre.2.1
    have hext' : Fn.Extends fac.factory := hfac ▸ hext
    have hfac' : (φ fac).factory = Fn := by
      show (fac.restrictTo Fn).factory = Fn
      rw [Lambda.ModeledFactory.restrictTo_of_extends hext']; rfl
    have hbodyE' := BigStepE.mapFactory hφ hbodyE
    have hevs : ∀ ev ∈ bodyEvents, ev.condition.factory.factory = F := fun ev hev => by
      rw [BigStepE.events_factory hbodyE ev hev]; exact hfac
    have hcontractPre' : Procedure.contractPre Fn cproc { store := σAO, factory := φ fac } :=
      ⟨fun label check hmem =>
        (Procedure.checkAsPredicate_restrictTo_iff hext hfac σAO label check).2
          (hcontractPre.1 label check hmem),
        hfac', hcontractPre.2.2.1, hcontractPre.2.2.2.1, hcontractPre.2.2.2.2⟩
    have hax' := Core.Specification.AxiomsBeforeProcedureDecl.mapFactory hφ hax
    have houtputsRel : Procedure.outputAsPredicate cproc ⟨σ_final, ρ₀.factory⟩ :=
      houtputs cproc hcproc σAO (φ fac) σ_final _ hfac' hcontractPre.2.2.2.1 hbodyE'
    -- A postcondition over `Fn` at the restricted factory holds over `F` at the call's.
    have hpostF : Procedure.contractPost Fn cproc { store := σ_final, factory := φ fac } →
        Procedure.contractPost F cproc { store := σ_final, factory := ρ₀.factory } :=
      fun hc label check hmem hattr =>
        (Procedure.checkAsPredicate_restrictTo_iff hext hfac σ_final label check).1
          (hc label check hmem hattr)
    -- The precondition assertions are valid once, independent of the body kind.
    have hvalidA :
        Trace.AssertionsValid Expression I
          (Calls.preconditionEvents ρ₀.factory σAO md cproc.spec.preconditions) :=
      assertionsValid_preconditionEvents I ρ₀.factory σAO md _
        (fun label check hmem _ =>
          Procedure.checkAsPredicate_of_exprEq (check' := check) label
            { check with md := check.md.setCallSiteFileRange md } hcontractPre.2.1 rfl
            (hcontractPre.1 label check hmem))
    -- Shared proof tail: given the body triple's conclusion about a post-env
    -- `ρpost` whose store is the callee's final store, discharge the call's
    -- obligation.  Both body kinds instantiate it, differing only in `ρpost`.
    have finish : ∀ (ρpost : Imperative.Env Expression) (bodyEvents : Trace Expression),
        ρpost.factory = ρ₀.factory →
        Procedure.outputAsPredicate cproc ρpost →
        Procedure.storeFrame cproc σAO ρpost.store →
        CallExit ρ₀.factory ρ₀.store cproc callArgs ρpost.store σ' →
        (Trace.AssertionsValid Expression I bodyEvents ∧
          (Trace.Reachable Expression I bodyEvents →
            Procedure.contractPost F cproc ρpost)) →
        Trace.AssertionsValid Expression I
            (Calls.preconditionEvents ρ₀.factory σAO md cproc.spec.preconditions ++
              bodyEvents ++
              Calls.postconditionEvents ρ₀.factory ρpost.store md cproc.spec.postconditions) ∧
          (Trace.Reachable Expression I
              (Calls.preconditionEvents ρ₀.factory σAO md cproc.spec.preconditions ++
                bodyEvents ++
                Calls.postconditionEvents ρ₀.factory ρpost.store md cproc.spec.postconditions) →
            Post { ρ₀ with store := σ' }) := by
      intro ρpost bodyEvents hρpostfac houtputsρ hframeρ hcallexitρ htb
      have hvalidB : Procedure.postAsPredicate F cproc ρpost →
          Trace.AssertionsValid Expression I
            (Calls.postconditionEvents ρ₀.factory ρpost.store md cproc.spec.postconditions) := by
        intro hpostC
        refine assertionsValid_postconditionEvents I ρ₀.factory ρpost.store md
          cproc.spec.postconditions (fun label check hmem hattr world => ?_)
        have h := hpostC label check hmem hattr world
        rw [hρpostfac] at h
        exact h
      refine ⟨?_, ?_⟩
      · refine Trace.AssertionsValid.append_of_reachable_left I
          (Trace.AssertionsValid.append_of_reachable_left I hvalidA (fun _ => htb.1)) ?_
        exact fun hreachAB => hvalidB (htb.2 (Trace.Reachable.right_of_append I hreachAB))
      · intro hreach
        exact hexit ρ₀ cproc ρpost σ' _ hpre hwf hcproc
          (htb.2 (Trace.Reachable.right_of_append I
            (Trace.Reachable.left_of_append I hreach)))
          houtputsρ hρpostfac hcallentry hframeρ hcallexitρ
    -- What the callee's triple says of the restricted body run, read back over `F`.
    have htb' : Trace.AssertionsValid Expression (DenoteBasedInterp Fn)
          (bodyEvents.map (Event.mapFactory φ)) ∧
        (Trace.Reachable Expression (DenoteBasedInterp Fn)
            (bodyEvents.map (Event.mapFactory φ)) →
          Procedure.contractPost Fn cproc { store := σ_final, factory := φ fac }) := by
      cases hcbody : cproc.body with
      | structured cbss =>
        rw [hcbody] at hbodyE' htriple hbodyWF
        cases hbodyE' with
        | structured hrun =>
          rename_i ρ'
          have hρ'fac : ρ'.factory = φ fac := (Imperative.starE_preserves_factory hrun).symm
          have hrun' := Imperative.stmtRun_to_singletonE
            (EvalCommandE p.findProcByString?) hrun
          have htb := Strata.Logic.Hoare.TripleWith.run htriple
            { store := σAO, factory := φ fac } ρ' _ ⟨hcontractPre', hax'⟩
            (BlockInitEnvWF.restrictTo hext' hbodyWF) (Or.inl hrun')
          refine ⟨htb.1, fun hr => ?_⟩
          have hpost := htb.2 hr
          obtain ⟨σ'', F''⟩ := ρ'
          simp only at hρ'fac
          subst hρ'fac
          exact hpost
      | cfg cfg =>
        rw [hcbody] at hbodyE' htriple hbodyWF
        cases hbodyE' with
        | cfg hrun =>
          rename_i ρ'
          have hρ'fac : ρ'.factory = φ fac := (StepCFGStarE.preserves_factory hrun).symm
          have htb := Strata.Logic.Hoare.TripleWith.run
            (htriple { store := σAO, factory := φ fac })
            { store := σAO, factory := φ fac } ρ' _ ⟨⟨hcontractPre', hax'⟩, rfl⟩
            (CFGInitEnvWF.restrictTo hext' hbodyWF) (Or.inl hrun)
          refine ⟨htb.1, fun hr => ?_⟩
          have hpost := htb.2 hr
          obtain ⟨σ'', F''⟩ := ρ'
          simp only at hρ'fac
          subst hρ'fac
          exact hpost
      | abstract =>
        rw [hcbody] at hbodyE'
        cases hbodyE'
    exact finish ⟨σ_final, ρ₀.factory⟩ bodyEvents rfl houtputsRel hframeRel hcallexit
      ⟨assertionsValid_of_restrictTo hext hevs htb'.1,
        fun hr => hpostF (htb'.2 (reachable_restrictTo hext hevs hr))⟩
  | @call_abstract_sem _ σO _ _ cproc _ _ _ _ σAO hcproc hab hcallentry hhavoc hcallexit =>
    obtain ⟨hcontractPre, -⟩ := hentry ρ₀ cproc _ hpre hwf hcproc hcallentry
    have hout : Procedure.outputAsPredicate cproc { store := σO, factory := ρ₀.factory } :=
      fun id ty hmem => sortAt_of_havocVars hhavoc id ty (hcontractPre.2.2.2.2.1 id ty hmem)
    have hvalidA :
        Trace.AssertionsValid Expression I
          (Calls.preconditionEvents ρ₀.factory σAO md cproc.spec.preconditions) :=
      assertionsValid_preconditionEvents I ρ₀.factory σAO md _
        (fun label check hmem _ =>
          Procedure.checkAsPredicate_of_exprEq (check' := check) label
            { check with md := check.md.setCallSiteFileRange md } hcontractPre.2.1 rfl
            (hcontractPre.1 label check hmem))
    refine ⟨Trace.AssertionsValid.append_of_reachable_left I hvalidA
      (fun _ => Trace.AssertionsValidFrom.of_forall_assume I fun _ he => by
        simp only [Calls.assumeEvents, List.mem_map] at he
        obtain ⟨_, -, rfl⟩ := he
        exact ⟨_, rfl⟩), fun ⟨w, hw⟩ => ?_⟩
    refine hexit ρ₀ cproc { store := σO, factory := ρ₀.factory } σ' σAO hpre hwf hcproc
      (fun label check hmem _ world => ?_) hout rfl hcallentry
      (invStoresExceptComm (InvStoresExceptHavocVars InvStoresExceptEmpty hhavoc)) hcallexit
    have hmem' : Event.assume ⟨ρ₀.factory, σO, label, check.expr,
          check.md.setCallSiteFileRange md⟩ ∈
        assumeEvents ρ₀.factory σO (Calls.checksAtCall md cproc.spec.postconditions) := by
      simp only [assumeEvents, Calls.assumeEvents, Calls.checksAtCall]
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hmem, rfl⟩, rfl⟩
    rcases hw _ (List.mem_append_right _ hmem') with h | ⟨hne, -⟩
    · exact .inl h
    · exact absurd hcontractPre.2.1 hne

/-- **A procedure call meets a Hoare triple built from its callee's contract**, over the
    callee's own preceding factory: `Procedure.call_of_contract_of_extends` at
    `F = p.factoryBeforeProcedure procName`.  The premises are described there. -/
theorem Procedure.call_of_contract (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) {tyArgs : Option (List Expression.Ty)}
    (callArgs : List (Imperative.CallArg Expression)) (md : Imperative.MetaData Expression)
    (Pre Post : Imperative.Env Expression → Prop)
    (hcontract : Procedure.contractTriple p params procName)
    (hframe : ∀ proc,
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Procedure.bodyFrameFrom params p.findProcByString? proc)
    (houtputs : ∀ proc,
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Procedure.bodyOutputsTyped (p.factoryBeforeProcedure procName)
        p.findProcByString? proc)
    (hentry : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Procedure.contractPre (p.factoryBeforeProcedure procName) proc
          { store := σAO, factory := ρ₀.factory } ∧
        if proc.body.isOpaque = Bool.true then True
        else match proc.body with
          | .structured bss _ =>
              BlockInitEnvWF params [Imperative.Stmt.block "" bss #[]]
                { store := σAO, factory := ρ₀.factory }
          | .cfg cfg _ =>
              CFGInitEnvWF params cfg
                { store := σAO, factory := ρ₀.factory }
          | .abstract => True)
    (haxioms : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Core.Specification.AxiomsBeforeProcedureDecl procName p
        { store := σAO, factory := ρ₀.factory })
    (hexit : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (ρ' : Imperative.Env Expression) (σ' σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Procedure.contractPost (p.factoryBeforeProcedure procName) proc ρ' →
      Procedure.outputAsPredicate proc ρ' →
      ρ'.factory = ρ₀.factory →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Procedure.storeFrame proc σAO ρ'.store →
      CallExit ρ₀.factory ρ₀.store proc callArgs ρ'.store σ' →
      Post { ρ₀ with store := σ' }) :
    Triple p.findProcByString? params Pre
      [Statement.call procName tyArgs callArgs md] Post
      (factory := p.factoryBeforeProcedure procName) :=
  Procedure.call_of_contract_of_extends p params procName callArgs md Pre Post hcontract
    (.refl _) hframe houtputs hentry haxioms hexit

/-! ### A call related to its contract, event by event

A call runs its callee's body.  When the body meets the callee's contract, the call's events are
related by `Trace.ImpliesReachabilityAndAssertValidityPerWorld` to the events of the call's
contract semantics (`EvalCmdExtContractE`), which havocs the outputs and assumes the
postconditions in place of the body.  Both begin with the call's precondition events; where their
assertions hold, and the body runs under their assumptions, so do the body's assertions and the
postcondition assertions where the body's assumptions hold; the postconditions the contract
assumes are among those the call assumes. -/

/-- **A call related to its contract.**  Suppose the callee named `procName` meets its
    `contractTriple`, read over the factory its preceding declarations extend from `base`, and
    its body writes only what its frame allows from the entries its gate
    admits (`hframe`).  Suppose also that at every entry the call builds, the `old` snapshots,
    the typing of the formals, the axioms before the callee and, at the call's runtime factory
    restricted to the callee's factory (`Lambda.ModeledFactory.restrictTo`), the gate of the
    body hold (`hentry`).  Then every run of a call to it, from a store of values at a runtime
    factory over a factory `F` extending the callee's preceding factory (`hext`), is matched by
    a run of the call's contract semantics (`EvalCmdExtContractE`) to the same store, and the
    call's events are related to that run's by
    `Trace.ImpliesReachabilityAndAssertValidityPerWorld` under `DenoteBasedInterp F`.  `F` may be
    the factory of a caller that sees functions declared after the callee.  Both runs begin with
    the call's precondition events; the call then emits its body's events and its postcondition
    events, the contract the assumptions of the postconditions, which are among the call's.
    Where the precondition assumptions hold, every precondition does, `free` ones included, so
    the callee's triple applies to the body run.  The `free` clauses need no premise. -/
theorem Procedure.contractStep_of_contract (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) {tyArgs : Option (List Expression.Ty)}
    (callArgs : List (Imperative.CallArg Expression)) (md : Imperative.MetaData Expression)
    {base : Lambda.Factory CoreLParams}
    (hcontract : Procedure.contractTriple p params procName base)
    (hframe : ∀ proc,
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Procedure.bodyFrameFrom params p.findProcByString? proc)
    {F : Lambda.Factory CoreLParams} (hext : (p.factoryBeforeProcedure procName base).Extends F)
    {fac : Expression.Factory} {σ σ' : CoreStore} {evs : Trace Expression}
    (hfac : fac.factory = F)
    (hval : WellFormedSemanticEvalVal (P := Expression) fac) (hσ : WellFormedStore σ fac)
    (hentry : ∀ (proc : Procedure) (σAO : CoreStore),
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry fac σ proc callArgs σAO →
      Procedure.oldInoutAsPredicate proc { store := σAO, factory := fac } ∧
        Procedure.inputAsPredicate proc { store := σAO, factory := fac } ∧
        Procedure.outputAsPredicate proc { store := σAO, factory := fac } ∧
        Procedure.Body.GateHolds params proc.body
          { store := σAO, factory := fac.restrictTo (p.factoryBeforeProcedure procName base) } ∧
        Core.Specification.AxiomsBeforeProcedureDecl procName p
          { store := σAO, factory := fac })
    (hstep : EvalCommandE p.findProcByString? fac σ
      (Imperative.CmdExt.call procName tyArgs callArgs md) σ' evs) :
    ∃ evs', EvalCmdExtContractE p.findProcByString? fac σ
        (Imperative.CmdExt.call procName tyArgs callArgs md) σ' evs' ∧
      Trace.ImpliesReachabilityAndAssertValidityPerWorld (DenoteBasedInterp F) evs evs' := by
  let Fn := p.factoryBeforeProcedure procName base
  let I := DenoteBasedInterp F
  let In := DenoteBasedInterp Fn
  obtain ⟨cproc₀, hcproc₀, hinsts⟩ := hcontract
  cases hstep with
  | @call_abstract_sem _ σO _ _ cproc _ _ _ _ σAO hcproc hab hcallentry hhavoc hcallexit =>
    exact ⟨_, .call_sem hcproc hcallentry hhavoc hcallexit,
      Trace.ImpliesReachabilityAndAssertValidityPerWorld.refl _⟩
  | @call_sem _ _ _ cproc _ _ σ_final bodyEvents _ _ σAO hcproc hno hcallentry hbodyE
      hcallexit =>
    obtain ⟨-, htriple⟩ : Procedure.contractChecksTyped cproc ∧ _ := by
      have hinst := hcproc
      simp only [Calls.typeInstantiatedCallee, hcproc₀, Option.bind_some] at hinst
      exact hinsts _ _ hinst
    obtain ⟨hold, hin, hout, hbodyWF, hax⟩ := hentry cproc σAO hcproc hcallentry
    -- The callee's body runs at the call's factory; restricted to the callee's factory `Fn`,
    -- the run is one its triple covers.
    let φ := Lambda.ModeledFactory.restrictTo Fn
    have hφ : FactoryMapPreservesSemantics (P := Expression) φ :=
      factoryMapPreservesSemantics_restrictTo Fn
    have hext' : Fn.Extends fac.factory := hfac ▸ hext
    have hfac' : (φ fac).factory = Fn := by
      show (fac.restrictTo Fn).factory = Fn
      rw [Lambda.ModeledFactory.restrictTo_of_extends hext']; rfl
    have hbodyE' := BigStepE.mapFactory hφ hbodyE
    have hframeRel := hframe cproc hcproc _ _ _ _ hbodyWF hbodyE'
    have hevs : ∀ ev ∈ bodyEvents, ev.condition.factory.factory = F := fun ev hev => by
      rw [BigStepE.events_factory hbodyE ev hev]; exact hfac
    -- A check over `Fn` at the restricted factory holds under `I` at the call's factory.
    have hcheck : ∀ σ₁ label check, Procedure.checkAsPredicate Fn ⟨σ₁, φ fac⟩ label check →
        ∀ w, I.holds w ⟨fac, σ₁, label, check.expr, check.md⟩ := fun σ₁ label check hc =>
      (Procedure.checkAsPredicate_restrictTo_iff hext hfac σ₁ label check).1 hc
    -- The callee's entry store holds only values.
    have hσAO : WellFormedStore σAO fac := by
      obtain ⟨ins, outs, hev, hrd, hfr⟩ := hcallentry
      obtain ⟨-, -, rfl⟩ := Imperative.Calls.callEntryStore_of_initCallFrame cproc ins outs _ hfr
      exact Imperative.Calls.wellFormedStore_callEntryStore cproc ins outs
        (evalExpressions_values hval hσ hev) (readValues_values hrd)
    -- The contract's precondition holds at the restricted entry where the call's precondition
    -- assumptions, of every precondition, `free` ones included, hold.
    have hpre : ∀ w, Trace.AssumptionsHold Expression I w
        (Calls.preconditionEvents fac σAO md cproc.spec.preconditions) →
        Procedure.contractPre Fn cproc { store := σAO, factory := φ fac } := by
      intro w hw
      refine ⟨fun label check hmem => ?_, hfac', hold, hin, hout,
        Core.CallEntry.domIn_entryScope hcallentry⟩
      refine (Procedure.checkAsPredicate_restrictTo_iff hext hfac σAO label check).2
        fun w' => ?_
      have h := hw _ (Calls.assume_mem_assertThenAssumeEvents (assumeMd := id) hmem)
      rw [denoteBasedInterp_holds_iff_of_factory hfac] at h
      exact (denoteBasedInterp_holds_iff_of_factory hfac w').2 h
    have hax' := Core.Specification.AxiomsBeforeProcedureDecl.mapFactory hφ hax
    -- What the callee's triple says of the restricted body run.
    have hbody : Procedure.contractPre Fn cproc { store := σAO, factory := φ fac } →
        Trace.AssertionsValid Expression In (bodyEvents.map (Event.mapFactory φ)) ∧
          (Trace.Reachable Expression In (bodyEvents.map (Event.mapFactory φ)) →
            Procedure.contractPost Fn cproc { store := σ_final, factory := φ fac }) := by
      intro hcpre
      cases hcbody : cproc.body with
      | structured cbss =>
        rw [hcbody] at hbodyE' htriple hbodyWF
        cases hbodyE' with
        | structured hrun =>
          rename_i ρ'
          have hρ'fac : ρ'.factory = φ fac := (Imperative.starE_preserves_factory hrun).symm
          have hrun' := Imperative.stmtRun_to_singletonE
            (EvalCommandE p.findProcByString?) hrun
          have htb := Strata.Logic.Hoare.TripleWith.run htriple
            { store := σAO, factory := φ fac } ρ' _ ⟨hcpre, hax'⟩
            hbodyWF (Or.inl hrun')
          refine ⟨htb.1, fun hr => ?_⟩
          have hpost := htb.2 hr
          obtain ⟨σ'', F''⟩ := ρ'
          simp only at hρ'fac
          subst hρ'fac
          exact hpost
      | cfg cfg =>
        rw [hcbody] at hbodyE' htriple hbodyWF
        cases hbodyE' with
        | cfg hrun =>
          rename_i ρ'
          have hρ'fac : ρ'.factory = φ fac := (StepCFGStarE.preserves_factory hrun).symm
          have htb := Strata.Logic.Hoare.TripleWith.run
            (htriple { store := σAO, factory := φ fac })
            { store := σAO, factory := φ fac } ρ' _ ⟨⟨hcpre, hax'⟩, rfl⟩
            hbodyWF (Or.inl hrun)
          refine ⟨htb.1, fun hr => ?_⟩
          have hpost := htb.2 hr
          obtain ⟨σ'', F''⟩ := ρ'
          simp only at hρ'fac
          subst hρ'fac
          exact hpost
      | abstract =>
        rw [hcbody] at hbodyE'
        cases hbodyE'
    -- The body's final store is a havoc of the outputs of the entry store.
    have hhavoc : HavocVars fac σAO (ProcedureHeader.outputParams (P := Expression) cproc.header)
        σ_final := by
      obtain ⟨-, outVals, hrd, -, -⟩ := hcallexit
      refine HavocVars.of_agree _ (fun y hy => ?_) fun x hx => ?_
      · have h := hframeRel [y] (by simpa [List.Disj, ProcedureHeader.outputParams] using hy)
          y y (by simp)
        exact h.symm
      · obtain ⟨v, hv, hvv⟩ := ReadValues.mem hrd hx
        have hk : x ∈ ListMap.keys cproc.header.outputs := hx
        obtain ⟨⟨_, ty⟩, hmem, rfl⟩ := List.mem_map.1 (ListMap.keys_eq_map_fst _ ▸ hk)
        obtain ⟨prev, hprev, hpt⟩ := hout _ ty hmem
        obtain ⟨v', hv', hvt⟩ :=
          Procedure.outputAsPredicate_of_run _ hσAO hout hbodyE _ ty hmem
        obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
        exact ⟨v', hv', prev, .forAll [] ty, hprev,
          Procedure.valueOfTy_of_valueHasType (hσAO _ _ hprev) hpt,
          Procedure.valueOfTy_of_valueHasType hvv hvt⟩
    refine ⟨_, .call_sem hcproc hcallentry hhavoc hcallexit,
      fun w => ⟨fun ht => ?_, fun hs _ => ?_⟩⟩
    · -- The precondition events are shared; under their assumptions the callee's triple gives
      -- the assertions of the body, and those of the postconditions where the body's
      -- assumptions hold.
      obtain ⟨hA, -⟩ := Trace.AssertionsHoldIn.append_iff.1 ht
      refine Trace.AssertionsHoldIn.append_iff.2 ⟨Trace.AssertionsHoldIn.append_iff.2
        ⟨hA, fun hassmA => ?_⟩, fun hassm => ?_⟩
      · exact (Trace.AssertionsValid_iff_assertionsHoldIn I _).1
          (assertionsValid_of_restrictTo hext hevs (hbody (hpre w hassmA)).1) w
      · have hAB := (Trace.AssumptionsHold_append I w _ _).1 hassm
        have hc := (hbody (hpre w hAB.1)).2 (reachable_restrictTo hext hevs ⟨w, hAB.2⟩)
        exact (Trace.AssertionsValid_iff_assertionsHoldIn I _).1
          (assertionsValid_postconditionEvents I fac σ_final md _
            fun label check hmem hattr => hcheck σ_final label check
              (hc label check hmem hattr)) w
    · -- Every assumption of the contract is one of the call's.
      intro c hc
      refine hs c ?_
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (List.mem_append_left _ hc)
      · exact List.mem_append_right _ (Calls.mem_postconditionEvents_of_mem_assumeEvents hc)

end Hoare

namespace HoareTotal

/-- **A procedure call meets a total-correctness Hoare triple built from its callee's
    contract.**

    The runs are those of `Hoare.Procedure.call_of_contract`, which takes the same
    `hcontract`, `hframe`, `houtputs`, `hentry`, `haxioms` and `hexit` premises, and which
    gives the validity of the assertions a call emits.  A call runs its callee's body to
    completion within one step, so the call then terminates with valid assertions as soon as it
    can execute.  The further premises make sure it can: `hcallee` that the call's type
    arguments instantiate the callee (`Calls.typeInstantiatedCallee`), and `hcallEntry` that
    the call has a callee entry store. For a callee that is not opaque (`Body.isOpaque`), the
    call runs its body: `hbodyRun` gives a finished run of the body from the entry store, and
    `hcallExit` a write-back from the final store of every such run.  The callee's other runs
    do not matter to the call's termination; a proof of `hbodyRun` may use the callee's
    `contractTripleTotal`, which gives a finished run when no `assume` of the body can fail.
    For an opaque callee, the call runs its contract (`EvalCmdExtE.call_abstract_sem`): the
    havoc of the outputs can keep their entry values, since each of them holds a value of its
    declared type at the entry store (`contractPre`, with the store values that `InitEnvWF`
    makes well formed), and `hcallExitOpaque` gives a write-back from that store. The
    postconditions are assumed, and an assumption does not block a run, so the call terminates
    without any premise on them. -/
theorem Procedure.call_of_contract (p : Core.Program) (params : InitEnvWFParams)
    (procName : String) {tyArgs : Option (List Expression.Ty)}
    (callArgs : List (Imperative.CallArg Expression)) (md : Imperative.MetaData Expression)
    (Pre Post : Imperative.Env Expression → Prop)
    (hcontract : Hoare.Procedure.contractTriple p params procName)
    (hcallee : ∃ proc, Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc)
    (hframe : ∀ proc,
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Hoare.Procedure.bodyFrameFrom params p.findProcByString? proc)
    (houtputs : ∀ proc,
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Hoare.Procedure.bodyOutputsTyped (p.factoryBeforeProcedure procName)
        p.findProcByString? proc)
    (hentry : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Hoare.Procedure.contractPre (p.factoryBeforeProcedure procName) proc
          { store := σAO, factory := ρ₀.factory } ∧
        if proc.body.isOpaque = Bool.true then True
        else match proc.body with
          | .structured bss _ =>
              BlockInitEnvWF params [Imperative.Stmt.block "" bss #[]]
                { store := σAO, factory := ρ₀.factory }
          | .cfg cfg _ =>
              CFGInitEnvWF params cfg
                { store := σAO, factory := ρ₀.factory }
          | .abstract => True)
    (haxioms : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Core.Specification.AxiomsBeforeProcedureDecl procName p
        { store := σAO, factory := ρ₀.factory })
    (hexit : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure)
        (ρ' : Imperative.Env Expression) (σ' σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      Hoare.Procedure.contractPost (p.factoryBeforeProcedure procName) proc ρ' →
      Hoare.Procedure.outputAsPredicate proc ρ' →
      ρ'.factory = ρ₀.factory →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      Hoare.Procedure.storeFrame proc σAO ρ'.store →
      CallExit ρ₀.factory ρ₀.store proc callArgs ρ'.store σ' →
      Post { ρ₀ with store := σ' })
    (hcallEntry : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      ∃ σAO, CallEntry ρ₀.factory ρ₀.store proc callArgs σAO)
    (hbodyRun : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure) (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      proc.body.isOpaque = Bool.false →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      ∃ σEnd bodyEvents,
        CoreBodyExecE p.findProcByString? proc.body ⟨σAO, ρ₀.factory⟩ σEnd bodyEvents)
    (hcallExit : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure) (σAO σEnd : CoreStore)
        (bodyEvents : Trace Expression),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      CoreBodyExecE p.findProcByString? proc.body ⟨σAO, ρ₀.factory⟩ σEnd bodyEvents →
      ∃ σ', CallExit ρ₀.factory ρ₀.store proc callArgs σEnd σ')
    (hcallExitOpaque : ∀ (ρ₀ : Imperative.Env Expression) (proc : Procedure) (σAO : CoreStore),
      Pre ρ₀ → InitEnvWF params (Statement.call procName tyArgs callArgs md) ρ₀ →
      Calls.typeInstantiatedCallee p.findProcByString? procName tyArgs = some proc →
      proc.body.isOpaque = Bool.true →
      CallEntry ρ₀.factory ρ₀.store proc callArgs σAO →
      ∃ σ', CallExit ρ₀.factory ρ₀.store proc callArgs σAO σ') :
    Triple p.findProcByString? params Pre
      [Statement.call procName tyArgs callArgs md] Post
      (factory := p.factoryBeforeProcedure procName) :=
  cmd (factory := p.factoryBeforeProcedure procName) p.findProcByString? params _ Pre Post
    (fun ρ₀ hpre hwf => by
      obtain ⟨cproc, hcproc⟩ := hcallee
      obtain ⟨σAO, hce⟩ := hcallEntry ρ₀ cproc hpre hwf hcproc
      cases ho : cproc.body.isOpaque
      · obtain ⟨σEnd, bodyEvents, hb⟩ := hbodyRun ρ₀ cproc σAO hpre hwf hcproc ho hce
        obtain ⟨σ', hcx⟩ := hcallExit ρ₀ cproc σAO σEnd bodyEvents hpre hwf hcproc hce hb
        exact ⟨σ', _, .call_sem hcproc ho hce hb hcx⟩
      · obtain ⟨σ', hcx⟩ := hcallExitOpaque ρ₀ cproc σAO hpre hwf hcproc ho hce
        obtain ⟨⟨-, -, -, -, hout, -⟩, -⟩ := hentry ρ₀ cproc σAO hpre hwf hcproc hce
        have htyped : ∀ x ∈ ProcedureHeader.outputParams (P := Expression) cproc.header,
            ∃ v ty, σAO x = some v ∧ HasVal.valueOfTy ρ₀.factory v ty := by
          obtain ⟨ins, outs, hev, hrd, hfr⟩ := hce
          obtain ⟨-, -, rfl⟩ := Imperative.Calls.callEntryStore_of_initCallFrame cproc ins outs _ hfr
          have hws := Imperative.Calls.wellFormedStore_callEntryStore (f := ρ₀.factory) cproc ins
            outs (evalExpressions_values hwf.val hwf.storeWellDefined hev) (readValues_values hrd)
          intro x hx
          have hk : x ∈ ListMap.keys cproc.header.outputs := hx
          obtain ⟨⟨_, ty⟩, hmem, rfl⟩ := List.mem_map.1 (ListMap.keys_eq_map_fst _ ▸ hk)
          obtain ⟨v, hv, hvt⟩ := hout _ ty hmem
          exact ⟨v, .forAll [] ty, hv, hws _ v hv, by
            simp only [Hoare.Procedure.valueHasType] at hvt
            simp [hvt, Lambda.LTy.toMonoType?]⟩
        exact ⟨σ', _, .call_abstract_sem hcproc ho hce (HavocVarsId htyped) hcx⟩)
    (Hoare.Procedure.call_of_contract p params procName callArgs md Pre Post hcontract hframe
      houtputs hentry haxioms hexit)

end HoareTotal

end Core.Logic

end -- public section
