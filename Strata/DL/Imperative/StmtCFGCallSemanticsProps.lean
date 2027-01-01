/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.StmtCFGCallSemantics
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps

/-! # Properties of the call-aware command semantics

`EvalCmdViewE` is mutually inductive with `BigStepViewE` and `EvalCmdStepE`, which nest through
traced closures of `StepStmtE` and of `StepCFGGeneric` over `Env P × G`. Its generated recursor
therefore has seven motives and ordinary `induction` cannot use it directly.
`EvalCmdViewE.induct` exposes a
single command motive; in its call cases the induction hypothesis covers the callee run
(`BodyRunE`). The kind of a `CmdExt` command under `Calls.CmdExt.sem` determines it
(`Calls.CmdExt.sem_kind_base`, `Calls.CmdExt.sem_kind_call`, `Calls.CmdExt.sem_kind_ne_ext`).

`EvalCmdExtE.induct` is the same principle for `EvalCmdExtE`. In its call case, the
induction hypothesis re-states the callee run over the command relation
"`EvalCmdExtE` and the motive holds", for either a structured or CFG body.
`evalCmdExtE_cmd_iff` characterizes evaluation of an embedded base command as
exactly `EvalCmdE`, with no call event behavior, so the `EvalCmdE.*_inv` inversions of
`CmdSemanticsProps` apply to it. `EvalCmdExtE.assumeRun_inv`, `EvalCmdExtE.assertRun_inv` and
`EvalCmdExtE.checkRun_inv` invert completed runs of an `assume`, `assert` or `check` statement.
`EvalCmdExtE.call_iff_contract`: a call to an opaque callee runs exactly as the contract call
semantics `EvalCmdExtContractE`.
`Calls.defaultAssertEvents_label_metadata`: the assertion
events emitted for a list of clauses carry the labels and metadata of its non-free clauses,
whatever the factory and store. `Calls.mem_assertThenAssumeEvents`: an event of a call's
precondition or postcondition events is a clause's assertion or assumption.

A command step and a body run at `f`, calls included, are a step and a run at `φ f` for a
factory map `φ` that preserves the semantics (`EvalCmdExtE.mapFactory`, `BigStepE.mapFactory`),
and emit only events captured under the factory they run with (`EvalCmdExtE.events_factory`,
`BigStepE.events_factory`).

`Calls.gStepRun_unit` and `Calls.stepCFGGRun_unit`: at `G := Unit`, a structured or CFG run that
records its steps is a run of the plain relations.

An invariant `I` of the global value that every extension step keeps, to its end or to the
callee it calls, holds after every command (`EvalCmdViewE.globInv`), every callee body run
(`BodyRunE.globInv`), every recorded structured run (`Calls.GChain.globInv`,
`Calls.gStepRun_globInv`) and every CFG run over `Env P × G` (`StepCFGGE.globInv`,
`StepCFGGE.star_globInv`). -/

namespace Imperative

public section

section ViewInduct

variable {P : PureExpr}
  [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [HasBool P] [HasBoolOps P] [HasFvar P] [HasFvars P] {CmdT : Type} {G : Type}

/-- A run of the body `b` from `ρ` and the global value `γ` over the command relation `E` to the
    final store `σFinal` and global value `γ'`, as the two rules of `BigStepViewE` give it: the
    shape the induction principle `EvalCmdViewE.induct` uses for a callee body. -/
@[expose] def BodyRunE
    (E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop)
    (b : Body P CmdT) (ρ : Env P) (γ : G) (σFinal : SemanticStore P) (γ' : G)
    (evs : Trace P) : Prop :=
  (∃ ss ρ' opq steps, b = .structured ss opq ∧ ρ'.store = σFinal ∧
    StepStmtStarE P (Calls.GStepRel E) (.stmt (Stmt.block "" ss #[]) ρ) steps (.terminal ρ') ∧
    Calls.GChain γ steps γ' evs) ∨
  (∃ g ρ' opq, b = .cfg g opq ∧ projectStore ρ.store ρ'.store = σFinal ∧
    ReflTransTrace (StepCFGGE P E) (.atBlock g g.entry ρ, γ) evs (.terminal ρ', γ'))

/-- Induction on `EvalCmdViewE` with a single motive. In the `call_sem` and `ext_call_sem` cases
    the induction hypothesis covers every command step of the callee run (`BodyRunE`), including
    commands inside nested calls. The `call_contract_sem` and `ext_call_contract_sem` cases, calls
    to an opaque callee, have no callee run. -/
theorem EvalCmdViewE.induct
    {S : Calls.CmdSem P CmdT Hdr G} {π : String → Option (Procedure P CmdT Hdr)}
    {motive : ∀ fac σ γ c σ' γ' evs, EvalCmdViewE S π fac σ γ c σ' γ' evs → Prop}
    {fac : P.Factory} {σ : SemanticStore P} {γ : G} {c : CmdT} {σ' : SemanticStore P} {γ' : G}
    {evs : Trace P}
    (h : EvalCmdViewE S π fac σ γ c σ' γ' evs)
    (base_sem : ∀ {fac σ γ c b σ' emitted} (hk : S.kind c = .base b)
      (h : EvalCmdE (P := P) fac σ b σ' emitted),
      motive fac σ γ c σ' γ emitted (.base_sem hk h))
    (call_sem : ∀ {σ γ c n inst p₀ p callArgs σ' σFinal γ' bodyEvents md fac σAO}
      (hk : S.kind c = .call n callArgs md inst) (hπ : π n = .some p₀) (hinst : inst p₀ = .some p)
      (hno : p.body.isOpaque = false)
      (hentry : Calls.CallEntry fac σ p callArgs σAO)
      (hbody : BigStepViewE S π p.body ⟨σAO, fac⟩ γ σFinal γ' bodyEvents)
      (hexit : Calls.CallExit fac σ p callArgs σFinal σ'),
      BodyRunE (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h) p.body
        ⟨σAO, fac⟩ γ σFinal γ' bodyEvents →
      motive fac σ γ c σ' γ'
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          bodyEvents ++
          Calls.postconditionEvents fac σFinal md p.spec.postconditions)
        (.call_sem hk hπ hinst hno hentry hbody hexit))
    (call_contract_sem : ∀ {σ γ σO c n inst p₀ p callArgs σ' md fac σAO}
      (hk : S.kind c = .call n callArgs md inst) (hπ : π n = .some p₀) (hinst : inst p₀ = .some p)
      (ho : p.body.isOpaque = true)
      (hentry : Calls.CallEntry fac σ p callArgs σAO)
      (hhavoc : Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
      (hexit : Calls.CallExit fac σ p callArgs σO σ'),
      motive fac σ γ c σ' γ
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions))
        (.call_contract_sem hk hπ hinst ho hentry hhavoc hexit))
    (ext_sem : ∀ {fac σ γ c σ' γ' emitted} (hk : S.kind c = .ext)
      (h : S.ExtE fac σ γ c (.done σ' γ') emitted),
      motive fac σ γ c σ' γ' emitted (.ext_sem hk h))
    (ext_call_sem : ∀ {σ γ σ₁ γ₁ c n inst p₀ p callArgs σ' σFinal γ' extEvents bodyEvents md fac
        σAO}
      (hk : S.kind c = .ext) (hx : S.ExtE fac σ γ c (.call σ₁ γ₁ n callArgs md inst) extEvents)
      (hπ : π n = .some p₀) (hinst : inst p₀ = .some p) (hno : p.body.isOpaque = false)
      (hentry : Calls.CallEntry fac σ₁ p callArgs σAO)
      (hbody : BigStepViewE S π p.body ⟨σAO, fac⟩ γ₁ σFinal γ' bodyEvents)
      (hexit : Calls.CallExit fac σ₁ p callArgs σFinal σ'),
      BodyRunE (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h) p.body
        ⟨σAO, fac⟩ γ₁ σFinal γ' bodyEvents →
      motive fac σ γ c σ' γ'
        (extEvents ++
          Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          bodyEvents ++
          Calls.postconditionEvents fac σFinal md p.spec.postconditions)
        (.ext_call_sem hk hx hπ hinst hno hentry hbody hexit))
    (ext_call_contract_sem : ∀ {σ γ σ₁ γ₁ σO c n inst p₀ p callArgs σ' extEvents md fac σAO}
      (hk : S.kind c = .ext) (hx : S.ExtE fac σ γ c (.call σ₁ γ₁ n callArgs md inst) extEvents)
      (hπ : π n = .some p₀) (hinst : inst p₀ = .some p) (ho : p.body.isOpaque = true)
      (hentry : Calls.CallEntry fac σ₁ p callArgs σAO)
      (hhavoc : Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
      (hexit : Calls.CallExit fac σ₁ p callArgs σO σ'),
      motive fac σ γ c σ' γ₁
        (extEvents ++
          Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions))
        (.ext_call_contract_sem hk hx hπ hinst ho hentry hhavoc hexit)) :
    motive fac σ γ c σ' γ' evs h :=
  EvalCmdViewE.rec (motive_2 := motive)
    (motive_1 := fun b ρ γ σFinal γ' evs _ =>
      BodyRunE (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h) b ρ γ σFinal γ' evs)
    (motive_3 := fun f σ c σ' steps _ =>
      Calls.GStepRel (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h) f σ c σ' steps)
    (motive_4 := fun c steps c' _ =>
      StepStmtStarE P
        (Calls.GStepRel (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h)) c steps c')
    (motive_5 := fun c evs c' _ =>
      ReflTransTrace
        (StepCFGGE P (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h)) c evs c')
    (motive_6 := fun c steps c' _ =>
      StepStmtE P
        (Calls.GStepRel (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h)) c steps c')
    (motive_7 := fun c evs c' _ =>
      StepCFGGE P (fun fac σ γ c σ' γ' evs => ∃ h, motive fac σ γ c σ' γ' evs h) c evs c')
    (fun _ hc ih => .inl ⟨_, _, _, _, rfl, rfl, ih, hc⟩)
    (fun _ ih => .inr ⟨_, _, _, rfl, rfl, ih⟩)
    base_sem call_sem call_contract_sem ext_sem ext_call_sem ext_call_contract_sem
    (fun h ih => ⟨_, _, _, rfl, h, ih⟩)
    (fun _ => .refl _)
    (fun _ _ _ _ _ _ _ ihStep ihRest => .step _ _ _ _ _ ihStep ihRest)
    (fun _ => .refl _)
    (fun _ _ _ _ _ _ _ ihStep ihRest => .step _ _ _ _ _ ihStep ihRest)
    (fun _ ih => .step_cmd ih)
    .step_block
    (fun h => .step_ite_true h)
    (fun h => .step_ite_false h)
    .step_ite_nondet_true
    .step_ite_nondet_false
    (fun h => .step_loop_enter h)
    (fun h => .step_loop_exit h)
    .step_loop_nondet_enter
    .step_loop_nondet_exit
    .step_exit
    .step_stmts_nil
    .step_stmts_cons
    (fun _ ih => .step_seq_inner ih)
    .step_seq_done
    .step_seq_exit
    (fun _ ih => .step_block_body ih)
    .step_block_done
    (fun h => .step_block_exit_match h)
    (fun h => .step_block_exit_mismatch h)
    (fun h => .fetch h)
    (fun h ih => .step_cmd ⟨h, ih⟩)
    (fun h => .goto_true h)
    (fun h => .goto_false h)
    .nondet_true
    .nondet_false
    .finish
    h

omit [DecidableEq P.Ident] [HasOldIdent P] [DecidableEq Hdr] [Inhabited Hdr]
  [ProcedureHeader P Hdr] [HasBoolOps P] [HasFvar P] [HasFvars P] in
/-- With no global state, a structured run over recorded steps threading `()` is a run over the
    command relation at `()` with the threaded events. -/
theorem Calls.gStepRun_unit
    {E : P.Factory → SemanticStore P → Unit → CmdT → SemanticStore P → Unit → Trace P → Prop}
    {c c' : Config P CmdT} {steps : List (Unit × Trace P × Unit)} {evs : Trace P}
    (h : StepStmtStarE P (Calls.GStepRel E) c steps c') (hc : Calls.GChain () steps () evs) :
    StepStmtStarE P (fun f σ c σ' evs => E f σ () c σ' () evs) c evs c' := by
  obtain ⟨evs', h', hc'⟩ := Calls.reflTransTrace_sim (fun steps evs => Calls.GChain () steps () evs)
    (Calls.GChain.nil _) (fun _ _ _ _ h₁ h₂ => h₁.append h₂)
    (fun _ _ _ hs => Calls.stepStmtE_sim (E' := fun f σ c σ' evs => E f σ () c σ' () evs)
      (fun steps evs => Calls.GChain () steps () evs) (Calls.GChain.nil _)
      (fun _ _ _ _ _ ⟨_, evs, _, hst, hE⟩ => ⟨evs, hE, hst ▸ Calls.GChain.single _ _ _⟩) hs) h
  obtain ⟨rfl, -⟩ := hc.unique hc'
  exact h'

omit [DecidableEq P.Ident] [HasOldIdent P] [DecidableEq Hdr] [Inhabited Hdr]
  [ProcedureHeader P Hdr] [HasFvar P] in
/-- With no global state, a CFG run over the state `Env P × Unit` is a `StepCFGE` run over the
    command relation at `()`. -/
theorem Calls.stepCFGGRun_unit [HasVal P]
    {E : P.Factory → SemanticStore P → Unit → CmdT → SemanticStore P → Unit → Trace P → Prop}
    {a b : CFGConfig String CmdT P × Unit} {evs : Trace P}
    (h : ReflTransTrace (StepCFGGE P E) a evs b) :
    StepCFGStarE P (fun f σ c σ' evs => E f σ () c σ' () evs) a.1 evs b.1 := by
  refine Calls.reflTransTrace_map (r := StepCFGGE P E) Prod.fst (fun _ _ _ hs => ?_) h
  cases hs with
  | fetch h => exact .fetch h
  | step_cmd h => exact .step_cmd h
  | goto_true h => exact .goto_true h
  | goto_false h => exact .goto_false h
  | nondet_true => exact .nondet_true
  | nondet_false => exact .nondet_false
  | finish => exact .finish

end ViewInduct

variable {P : PureExpr}
  [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  [HasBool P] [HasBoolOps P] [HasFvar P] [HasFvars P]

/-- Induction on `EvalCmdExtE` with a single motive. In the `call_sem` case the
induction hypothesis covers every command step of a structured or CFG callee run,
including commands inside nested calls. The `call_abstract_sem` case, a call to an abstract
callee, has no callee run. -/
theorem EvalCmdExtE.induct
    {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {motive : ∀ fac σ c σ' evs, EvalCmdExtE π fac σ c σ' evs → Prop}
    {fac : P.Factory} {σ : SemanticStore P} {c : CmdExt P} {σ' : SemanticStore P}
    {evs : Trace P}
    (h : EvalCmdExtE π fac σ c σ' evs)
    (cmd_sem : ∀ {fac σ c σ' emitted} (h : EvalCmdE (P := P) fac σ c σ' emitted),
      motive fac σ (.cmd c) σ' emitted (.cmd_sem h))
    (call_sem : ∀ {σ n tyArgs p callArgs σ' σFinal bodyEvents md fac σAO}
      (hπ : Calls.typeInstantiatedCallee π n tyArgs = .some p) (hno : p.body.isOpaque = false)
      (hentry : Calls.CallEntry fac σ p callArgs σAO)
      (hbody : BigStepE π p.body ⟨σAO, fac⟩ σFinal bodyEvents)
      (hexit : Calls.CallExit fac σ p callArgs σFinal σ'),
      ((∃ ss ρ' opq, p.body = .structured ss opq ∧ ρ'.store = σFinal ∧
        StepStmtStarE P (fun fac σ c σ' evs => ∃ h, motive fac σ c σ' evs h)
          (.stmt (Stmt.block "" ss #[]) ⟨σAO, fac⟩) bodyEvents (.terminal ρ')) ∨
       (∃ g ρ' opq, p.body = .cfg g opq ∧ projectStore σAO ρ'.store = σFinal ∧
        StepCFGStarE P (fun fac σ c σ' evs => ∃ h, motive fac σ c σ' evs h)
          (.atBlock g g.entry ⟨σAO, fac⟩) bodyEvents (.terminal ρ'))) →
      motive fac σ (.call n tyArgs callArgs md) σ'
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          bodyEvents ++
          Calls.postconditionEvents fac σFinal md p.spec.postconditions)
        (.call_sem hπ hno hentry hbody hexit))
    (call_abstract_sem : ∀ {σ σO n tyArgs p callArgs σ' md fac σAO}
      (hπ : Calls.typeInstantiatedCallee π n tyArgs = .some p) (hb : p.body.isOpaque = true)
      (hentry : Calls.CallEntry fac σ p callArgs σAO)
      (hhavoc : Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
      (hexit : Calls.CallExit fac σ p callArgs σO σ'),
      motive fac σ (.call n tyArgs callArgs md) σ'
        (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
          Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions))
        (.call_abstract_sem hπ hb hentry hhavoc hexit)) :
    motive fac σ c σ' evs h :=
  EvalCmdViewE.induct (motive := fun fac σ _ c σ' _ evs h => motive fac σ c σ' evs h) h
    (fun hk h => by
      obtain rfl := Calls.CmdExt.sem_kind_base hk
      exact cmd_sem h)
    (fun hk hπ hinst hno hentry hbody hexit ih => by
      obtain ⟨tyArgs, rfl, hcallee⟩ := Calls.CmdExt.sem_kind_call_callee hk hπ hinst
      refine call_sem hcallee hno hentry hbody hexit ?_
      rcases ih with ⟨ss, ρ', opq, steps, hb, hs, R, hc⟩ | ⟨g, ρ', opq, hb, hs, R⟩
      · exact .inl ⟨ss, ρ', opq, hb, hs, Calls.gStepRun_unit R hc⟩
      · exact .inr ⟨g, ρ', opq, hb, hs, Calls.stepCFGGRun_unit R⟩)
    (fun hk hπ hinst ho hentry hhavoc hexit => by
      obtain ⟨tyArgs, rfl, hcallee⟩ := Calls.CmdExt.sem_kind_call_callee hk hπ hinst
      exact call_abstract_sem hcallee ho hentry hhavoc hexit)
    (fun hk => absurd hk (Calls.CmdExt.sem_kind_ne_ext _))
    (fun hk => absurd hk (Calls.CmdExt.sem_kind_ne_ext _))
    (fun hk => absurd hk (Calls.CmdExt.sem_kind_ne_ext _))

/-- `EvalCmdExtE π` on an embedded base command is exactly `EvalCmdE`: a call's
    rule can never fire on a `CmdExt.cmd`, so no event is added or dropped. -/
theorem evalCmdExtE_cmd_iff
    {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {fac : P.Factory} {σ σ' : SemanticStore P} {c : Cmd P} {tr : Trace P} :
    EvalCmdExtE π fac σ (CmdExt.cmd c) σ' tr ↔
    EvalCmdE (P := P) fac σ c σ' tr := by
  constructor
  · intro h; cases h with | cmd_sem hb => exact hb
  · intro h; exact EvalCmdExtE.cmd_sem h

/-- A run of an `assume` statement that terminates or exits emits the assumption captured at
its entry environment and ends in that environment. -/
theorem EvalCmdExtE.assumeRun_inv
    {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {l : String} {e : P.Expr} {md : MetaData P} {ρ ρ' : Env P} {tr : Trace P}
    (h : StepStmtStarE P (EvalCmdExtE π) (.stmt (.cmd (.cmd (.assume l e md))) ρ) tr
        (.terminal ρ') ∨
      ∃ lbl, StepStmtStarE P (EvalCmdExtE π) (.stmt (.cmd (.cmd (.assume l e md))) ρ) tr
        (.exiting lbl ρ')) :
    tr = [.assume ⟨ρ.factory, ρ.store, l, e, md⟩] ∧ ρ' = ρ := by
  obtain ⟨hcmd, hρ'⟩ := cmdRun_invE h
  obtain ⟨hσ, rfl⟩ := EvalCmdE.assume_inv (evalCmdExtE_cmd_iff.mp hcmd)
  exact ⟨rfl, by rw [hρ', hσ]⟩

/-- A run of an `assert` statement that terminates or exits emits the check, then the
assumption, of the condition captured at its entry environment and ends in that environment. -/
theorem EvalCmdExtE.assertRun_inv
    {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {l : String} {e : P.Expr} {md : MetaData P} {ρ ρ' : Env P} {tr : Trace P}
    (h : StepStmtStarE P (EvalCmdExtE π) (.stmt (.cmd (.cmd (.assert l e md))) ρ) tr
        (.terminal ρ') ∨
      ∃ lbl, StepStmtStarE P (EvalCmdExtE π) (.stmt (.cmd (.cmd (.assert l e md))) ρ) tr
        (.exiting lbl ρ')) :
    tr = [.check ⟨ρ.factory, ρ.store, l, e, md⟩, .assume ⟨ρ.factory, ρ.store, l, e, md⟩] ∧
      ρ' = ρ := by
  obtain ⟨hcmd, hρ'⟩ := cmdRun_invE h
  obtain ⟨hσ, rfl⟩ := EvalCmdE.assert_inv (evalCmdExtE_cmd_iff.mp hcmd)
  exact ⟨rfl, by rw [hρ', hσ]⟩

/-- A run of a `check` statement that terminates or exits emits the check of the condition
captured at its entry environment, and ends in that environment. -/
theorem EvalCmdExtE.checkRun_inv
    {π : String → Option (Procedure P (CmdExt P) Hdr)}
    {l : String} {e : P.Expr} {md : MetaData P} {ρ ρ' : Env P} {tr : Trace P}
    (h : StepStmtStarE P (EvalCmdExtE π) (.stmt (.cmd (.cmd (.check l e md))) ρ) tr
        (.terminal ρ') ∨
      ∃ lbl, StepStmtStarE P (EvalCmdExtE π) (.stmt (.cmd (.cmd (.check l e md))) ρ) tr
        (.exiting lbl ρ')) :
    tr = [.check ⟨ρ.factory, ρ.store, l, e, md⟩] ∧ ρ' = ρ := by
  obtain ⟨hcmd, hρ'⟩ := cmdRun_invE h
  obtain ⟨hσ, rfl⟩ := EvalCmdE.check_inv (evalCmdExtE_cmd_iff.mp hcmd)
  exact ⟨rfl, by rw [hρ', hσ]⟩

/-- A call to an opaque callee (`Body.isOpaque`) has exactly the runs of the contract call
semantics: `EvalCmdExtE.call_abstract_sem` and `EvalCmdExtContractE.call_sem` relate the same
stores by the same events. -/
theorem EvalCmdExtE.call_iff_contract
    {π : String → Option (Procedure P (CmdExt P) Hdr)} {fac : P.Factory}
    {σ σ' : SemanticStore P} {n : String} {tyArgs : Option (List P.Ty)}
    {callArgs : List (CallArg P)} {md : MetaData P} {evs : Trace P}
    {p : Procedure P (CmdExt P) Hdr} (hπ : Calls.typeInstantiatedCallee π n tyArgs = some p)
    (ho : p.body.isOpaque = true) :
    EvalCmdExtE π fac σ (.call n tyArgs callArgs md) σ' evs ↔
      EvalCmdExtContractE π fac σ (.call n tyArgs callArgs md) σ' evs := by
  constructor
  · intro h
    cases h with
    | call_sem hπ' hno =>
      cases hπ.symm.trans hπ'
      exact nomatch ho.symm.trans hno
    | call_abstract_sem hπ' _ he hh hx => exact .call_sem hπ' he hh hx
  · intro h
    cases h with
    | call_sem hπ' he hh hx =>
      cases hπ.symm.trans hπ'
      exact .call_abstract_sem hπ' ho he hh hx

end

/-! ## Clauses checked at a call site -/

namespace Calls

public section

variable {P : PureExpr} [DecidableEq P.Ident]

omit [DecidableEq P.Ident] in
/-- The check events `defaultAssertEvents fac σ checks` emits carry, in order, the labels
    and metadata of the non-free clauses of `checks`, whatever the factory and store. -/
theorem defaultAssertEvents_label_metadata (fac : P.Factory) (σ : SemanticStore P)
    (checks : ListMap String (Check P)) :
    (defaultAssertEvents fac σ checks).filterMap (fun
      | .check a => some (a.label, a.metadata)
      | _ => none) =
      checks.toList.filterMap (fun (label, check) =>
        if check.attr = .Default then some (label, check.md) else none) := by
  unfold defaultAssertEvents
  induction checks.toList with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨l, c⟩ := hd
    by_cases h : c.attr = .Default <;> simp [h, ih]

omit [DecidableEq P.Ident] in
/-- An event of `assertThenAssumeEvents fac σ assertMd assumeMd checks` comes from a clause of
    `checks`: it is the clause's check, with metadata `assertMd check.md`, for a non-free
    clause, or its assumption, with metadata `assumeMd check.md`. -/
theorem mem_assertThenAssumeEvents {fac : P.Factory} {σ : SemanticStore P}
    {assertMd assumeMd : MetaData P → MetaData P} {checks : ListMap String (Check P)}
    {e : Event P} (h : e ∈ assertThenAssumeEvents fac σ assertMd assumeMd checks) :
    ∃ label check, (label, check) ∈ checks.toList ∧
      ((check.attr = .Default ∧
          e = .check
            { factory := fac, store := σ, label := label, expr := check.expr,
              metadata := assertMd check.md }) ∨
        e = .assume
          { factory := fac, store := σ, label := label, expr := check.expr,
            metadata := assumeMd check.md }) := by
  obtain ⟨⟨label, check⟩, hmem, he⟩ := List.mem_flatMap.mp h
  refine ⟨label, check, hmem, ?_⟩
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with he | he
  · split at he
    · exact .inl ⟨‹_›, List.mem_singleton.mp he⟩
    · cases he
  · exact .inr he

omit [DecidableEq P.Ident] in
/-- The assumption of each clause of `checks`, with metadata `assumeMd check.md`, is an event of
    `assertThenAssumeEvents fac σ assertMd assumeMd checks`. -/
theorem assume_mem_assertThenAssumeEvents {fac : P.Factory} {σ : SemanticStore P}
    {assertMd assumeMd : MetaData P → MetaData P} {checks : ListMap String (Check P)}
    {label : String} {check : Check P} (h : (label, check) ∈ checks.toList) :
    Event.assume
        { factory := fac, store := σ, label := label, expr := check.expr,
          metadata := assumeMd check.md } ∈
      assertThenAssumeEvents fac σ assertMd assumeMd checks :=
  List.mem_flatMap.2 ⟨(label, check), h, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩

/-- The assumptions of the postconditions at the call site, which a contract call makes, are
    events of the call's postcondition events. -/
theorem mem_postconditionEvents_of_mem_assumeEvents {fac : P.Factory} {σ : SemanticStore P}
    {callMd : MetaData P} {post : ListMap String (Check P)} {e : Event P}
    (h : e ∈ assumeEvents fac σ (checksAtCall callMd post)) :
    e ∈ postconditionEvents fac σ callMd post := by
  simp only [assumeEvents, checksAtCall, ListMap.toList, List.mem_map] at h
  obtain ⟨_, hmem', rfl⟩ := h
  obtain ⟨⟨label, check⟩, hmem, rfl⟩ := List.mem_map.1 hmem'
  exact assume_mem_assertThenAssumeEvents (checks := post) hmem

/-- The assumptions a contract call makes are its callee's postconditions, in order, at the
    call site. -/
theorem assumeEvents_checksAtCall (fac : P.Factory) (σ : SemanticStore P) (md : MetaData P)
    (posts : ListMap String (Check P)) :
    assumeEvents fac σ (checksAtCall md posts) =
      posts.toList.map fun lc =>
        .assume ⟨fac, σ, lc.1, lc.2.expr, lc.2.md.setCallSiteFileRange md⟩ := by
  unfold assumeEvents checksAtCall
  induction posts.toList with
  | nil => rfl
  | cons lc rest ih => exact congrArg (_ :: ·) ih

/-- Saving `old` copies of some variables leaves every slot that is not named like such a copy
    unchanged. -/
theorem withOldSnapshots_eq [HasOldIdent P] {snap : List P.Ident} {σ : SemanticStore P}
    {z : P.Ident} (h : ∀ g ∈ snap, HasOldIdent.mkOld g ≠ z) :
    withOldSnapshots snap σ z = σ z := by
  unfold withOldSnapshots
  have hnone : snap.find? (fun g => HasOldIdent.mkOld g == z) = none := by
    rw [List.find?_eq_none]
    intro g hg hb
    exact h g hg (beq_iff_eq.mp hb)
  rw [hnone]

end

end Calls

/-! ## Replacing the factory of a run -/

namespace Calls

public section

variable {P : PureExpr} {φ : P.Factory → P.Factory}

/-- A havoc at `f` is a havoc at `φ f`. -/
theorem HavocVars.mapFactory [HasBool P] (hφ : FactoryMapPreservesSemantics φ) {f : P.Factory}
    {σ σ' : SemanticStore P} {xs : List P.Ident} (h : HavocVars f σ xs σ') :
    HavocVars (φ f) σ xs σ' := by
  induction h with
  | update_none => exact .update_none
  | update_some hu ht _ ih => exact .update_some hu (hφ.valueOfStoredTy ht) ih

/-- The assertions and assumptions of contract clauses captured at `f`, with their factory
    replaced by `φ f`, are those captured at `φ f`. -/
theorem assertThenAssumeEvents_mapFactory (f : P.Factory) (σ : SemanticStore P)
    (assertMd assumeMd : MetaData P → MetaData P) (checks : ListMap String (Check P)) :
    (assertThenAssumeEvents f σ assertMd assumeMd checks).map (Event.mapFactory φ) =
      assertThenAssumeEvents (φ f) σ assertMd assumeMd checks := by
  unfold assertThenAssumeEvents
  induction checks.toList with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨l, c⟩ := hd
    by_cases h : c.attr = .Default <;>
      simp [h, ih, Event.mapFactory, EventArg.mapFactory]

/-- The assumptions captured at `f`, with their factory replaced by `φ f`, are those captured at
    `φ f`. -/
theorem assumeEvents_mapFactory (f : P.Factory) (σ : SemanticStore P)
    (checks : ListMap String (Check P)) :
    (assumeEvents f σ checks).map (Event.mapFactory φ) = assumeEvents (φ f) σ checks := by
  simp [assumeEvents, Event.mapFactory, EventArg.mapFactory]

variable [HasBool P] [HasFvar P] [HasFvars P] [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]

/-- The entry into a callee at `f` is an entry at `φ f`. -/
theorem CallEntry.mapFactory (hφ : FactoryMapPreservesSemantics φ) {f : P.Factory}
    {σ : SemanticStore P} {C : Type} {p : Procedure P C Hdr} {args : List (CallArg P)}
    {σAO : SemanticStore P} (h : CallEntry f σ p args σAO) : CallEntry (φ f) σ p args σAO :=
  let ⟨ins, outs, he, hr, hi⟩ := h
  ⟨ins, outs, he.mapFactory hφ, hr.mapFactory hφ, hi⟩

omit [HasFvar P] [HasFvars P] [DecidableEq P.Ident] [HasOldIdent P] in
/-- The exit from a callee at `f` is an exit at `φ f`. -/
theorem CallExit.mapFactory (hφ : FactoryMapPreservesSemantics φ) {f : P.Factory}
    {σ : SemanticStore P} {C : Type} {p : Procedure P C Hdr} {args : List (CallArg P)}
    {σEnd σ' : SemanticStore P} (h : CallExit f σ p args σEnd σ') :
    CallExit (φ f) σ p args σEnd σ' :=
  let ⟨hnd, vs, hr, hu, hrel⟩ := h
  ⟨hnd, vs, hr.mapFactory hφ, hu, hrel.imp fun _ _ h => hφ.valueOfStoredTy h⟩

end

end Calls

public section

section MapFactory

variable {P : PureExpr}
  [DecidableEq P.Ident] [HasOldIdent P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  [HasBoolOps P] [HasFvar P] [HasFvars P]
  {π : String → Option (Procedure P (CmdExt P) Hdr)}

/-- **A command step at `f` is a step at `φ f`**, calls included, emitting its events captured
    under `φ f`: a callee body runs at the factory of the call. -/
theorem EvalCmdExtE.mapFactory {φ : P.Factory → P.Factory}
    (hφ : FactoryMapPreservesSemantics φ) {f : P.Factory} {σ σ' : SemanticStore P}
    {c : CmdExt P} {evs : Trace P} (h : EvalCmdExtE π f σ c σ' evs) :
    EvalCmdExtE π (φ f) σ c σ' (evs.map (Event.mapFactory φ)) := by
  induction h using EvalCmdExtE.induct with
  | cmd_sem h => exact .cmd_sem (h.mapFactory hφ)
  | @call_sem σ n tyArgs p callArgs σ' σFinal bodyEvents md fac σAO hπ hno hentry _ hexit ih =>
    have hbody : BigStepE π p.body ⟨σAO, φ fac⟩ σFinal (bodyEvents.map (Event.mapFactory φ)) := by
      rcases ih with ⟨ss, ρ', opq, hb, rfl, hrun⟩ | ⟨g, ρ', opq, hb, rfl, hrun⟩
      · rw [hb]
        exact BigStepE.structured (ρ' := ρ'.mapFactory φ)
          (StepStmtStarE.mapFactory hφ (fun _ _ _ _ _ ⟨_, h⟩ => h) hrun)
      · rw [hb]
        exact BigStepE.cfg (ρ' := ρ'.mapFactory φ)
          (StepCFGStarE.mapFactory hφ (fun _ _ _ _ _ ⟨_, h⟩ => h) hrun)
    simp only [List.map_append, Calls.preconditionEvents, Calls.postconditionEvents,
      Calls.assertThenAssumeEvents_mapFactory]
    exact .call_sem hπ hno (hentry.mapFactory hφ) hbody (hexit.mapFactory hφ)
  | call_abstract_sem hπ hb hentry hhavoc hexit =>
    simp only [List.map_append, Calls.preconditionEvents,
      Calls.assertThenAssumeEvents_mapFactory, Calls.assumeEvents_mapFactory]
    exact .call_abstract_sem hπ hb (hentry.mapFactory hφ) (hhavoc.mapFactory hφ)
      (hexit.mapFactory hφ)

/-- **A body run at `f` is a run at `φ f`**, as `EvalCmdExtE.mapFactory`. -/
theorem BigStepE.mapFactory {φ : P.Factory → P.Factory}
    (hφ : FactoryMapPreservesSemantics φ) {b : Body P (CmdExt P)} {σ σ' : SemanticStore P}
    {f : P.Factory} {evs : Trace P} (h : BigStepE π b ⟨σ, f⟩ σ' evs) :
    BigStepE π b ⟨σ, φ f⟩ σ' (evs.map (Event.mapFactory φ)) := by
  cases h with
  | structured hrun =>
    rename_i ρ'
    exact BigStepE.structured (ρ' := ρ'.mapFactory φ) (StepStmtStarE.mapFactory hφ
      (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h) hrun)
  | cfg hrun =>
    rename_i ρ'
    exact BigStepE.cfg (ρ' := ρ'.mapFactory φ) (StepCFGStarE.mapFactory hφ
      (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h) hrun)

/-- **Every event of a command step is captured under the factory it runs with**, calls
    included: a callee body runs at the factory of the call. -/
theorem EvalCmdExtE.events_factory {f : P.Factory} {σ σ' : SemanticStore P} {c : CmdExt P}
    {evs : Trace P} (h : EvalCmdExtE π f σ c σ' evs) :
    ∀ ev ∈ evs, ev.condition.factory = f := by
  induction h using EvalCmdExtE.induct with
  | cmd_sem h => exact evalCmdE_events_factory h
  | @call_sem σ n tyArgs p callArgs σ' σFinal bodyEvents md fac σAO hπ hno hentry _ hexit ih =>
    have hbody : ∀ ev ∈ bodyEvents, ev.condition.factory = fac := by
      rcases ih with ⟨ss, ρ', opq, -, -, hrun⟩ | ⟨g, ρ', opq, -, -, hrun⟩
      · exact starE_events_factory (fac := fun ev : Event P => ev.condition.factory)
          (fun ⟨_, h⟩ => h) hrun
      · exact StepCFGStarE.events_factory (fac := fun ev : Event P => ev.condition.factory)
          (fun ⟨_, h⟩ => h) hrun
    intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with (hev | hev) | hev
    · obtain ⟨_, _, -, ⟨-, rfl⟩ | rfl⟩ := Calls.mem_assertThenAssumeEvents hev <;> rfl
    · exact hbody ev hev
    · obtain ⟨_, _, -, ⟨-, rfl⟩ | rfl⟩ := Calls.mem_assertThenAssumeEvents hev <;> rfl
  | call_abstract_sem =>
    intro ev hev
    simp only [List.mem_append, Calls.assumeEvents, List.mem_map] at hev
    rcases hev with hev | ⟨_, -, rfl⟩
    · obtain ⟨_, _, -, ⟨-, rfl⟩ | rfl⟩ := Calls.mem_assertThenAssumeEvents hev <;> rfl
    · rfl

/-- **Every event of a body run is captured under the factory it runs with**, as
    `EvalCmdExtE.events_factory`. -/
theorem BigStepE.events_factory {b : Body P (CmdExt P)} {ρ : Env P} {σ' : SemanticStore P}
    {evs : Trace P} (h : BigStepE π b ρ σ' evs) :
    ∀ ev ∈ evs, ev.condition.factory = ρ.factory := by
  cases h with
  | structured hrun =>
    exact starE_events_factory (fac := fun ev : Event P => ev.condition.factory)
      (fun h => EvalCmdExtE.events_factory h) hrun
  | cfg hrun =>
    exact StepCFGStarE.events_factory (fac := fun ev : Event P => ev.condition.factory)
      (fun h => EvalCmdExtE.events_factory h) hrun

end MapFactory

end -- public section

end Imperative

namespace Imperative

public section

section GlobInv

/-- A CFG step over `Env P × G` keeps an invariant `I` of the global value that every command
    step over `E` keeps. -/
theorem StepCFGGE.globInv {P : PureExpr} [HasBool P] {l CmdT G : Type} [BEq l] (I : G → Prop)
    {E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop}
    (hE : ∀ fac σ γ c σ' γ' evs, E fac σ γ c σ' γ' evs → I γ → I γ')
    {a b : CFGConfig l CmdT P × G} {evs : Trace P} (h : StepCFGGE P E a evs b) (ha : I a.2) :
    I b.2 := by
  cases h with
  | step_cmd h => exact hE _ _ _ _ _ _ _ h ha
  | fetch => exact ha
  | goto_true => exact ha
  | goto_false => exact ha
  | nondet_true => exact ha
  | nondet_false => exact ha
  | finish => exact ha

/-- A CFG run over `Env P × G` keeps an invariant `I` of the global value that every command step
    over `E` keeps. -/
theorem StepCFGGE.star_globInv {P : PureExpr} [HasBool P] {l CmdT G : Type} [BEq l]
    (I : G → Prop)
    {E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop}
    (hE : ∀ fac σ γ c σ' γ' evs, E fac σ γ c σ' γ' evs → I γ → I γ')
    {a b : CFGConfig l CmdT P × G} {evs : Trace P}
    (h : ReflTransTrace (StepCFGGE P E) a evs b) (ha : I a.2) : I b.2 := by
  induction h with
  | refl => exact ha
  | step _ _ _ _ _ hs _ ih => exact ih (StepCFGGE.globInv I hE hs ha)

/-- Recorded steps that each keep an invariant `I` of the global value keep it from the start to
    the end of the chain they thread. -/
theorem Calls.GChain.globInv {P : PureExpr} {G : Type} (I : G → Prop) {γ γ' : G}
    {steps : List (G × Trace P × G)} {evs : Trace P} (h : Calls.GChain γ steps γ' evs)
    (hs : ∀ x ∈ steps, I x.1 → I x.2.2) (hγ : I γ) : I γ' := by
  induction steps generalizing γ evs with
  | nil =>
    simp only [Calls.GChain] at h
    exact h.1 ▸ hγ
  | cons s rest ih =>
    obtain ⟨γ₁, e, γ₂⟩ := s
    simp only [Calls.GChain] at h
    obtain ⟨rfl, evs', -, h'⟩ := h
    exact ih h' (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (hs _ List.mem_cons_self hγ)

/-- Every step a structured run over `Calls.GStepRel E` records keeps an invariant `I` of the
    global value that every command step over `E` keeps. -/
theorem Calls.gStepRun_globInv {P : PureExpr} [HasBool P] {CmdT G : Type} (I : G → Prop)
    {E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop}
    (hE : ∀ fac σ γ c σ' γ' evs, E fac σ γ c σ' γ' evs → I γ → I γ')
    {c c' : Config P CmdT} {steps : List (G × Trace P × G)}
    (h : StepStmtStarE P (Calls.GStepRel E) c steps c') :
    ∀ x ∈ steps, I x.1 → I x.2.2 := by
  induction h with
  | refl => intro x hx; cases hx
  | step _ _ _ _ _ hs _ ih =>
    obtain ⟨_, -, hR⟩ := Calls.stepStmtE_sim (E' := Calls.GStepRel E)
      (fun e _ => ∀ x ∈ e, I x.1 → I x.2.2) (fun _ hx => by cases hx)
      (fun _ _ _ _ _ hc => ⟨_, hc, by
        obtain ⟨_, _, _, rfl, hc⟩ := hc
        intro x hx
        cases List.mem_singleton.mp hx
        exact hE _ _ _ _ _ _ _ hc⟩) hs
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hR x hx
    · exact ih x hx

/-- A callee body run over a command relation `E` keeps an invariant `I` of the global value that
    every command step over `E` keeps. -/
theorem BodyRunE.globInv {P : PureExpr} [HasBool P] {CmdT G : Type} (I : G → Prop)
    {E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop}
    (hE : ∀ fac σ γ c σ' γ' evs, E fac σ γ c σ' γ' evs → I γ → I γ')
    {b : Body P CmdT} {ρ : Env P} {γ : G} {σFinal : SemanticStore P} {γ' : G} {evs : Trace P}
    (h : BodyRunE E b ρ γ σFinal γ' evs) (hγ : I γ) : I γ' := by
  rcases h with ⟨_, _, _, _, -, -, hrun, hch⟩ | ⟨_, _, _, -, -, hrun⟩
  · exact hch.globInv I (Calls.gStepRun_globInv I hE hrun) hγ
  · exact StepCFGGE.star_globInv I hE hrun hγ

/-- A command under the command semantics `S` keeps an invariant `I` of the global value that
    every extension step of `S` keeps, both to its end (`.done`) and to the global value it calls
    a callee with (`.call`). -/
theorem EvalCmdViewE.globInv {P : PureExpr}
    [DecidableEq P.Ident] [HasOldIdent P]
    {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
    [HasBool P] [HasBoolOps P] [HasFvar P] [HasFvars P] {CmdT G : Type}
    {S : Calls.CmdSem P CmdT Hdr G} {π : String → Option (Procedure P CmdT Hdr)} (I : G → Prop)
    (hdone : ∀ fac σ γ c σ' γ' evs, S.ExtE fac σ γ c (.done σ' γ') evs → I γ → I γ')
    (hcall : ∀ fac σ γ c σ₁ γ₁ n args md inst evs,
      S.ExtE fac σ γ c (.call σ₁ γ₁ n args md inst) evs → I γ → I γ₁)
    {fac : P.Factory} {σ : SemanticStore P} {γ : G} {c : CmdT} {σ' : SemanticStore P} {γ' : G}
    {evs : Trace P} (h : EvalCmdViewE S π fac σ γ c σ' γ' evs) (hγ : I γ) : I γ' :=
  EvalCmdViewE.induct (motive := fun _ _ γ _ _ γ' _ _ => I γ → I γ') h
    (fun _ _ => id)
    (fun _ _ _ _ _ _ _ hrun => BodyRunE.globInv I (fun _ _ _ _ _ _ _ ⟨_, ih⟩ => ih) hrun)
    (fun _ _ _ _ _ _ _ => id)
    (fun _ hx => hdone _ _ _ _ _ _ _ hx)
    (fun _ hx _ _ _ _ _ _ hrun hγ =>
      BodyRunE.globInv I (fun _ _ _ _ _ _ _ ⟨_, ih⟩ => ih) hrun
        (hcall _ _ _ _ _ _ _ _ _ _ _ hx hγ))
    (fun _ hx _ _ _ _ _ _ hγ => hcall _ _ _ _ _ _ _ _ _ _ _ hx hγ)
    hγ

end GlobInv

end

end Imperative
