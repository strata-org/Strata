/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.StepComplete
public import Strata.DL.Imperative.Monadic.Sound
public import Strata.DL.Imperative.StmtCFGCallSemanticsProps

/-! # Completeness of the monadic semantics (relational ⇒ monadic)

Every relational observation is the observation of the monadic run for some oracle
(`denote_complete`). The oracle is built segment by segment: each relational step is reproduced
by machine steps from any state once the oracle is extended at the visits those steps make, and
extensions of consecutive segments combine by oracle locality (`MReachC.trans`). A call's callee
run is reproduced by induction on the call derivation (`EvalCmdExtE.induct`). A divergent
relational run gives an infinite chain of segments, whose oracles have a common limit.

Key theorem: `denote_complete`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u w

variable {P : PureExpr.{u}} [HasBool P] [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [HasOldIdent P] [HasBoolOps P] [HasFvars P] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr]
  [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode) (chk : Event P → Bool)

omit [HasBoolOps P] in
/-- Machine reachability depends on the oracle only below the visit counts of the end state. -/
private theorem MReach.local : ∀ {k : Nat} {m m' : Machine P (Runtime.ofPure P) Hdr}
    {s s' : MState P (Runtime.ofPure P)}, MReach π mode chk k (m, s) (m', s') →
    (∀ site, s.visits site ≤ s'.visits site) ∧ s'.oracle = s.oracle ∧
      ∀ t, MState.AgreeBelow s'.visits s t → MReach π mode chk k (m, t) (m', s'.withOracle t.oracle)
  | 0, _, _, _, _, h => by
    cases h
    refine ⟨fun _ => Nat.le_refl _, rfl, fun t ht => ?_⟩
    obtain ⟨o, v, tr⟩ := t
    obtain ⟨h1, h2, -⟩ := ht
    simp only at h1 h2
    subst h1 h2
    show (_, _) = (_, _)
    rfl
  | k + 1, m, m', s, s', ⟨m1, s1, he, hr⟩ => by
    obtain ⟨h1, h2, h3⟩ := Machine.step_local (R := Runtime.ofPure P) π mode chk m s _ _ he
    obtain ⟨h1', h2', h3'⟩ := MReach.local hr
    refine ⟨fun site => Nat.le_trans (h1 site) (h1' site), h2'.trans h2, fun t ht => ?_⟩
    exact ⟨m1, s1.withOracle t.oracle, h3 t (ht.mono h1'),
      h3' _ ⟨rfl, rfl, fun site n hn => h2 ▸ ht.2.2 site n hn⟩⟩

/-- `(m', s')` is reached from `(m, s)` in `k` machine steps with some oracle that agrees with
    `s`'s below the visit counts of `s`. -/
@[expose] def MReachC (k : Nat) (x y : Machine P (Runtime.ofPure P) Hdr × MState P (Runtime.ofPure
    P)) :
    Prop :=
  ∃ ω, MState.AgreeBelow x.2.visits x.2 (x.2.withOracle ω) ∧
    MReach π mode chk k (x.1, x.2.withOracle ω) y

omit [HasBoolOps P] in
/-- Oracle-extended reachability composes. -/
private theorem MReachC.trans {j k : Nat} {x y z : Machine P (Runtime.ofPure P) Hdr × MState P
    (Runtime.ofPure P)}
    (h₁ : MReachC π mode chk j x y) (h₂ : MReachC π mode chk k y z) :
    MReachC π mode chk (j + k) x z := by
  obtain ⟨ω₁, hag₁, hr₁⟩ := h₁
  obtain ⟨ω₂, hag₂, hr₂⟩ := h₂
  obtain ⟨m, s⟩ := x
  obtain ⟨my, sy⟩ := y
  obtain ⟨hmono, horc, hcong⟩ := MReach.local π mode chk hr₁
  have hag : MState.AgreeBelow sy.visits (s.withOracle ω₁) (s.withOracle ω₂) :=
    ⟨rfl, rfl, fun site n hn => horc ▸ hag₂.2.2 site n hn⟩
  refine ⟨ω₂, ⟨rfl, rfl, fun site n hn => ?_⟩,
    MReach.trans π mode chk (hcong _ hag) hr₂⟩
  have h1 := hag.2.2 site n (Nat.lt_of_lt_of_le hn (hmono site))
  have h2 := hag₁.2.2 site n hn
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- A configuration whose relational counterpart is not final has not finished. -/
private theorem MAnyConfig.nonFinal_of_not_final {c : MAnyConfig P (Runtime.ofPure P) (CmdExt P)}
    (hnf : ¬ c.toConfig.IsFinal) : c.NonFinal := by
  rcases c with c | c
  · exact ⟨fun ρ h => by subst h; exact hnf trivial, fun l ρ h => by subst h; exact hnf trivial⟩
  · exact fun ρ h => by subst h; exact hnf trivial

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- A configuration with an active command is not final. -/
private theorem MAnyConfig.not_final_of_active {c : MAnyConfig P (Runtime.ofPure P) (CmdExt P)}
    {cmd : CmdExt P} {ρ : REnv P (Runtime.ofPure P)} (h : c.active = some (cmd, ρ)) :
    ¬ c.toConfig.IsFinal := by
  rcases c with c | c
  · cases c <;> simp_all [MAnyConfig.active, MConfig.active, MAnyConfig.toConfig, MConfig.toConfig,
      AnyConfig.IsFinal]
  · cases c <;> simp_all [MAnyConfig.active, MAnyConfig.toConfig, MCFGConfig.toConfig,
      AnyConfig.IsFinal]

omit [HasBoolOps P] in
/-- A structured configuration whose active command is a call of a callee that is not opaque, or
    of no callee, steps to that call in body mode. -/
private theorem MConfig.step_active_call (scope : String) {n : String}
    {tyArgs : Option (List P.Ty)}
    (hnop : ∀ p, Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = false) :
    ∀ (c : MConfig P (Runtime.ofPure P) (CmdExt P)) {args : List (CallArg P)}
      {md : MetaData P} {ρ : REnv P (Runtime.ofPure P)} (s : MState P (Runtime.ofPure P)),
      c.active = some (.call n tyArgs args md, ρ) →
      MConfig.step (Runtime.ofPure P) π .body scope c s =
        some (.ok (.call n tyArgs args md ρ), s)
  | .stmt (.cmd c) ρ', args, md, ρ, s, h => by
    simp only [MConfig.active, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [MConfig.step, cmdStep_call_body _ π scope ρ' hnop]
    rfl
  | .seq inner ss, args, md, ρ, s, h => by
    have hnf := MAnyConfig.not_final_of_active (c := .stmt inner) h
    rw [MConfig.step_seq _ π .body scope inner ss (MAnyConfig.nonFinal_of_not_final hnf),
      M.map_apply,
      MConfig.step_active_call scope hnop inner s h]
    rfl
  | .block lbl σp inner, args, md, ρ, s, h => by
    have hnf := MAnyConfig.not_final_of_active (c := .stmt inner) h
    rw [MConfig.step_block _ π .body scope lbl σp inner (MAnyConfig.nonFinal_of_not_final hnf),
      M.map_apply,
      MConfig.step_active_call scope hnop inner s h]
    rfl

omit [HasBoolOps P] in
/-- A configuration whose active command is a call of a callee that is not opaque, or of no
    callee, steps to that call in body mode. -/
private theorem MAnyConfig.step_active_call (scope : String)
    (c : MAnyConfig P (Runtime.ofPure P) (CmdExt P))
    {n : String} {tyArgs : Option (List P.Ty)} {args : List (CallArg P)} {md : MetaData P}
    {ρ : REnv P (Runtime.ofPure P)}
    (hnop : ∀ p, Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = false)
    (s : MState P (Runtime.ofPure P)) (h : c.active = some (.call n tyArgs args md, ρ)) :
    MAnyConfig.step (Runtime.ofPure P) π .body scope c s =
      some (.ok (.call n tyArgs args md ρ), s) := by
  rcases c with c | c
  · simp only [MAnyConfig.step, M.map_apply, MConfig.step_active_call π scope hnop c s h]
    rfl
  · cases c with
    | inBlock g t cs tr ρ' =>
      cases cs with
      | nil => cases h
      | cons c cs =>
        simp only [MAnyConfig.active, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [MAnyConfig.step, MCFGConfig.step, cmdStep_call_body _ π scope ρ' hnop]
        rfl
    | _ => cases h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- The relational active command of a configuration is the active command of its reference
    configuration. -/
private theorem MConfig.active_ofConfig {CmdT : Type} :
    ∀ {c : Config P CmdT} {cmd : CmdT} {ρ : Env P}, activeCmd c = some (cmd, ρ) →
      (MConfig.ofConfig c).active = some (cmd, REnv.ofEnv ρ)
  | .stmt (.cmd _) _, _, _, h => by
    simp only [activeCmd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .seq inner _, _, _, h => MConfig.active_ofConfig (c := inner) h
  | .block _ _ inner, _, _, h => MConfig.active_ofConfig (c := inner) h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- The relational active command of a configuration of either kind is the active command of its
    reference configuration. -/
private theorem MAnyConfig.active_ofConfig {CmdT : Type} {c : AnyConfig P CmdT} {cmd : CmdT}
    {ρ : Env P}
    (h : c.activeCmd = some (cmd, ρ)) : (MAnyConfig.ofConfig c).active = some (cmd, REnv.ofEnv ρ)
        := by
  rcases c with c | c
  · exact MConfig.active_ofConfig h
  · cases c with
    | inBlock g t cs tr ρ' =>
      cases cs with
      | nil => cases h
      | cons c cs =>
        simp only [AnyConfig.activeCmd, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    | _ => cases h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- A structured step is a command step of the active command, or a step of any command
    relation from a configuration without active command. -/
private theorem StepStmtE.split {EvalCmd : EvalCmdParamE P (CmdExt P) (Event P)}
    {c c' : Config P (CmdExt P)} {evs : List (Event P)} (h : StepStmtE P EvalCmd c evs c') :
    (∃ cmd ρ σ', activeCmd c = some (cmd, ρ) ∧ EvalCmd ρ.factory ρ.store cmd σ' evs ∧
      MConfig.ofConfig c' = (MConfig.ofConfig c).plug ⟨σ', ρ.factory⟩) ∨
    (activeCmd c = none ∧ ∀ R : EvalCmdParamE P (CmdExt P) (Event P), StepStmtE P R c evs c') := by
  induction h with
  | step_cmd hc => exact .inl ⟨_, _, _, rfl, hc, rfl⟩
  | step_seq_inner _ ih =>
    rcases ih with ⟨cmd, ρ, σ', ha, hc, hp⟩ | ⟨ha, hR⟩
    · exact .inl ⟨cmd, ρ, σ', ha, hc, by simp only [MConfig.ofConfig, MConfig.plug, hp]⟩
    · exact .inr ⟨ha, fun R => .step_seq_inner (hR R)⟩
  | step_block_body _ ih =>
    rcases ih with ⟨cmd, ρ, σ', ha, hc, hp⟩ | ⟨ha, hR⟩
    · exact .inl ⟨cmd, ρ, σ', ha, hc, by simp only [MConfig.ofConfig, MConfig.plug, hp]⟩
    · exact .inr ⟨ha, fun R => .step_block_body (hR R)⟩
  | step_block => exact .inr ⟨rfl, fun _ => .step_block⟩
  | step_ite_true he => exact .inr ⟨rfl, fun _ => .step_ite_true he⟩
  | step_ite_false he => exact .inr ⟨rfl, fun _ => .step_ite_false he⟩
  | step_ite_nondet_true => exact .inr ⟨rfl, fun _ => .step_ite_nondet_true⟩
  | step_ite_nondet_false => exact .inr ⟨rfl, fun _ => .step_ite_nondet_false⟩
  | step_loop_enter he => exact .inr ⟨rfl, fun _ => .step_loop_enter he⟩
  | step_loop_exit he => exact .inr ⟨rfl, fun _ => .step_loop_exit he⟩
  | step_loop_nondet_enter => exact .inr ⟨rfl, fun _ => .step_loop_nondet_enter⟩
  | step_loop_nondet_exit => exact .inr ⟨rfl, fun _ => .step_loop_nondet_exit⟩
  | step_exit => exact .inr ⟨rfl, fun _ => .step_exit⟩
  | step_stmts_nil => exact .inr ⟨rfl, fun _ => .step_stmts_nil⟩
  | step_stmts_cons => exact .inr ⟨rfl, fun _ => .step_stmts_cons⟩
  | step_seq_done => exact .inr ⟨rfl, fun _ => .step_seq_done⟩
  | step_seq_exit => exact .inr ⟨rfl, fun _ => .step_seq_exit⟩
  | step_block_done => exact .inr ⟨rfl, fun _ => .step_block_done⟩
  | step_block_exit_match h => exact .inr ⟨rfl, fun _ => .step_block_exit_match h⟩
  | step_block_exit_mismatch h => exact .inr ⟨rfl, fun _ => .step_block_exit_mismatch h⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] in
/-- A step of either kind is a command step of the active command, or a step of any command
    relation from a configuration without active command. -/
private theorem StepAnyE.split {EvalCmd : EvalCmdParamE P (CmdExt P) (Event P)}
    {c c' : AnyConfig P (CmdExt P)} {evs : List (Event P)} (h : StepAnyE EvalCmd c evs c') :
    (∃ cmd ρ σ', c.activeCmd = some (cmd, ρ) ∧ EvalCmd ρ.factory ρ.store cmd σ' evs ∧
      MAnyConfig.ofConfig c' = (MAnyConfig.ofConfig c).plug ⟨σ', ρ.factory⟩) ∨
    (c.activeCmd = none ∧ ∀ R : EvalCmdParamE P (CmdExt P) (Event P), StepAnyE R c evs c') := by
  cases h with
  | stmt h =>
    rcases StepStmtE.split h with ⟨cmd, ρ, σ', ha, hc, hp⟩ | ⟨ha, hR⟩
    · exact .inl ⟨cmd, ρ, σ', ha, hc, by simp only [MAnyConfig.ofConfig, MAnyConfig.plug, hp]⟩
    · exact .inr ⟨ha, fun R => .stmt (hR R)⟩
  | cfg h =>
    cases h with
    | step_cmd hc => exact .inl ⟨_, _, _, rfl, hc, rfl⟩
    | fetch hb => exact .inr ⟨rfl, fun _ => .cfg (.fetch hb)⟩
    | goto_true he => exact .inr ⟨rfl, fun _ => .cfg (.goto_true he)⟩
    | goto_false he => exact .inr ⟨rfl, fun _ => .cfg (.goto_false he)⟩
    | nondet_true => exact .inr ⟨rfl, fun _ => .cfg .nondet_true⟩
    | nondet_false => exact .inr ⟨rfl, fun _ => .cfg .nondet_false⟩
    | finish => exact .inr ⟨rfl, fun _ => .cfg .finish⟩

/-- Events delivered to the innermost frame. -/
@[expose] def appendPending : List (Frame P (Runtime.ofPure P) Hdr) → List (Event P) →
    List (Frame P (Runtime.ofPure P) Hdr)
  | [], _ => []
  | fr :: rest, evs => { fr with pending := fr.pending ++ evs } :: rest

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Delivering events inside a callee appends them to the innermost frame. -/
private theorem deliver_cons (fr : Frame P (Runtime.ofPure P) Hdr)
    (rest : List (Frame P (Runtime.ofPure P) Hdr))
    (scope : String) (cur : MAnyConfig P (Runtime.ofPure P) (CmdExt P)) (evs : List (Event P))
    (s : MState P (Runtime.ofPure P)) :
    (Sum.inl <$> deliver (Runtime.ofPure P) chk evs ⟨fr :: rest, scope, cur⟩ :
      MachM (Runtime.ofPure P) (Machine P (Runtime.ofPure P) Hdr ⊕ Outcome P (Runtime.ofPure P))) s
          =
      some (.ok (.inl ⟨appendPending (fr :: rest) evs, scope, cur⟩), s) := rfl

/-- The machine reproduces a body-mode command step of its active command, up to the delivery
    of the step's events. -/
@[expose] def CmdSim (fac : P.Factory) (σ : SemanticStore P) (c : CmdExt P) (σ' : SemanticStore P)
    (evs : List (Event P)) : Prop :=
  ∀ (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P)),
    m.cur.active = some (c, ⟨σ, fac⟩) →
    ∃ ω k mpre spre smid, MState.AgreeBelow s.visits s (s.withOracle ω) ∧
      MReach π .body chk k (m, s.withOracle ω) (mpre, spre) ∧
      Machine.step (Runtime.ofPure P) π .body chk mpre spre =
        (Sum.inl <$> deliver (Runtime.ofPure P) chk evs
          ⟨m.frames, m.scope, m.cur.plug ⟨σ', fac⟩⟩) smid ∧
      smid.trace = s.trace

omit [HasBoolOps P] in
/-- A command step that the machine reproduces, inside a callee, is reproduced up to its
    delivery to the innermost frame. -/
private theorem CmdSim.callee {fac σ c σ' evs} (h : CmdSim π chk fac σ c σ' evs)
    {fr : Frame P (Runtime.ofPure P) Hdr} {rest : List (Frame P (Runtime.ofPure P) Hdr)} {scope :
        String}
    {cur : MAnyConfig P (Runtime.ofPure P) (CmdExt P)} (ha : cur.active = some (c, ⟨σ, fac⟩))
    (s : MState P (Runtime.ofPure P)) :
    ∃ k s', MReachC π .body chk (k + 1) (⟨fr :: rest, scope, cur⟩, s)
      (⟨appendPending (fr :: rest) evs, scope, cur.plug ⟨σ', fac⟩⟩, s') ∧ s'.trace = s.trace := by
  obtain ⟨ω, k, mpre, spre, smid, hag, hr, hst, ht⟩ := h ⟨fr :: rest, scope, cur⟩ s ha
  refine ⟨k, smid, ⟨ω, hag, ?_⟩, ht⟩
  exact MReach.trans π .body chk hr ⟨_, smid, by rw [hst, deliver_cons], rfl⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] in
/-- A configuration that steps is not final. -/
private theorem StepAnyE.not_final {EvalCmd : EvalCmdParamE P (CmdExt P) (Event P)}
    {c c' : AnyConfig P (CmdExt P)} {evs : List (Event P)} (h : StepAnyE EvalCmd c evs c') :
    ¬ c.IsFinal := by
  rcases h with h | h <;> cases h <;> exact id

/-- A relational step of the active configuration, other than a call in body mode whose callee
    is not opaque, is one machine step from any state, with an extended oracle, up to the
    delivery of its events. -/
private theorem advance_of_step (m : Machine P (Runtime.ofPure P) Hdr) {evs : List (Event P)}
    {c' : AnyConfig P (CmdExt P)} (h : StepAnyE (mode.cmdRel π) m.cur.toConfig evs c')
    (hnc : mode = .body → ∀ n tyArgs args md ρ p,
      m.cur.toConfig.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true)
    (s : MState P (Runtime.ofPure P)) :
    ∃ ω s1, MState.AgreeBelow s.visits s (s.withOracle ω) ∧
      Machine.step (Runtime.ofPure P) π mode chk m (s.withOracle ω) =
        (Sum.inl <$> deliver (Runtime.ofPure P) chk evs
          ⟨m.frames, m.scope, MAnyConfig.ofConfig c'⟩) s1 ∧ s1.trace = s.trace := by
  obtain ⟨s1, ⟨ω, hag, heq⟩, ht⟩ := MAnyConfig.step_complete π mode m.scope h hnc s
  rw [MAnyConfig.ofConfig_toConfig] at heq
  refine ⟨ω, s1, hag, ?_, ht⟩
  rw [Machine.step_nonFinal _ π mode chk m (MAnyConfig.nonFinal_of_not_final h.not_final)]
  simp only [Machine.advance, Machine.afterStep, M.bind_apply, heq]

/-- A base command step of the active command is reproduced by the machine. -/
private theorem cmdSim_cmd {fac : P.Factory} {σ : SemanticStore P} {c : Cmd P}
    {σ' : SemanticStore P}
    {evs : List (Event P)} (h : EvalCmdE P fac σ c σ' evs) : CmdSim π chk fac σ (.cmd c) σ' evs :=
        by
  intro m s ha
  have hst := (MAnyConfig.plug_step (EvalCmd := EvalCmdExtE π) ha (EvalCmdExtE.cmd_sem h)).1
  obtain ⟨ω, s1, hag, heq, ht⟩ := advance_of_step π .body chk m hst
    (fun _ n tyArgs args md ρ p he => by
      rw [(MAnyConfig.active_toConfig ha).1] at he; cases he) s
  refine ⟨ω, 0, m, s.withOracle ω, s1, hag, rfl, ?_, ht⟩
  rw [heq, MAnyConfig.ofConfig_toConfig]

/-- A body-mode step of a call of an opaque callee is reproduced by the machine. -/
private theorem cmdSim_opaque {fac : P.Factory} {σ σO σ' σAO : SemanticStore P} {n : String}
    {tyArgs : Option (List P.Ty)} {p : Procedure P (CmdExt P) Hdr} {args : List (CallArg P)}
    {md : MetaData P} (hπ : Calls.typeInstantiatedCallee π n tyArgs = some p)
    (ho : p.body.isOpaque = true) (hentry : Calls.CallEntry fac σ p args σAO)
    (hhav : Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := P) p.header) σO)
    (hexit : Calls.CallExit fac σ p args σO σ') :
    CmdSim π chk fac σ (.call n tyArgs args md) σ'
      (Calls.preconditionEvents fac σAO md p.spec.preconditions ++
        Calls.assumeEvents fac σO (Calls.checksAtCall md p.spec.postconditions)) := by
  intro m s ha
  have hst := (MAnyConfig.plug_step (EvalCmd := EvalCmdExtE π) ha
    (EvalCmdExtE.call_abstract_sem hπ ho hentry hhav hexit)).1
  obtain ⟨ω, s1, hag, heq, ht⟩ := advance_of_step π .body chk m hst
    (fun _ n' tyArgs' args' md' ρ' p' he hp' => by
      rw [(MAnyConfig.active_toConfig ha).1] at he
      cases he
      cases hπ.symm.trans hp'
      exact ho) s
  refine ⟨ω, 0, m, s.withOracle ω, s1, hag, rfl, ?_, ht⟩
  rw [heq, MAnyConfig.ofConfig_toConfig]

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Appending no events leaves the frames unchanged. -/
private theorem appendPending_nil (frames : List (Frame P (Runtime.ofPure P) Hdr)) :
    appendPending frames [] = frames := by
  cases frames <;> simp [appendPending]

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Appending two event lists one after the other appends their concatenation. -/
private theorem appendPending_append (fr : Frame P (Runtime.ofPure P) Hdr)
    (rest : List (Frame P (Runtime.ofPure P) Hdr)) (evs evs' : List (Event P)) :
    appendPending (appendPending (fr :: rest) evs) evs' = appendPending (fr :: rest) (evs ++ evs')
        := by
  simp [appendPending, List.append_assoc]

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] in
/-- A structured run is a run of either kind. -/
theorem stmtRun_lift {EvalCmd : EvalCmdParamE P (CmdExt P) (Event P)} {c c' : Config P (CmdExt P)}
    {tr : List (Event P)} (h : ReflTransTrace (StepStmtE P EvalCmd) c tr c') :
    ReflTransTrace (StepAnyE EvalCmd) (.stmt c) tr (.stmt c') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ _ _ hs _ ih => exact .step _ _ _ _ _ (.stmt hs) ih

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] in
/-- A CFG run is a run of either kind. -/
theorem cfgRun_lift {EvalCmd : EvalCmdParamE P (CmdExt P) (Event P)}
    {c c' : CFGConfig String (CmdExt P) P} {tr : List (Event P)}
    (h : ReflTransTrace (StepCFGE P EvalCmd) c tr c') :
    ReflTransTrace (StepAnyE EvalCmd) (.cfg c) tr (.cfg c') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ _ _ hs _ ih => exact .step _ _ _ _ _ (.cfg hs) ih

/-- A callee run whose command steps the machine reproduces is reproduced by machine steps
    inside the callee, its events delivered to the innermost frame. -/
private theorem runSim {R : EvalCmdParamE P (CmdExt P) (Event P)}
    (hR : ∀ {fac σ c σ' evs}, R fac σ c σ' evs →
      EvalCmdExtE π fac σ c σ' evs ∧ CmdSim π chk fac σ c σ' evs)
    {c c' : AnyConfig P (CmdExt P)} {tr : List (Event P)} (h : ReflTransTrace (StepAnyE R) c tr c')
        :
    ∀ (fr : Frame P (Runtime.ofPure P) Hdr) (rest : List (Frame P (Runtime.ofPure P) Hdr))
      (scope : String) (s : MState P (Runtime.ofPure P)), ∃ k s',
      MReachC π .body chk k (⟨fr :: rest, scope, MAnyConfig.ofConfig c⟩, s)
        (⟨appendPending (fr :: rest) tr, scope, MAnyConfig.ofConfig c'⟩, s') ∧ s'.trace = s.trace
            := by
  induction h with
  | refl =>
    intro fr rest scope s
    exact ⟨0, s, ⟨s.oracle, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, by
      rw [appendPending_nil]; rfl⟩, rfl⟩
  | step x evs y tr' z hs _ ih =>
    intro fr rest scope s
    rcases StepAnyE.split hs with ⟨cmd, ρ, σ', ha, hc, hp⟩ | ⟨ha, hR'⟩
    · obtain ⟨k₁, s₁, h₁, ht₁⟩ := CmdSim.callee π chk (hR hc).2 (fr := fr) (rest := rest)
        (scope := scope) (MAnyConfig.active_ofConfig ha) s
      obtain ⟨k₂, s₂, h₂, ht₂⟩ := ih { fr with pending := fr.pending ++ evs } rest scope s₁
      refine ⟨k₁ + 1 + k₂, s₂, MReachC.trans π .body chk (hp ▸ h₁) ?_, ht₂.trans ht₁⟩
      rw [← appendPending_append]
      exact h₂
    · have hst := hR' (EvalCmdExtE π)
      obtain ⟨ω, s1, hag, heq, ht⟩ := advance_of_step π .body chk
        ⟨fr :: rest, scope, MAnyConfig.ofConfig x⟩ (by rw [MAnyConfig.toConfig_ofConfig]; exact hst)
        (fun _ n tyArgs args md ρ p he => by
          rw [MAnyConfig.toConfig_ofConfig, ha] at he; cases he) s
      obtain ⟨k₂, s₂, h₂, ht₂⟩ := ih { fr with pending := fr.pending ++ evs } rest scope s1
      refine ⟨1 + k₂, s₂, MReachC.trans π .body chk
        (y := (⟨appendPending (fr :: rest) evs, scope, MAnyConfig.ofConfig y⟩, s1))
        ⟨ω, hag, _, s1, ?_, rfl⟩ ?_, ht₂.trans ht⟩
      · rw [heq, deliver_cons]
      · rw [← appendPending_append]
        exact h₂

omit [HasBoolOps P] in
/-- A call pushes the callee frame when its callee exists, is not opaque, and its entry
    succeeds. -/
private theorem Machine.step_push {m : Machine P (Runtime.ofPure P) Hdr} {n : String}
    {tyArgs : Option (List P.Ty)} {args : List (CallArg P)} {md : MetaData P}
    {ρ : REnv P (Runtime.ofPure P)} {p : Procedure P (CmdExt P) Hdr}
    {σAO : RStore P (Runtime.ofPure P)} (ha : m.cur.active = some (.call n tyArgs args md, ρ))
    (hπ : Calls.typeInstantiatedCallee π n tyArgs = some p) (hno : p.body.isOpaque = false)
    (hce : callEntryO (Runtime.ofPure P) ρ.factory ρ.store p args = some σAO)
    (s : MState P (Runtime.ofPure P)) :
    Machine.step (Runtime.ofPure P) π .body chk m s = some (.ok (.inl
      ⟨⟨m.cur, m.scope, p, args, σAO, preEvents (Runtime.ofPure P) ρ.factory σAO md p⟩ :: m.frames,
        n, bodyStart (Runtime.ofPure P) p.body ⟨σAO, ρ.factory⟩⟩), s) := by
  rw [Machine.step_nonFinal _ π .body chk m
    (MAnyConfig.nonFinal_of_not_final (MAnyConfig.not_final_of_active ha))]
  simp only [Machine.advance, Machine.afterStep, Machine.push, M.bind_apply,
    MAnyConfig.step_active_call π m.scope m.cur
      (fun q hq => Option.some.inj (hπ.symm.trans hq) ▸ hno) s ha, hπ,
    callEntry_eq, M.ofOption_apply, hce]
  rfl

/-- Every body-mode command step is reproduced by the machine from a configuration whose active
    command it is: a call by pushing its frame, running its callee and returning. -/
private theorem cmdSim_all {fac : P.Factory} {σ : SemanticStore P} {c : CmdExt P}
    {σ' : SemanticStore P}
    {evs : List (Event P)} (h : EvalCmdExtE π fac σ c σ' evs) : CmdSim π chk fac σ c σ' evs := by
  refine EvalCmdExtE.induct (motive := fun fac σ c σ' evs _ => CmdSim π chk fac σ c σ' evs) h
    (fun h => cmdSim_cmd π chk h) ?_
    (fun hπ ho hentry hhav hexit => cmdSim_opaque π chk hπ ho hentry hhav hexit)
  intro σ n tyArgs p args σ' σFinal bodyEvents md fac σAO hπ hno hentry hbody hexit ih m s ha
  have hpush := Machine.step_push π chk ha hπ hno (callEntryO_iff.2 hentry)
  have hR : ∀ {fac σ c σ' evs}, (∃ h : EvalCmdExtE π fac σ c σ' evs, CmdSim π chk fac σ c σ' evs) →
      EvalCmdExtE π fac σ c σ' evs ∧ CmdSim π chk fac σ c σ' evs := fun ⟨h, hm⟩ => ⟨h, hm⟩
  have hev : preEvents (Runtime.ofPure P) fac σAO md p ++ bodyEvents ++
      postEvents (Runtime.ofPure P) fac σFinal md p =
      Calls.preconditionEvents fac σAO md p.spec.preconditions ++ bodyEvents ++
        Calls.postconditionEvents fac σFinal md p.spec.postconditions := by
    rw [preEvents_ofPure, postEvents_ofPure]
  rcases ih with ⟨ss, ρ', opq, hb, hst, hrun⟩ | ⟨g, ρ', opq, hb, hst, hrun⟩
  · obtain ⟨k, s', ⟨ω, hag, hr⟩, ht⟩ := runSim π chk hR (stmtRun_lift hrun)
      ⟨m.cur, m.scope, p, args, σAO, preEvents (Runtime.ofPure P) fac σAO md p⟩ m.frames n s
    have hr' := MReach.trans π .body chk (j := 1)
      (show MReach π .body chk 1 (m, s.withOracle ω) (_, s.withOracle ω) from
        ⟨_, _, by rw [hpush, hb]; rfl, rfl⟩) hr
    refine ⟨ω, 1 + k, _, s', s', hag, hr', ?_, ht⟩
    show Machine.pop (Runtime.ofPure P) chk
      ⟨m.cur, m.scope, p, args, σAO, preEvents (Runtime.ofPure P) fac σAO md p ++ bodyEvents⟩
      m.frames ρ'.store s' = _
    subst hst
    simp only [Machine.pop, M.bind_apply, M.ofOption_apply, ha, callExit_eq, callMd,
      callExitO_iff.2 hexit]
    rw [hev]
  · obtain ⟨k, s', ⟨ω, hag, hr⟩, ht⟩ := runSim π chk hR (cfgRun_lift hrun)
      ⟨m.cur, m.scope, p, args, σAO, preEvents (Runtime.ofPure P) fac σAO md p⟩ m.frames n s
    have hr' := MReach.trans π .body chk (j := 1)
      (show MReach π .body chk 1 (m, s.withOracle ω) (_, s.withOracle ω) from
        ⟨_, _, by rw [hpush, hb]; rfl, rfl⟩) hr
    refine ⟨ω, 1 + k, _, s', s', hag, hr', ?_, ht⟩
    show Machine.pop (Runtime.ofPure P) chk
      ⟨m.cur, m.scope, p, args, σAO, preEvents (Runtime.ofPure P) fac σAO md p ++ bodyEvents⟩
      m.frames (RStore.project σAO ρ'.store) s' = _
    subst hst
    simp only [Machine.pop, M.bind_apply, M.ofOption_apply, ha, callExit_eq,
      show callExitO (Runtime.ofPure P) fac σ p args (RStore.project σAO ρ'.store) = some σ' from
        callExitO_iff.2 hexit]
    show (Sum.inl <$> deliver (Runtime.ofPure P) chk (preEvents (Runtime.ofPure P) fac σAO md p ++
      bodyEvents ++ postEvents (Runtime.ofPure P) fac (projectStore σAO ρ'.store) md p) _) s' = _
    rw [hev]

/-- Every top-level relational step is reproduced by machine steps from any state, with an
    extended oracle, up to the delivery of its events. -/
private theorem topStep_sim {c c' : AnyConfig P (CmdExt P)} {evs : List (Event P)}
    (h : StepAnyE (mode.cmdRel π) c evs c') (scope : String) (s : MState P (Runtime.ofPure P)) :
    ∃ ω k mpre spre smid, MState.AgreeBelow s.visits s (s.withOracle ω) ∧
      MReach π mode chk k (⟨[], scope, MAnyConfig.ofConfig c⟩, s.withOracle ω) (mpre, spre) ∧
      Machine.step (Runtime.ofPure P) π mode chk mpre spre =
        (Sum.inl <$> deliver (Runtime.ofPure P) chk evs ⟨[], scope, MAnyConfig.ofConfig c'⟩) smid ∧
      smid.trace = s.trace := by
  have hone : (mode = .body → ∀ n tyArgs args md ρ p,
      c.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true) →
      ∃ ω k mpre spre smid, MState.AgreeBelow s.visits s (s.withOracle ω) ∧
        MReach π mode chk k (⟨[], scope, MAnyConfig.ofConfig c⟩, s.withOracle ω) (mpre, spre) ∧
        Machine.step (Runtime.ofPure P) π mode chk mpre spre =
          (Sum.inl <$> deliver (Runtime.ofPure P) chk evs ⟨[], scope, MAnyConfig.ofConfig c'⟩) smid
              ∧
        smid.trace = s.trace := fun hnc => by
    obtain ⟨ω, s1, hag, heq, ht⟩ := advance_of_step π mode chk ⟨[], scope, MAnyConfig.ofConfig c⟩
      (by rw [MAnyConfig.toConfig_ofConfig]; exact h)
      (by rw [MAnyConfig.toConfig_ofConfig]; exact hnc) s
    exact ⟨ω, 0, _, _, s1, hag, rfl, heq, ht⟩
  rcases StepAnyE.split h with ⟨cmd, ρ, σ', ha, hc, hp⟩ | ⟨ha, -⟩
  · by_cases hcall : mode = .body ∧ ∃ n tyArgs args md, cmd = .call n tyArgs args md
    · obtain ⟨rfl, n, tyArgs, args, md, rfl⟩ := hcall
      obtain ⟨ω, k, mpre, spre, smid, hag, hr, hst, ht⟩ :=
        cmdSim_all π chk hc ⟨[], scope, MAnyConfig.ofConfig c⟩ s (MAnyConfig.active_ofConfig ha)
      refine ⟨ω, k, mpre, spre, smid, hag, hr, ?_, ht⟩
      rw [hst, hp]
    · exact hone fun hm n tyArgs args md ρ' p ha' _ => absurd ⟨hm, n, tyArgs, args, md,
        by rw [ha] at ha'; cases ha'; rfl⟩ hcall
  · exact hone fun _ n tyArgs args md ρ' p ha' => by rw [ha] at ha'; cases ha'

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- Committing events whose checks pass appends them to the trace. -/
private theorem commit_pass {evs : List (Event P)} (hp : ChecksPass chk evs)
    (s : MState P (Runtime.ofPure P)) :
    commit (Runtime.ofPure P) chk evs s = some (.ok ⟨⟩, { s with trace := s.trace ++ evs }) := by
  have hc := commit_res chk evs s
  revert hc
  rcases commit (Runtime.ofPure P) chk evs s with _ | ⟨_ | ⟨⟩, s'⟩
  · exact False.elim
  · rename_i e
    cases e with
    | failed =>
      rintro ⟨pre, post, e, rfl, -, hasn, ha, -⟩
      have hce : e.isCheck = true := by cases e <;> simp_all [Event.isAssertion, Event.isCheck]
      exact absurd (hp _ (List.mem_append_right _ (List.mem_cons_self ..)) hce) (by simp [ha])
    | blocked =>
      rintro ⟨pre, post, a, rfl, -, ha, -⟩
      exact absurd (hp _ (List.mem_append_right _ (List.mem_cons_self ..)) rfl) (by simp [ha])
    | _ => exact False.elim
  · rintro ⟨-, rfl⟩
    rfl

/-- A top-level relational run whose checks pass is reproduced by machine steps from any state,
    with an extended oracle; its events are committed. -/
private theorem topRun_sim {c c' : AnyConfig P (CmdExt P)} {tr : List (Event P)}
    (h : ReflTransTrace (StepAnyE (mode.cmdRel π)) c tr c') (hp : ChecksPass chk tr) :
    ∀ (scope : String) (s : MState P (Runtime.ofPure P)), ∃ k s',
      MReachC π mode chk k (⟨[], scope, MAnyConfig.ofConfig c⟩, s)
        (⟨[], scope, MAnyConfig.ofConfig c'⟩, s') ∧ s'.trace = s.trace ++ tr := by
  induction h with
  | refl => exact fun scope s => ⟨0, s, ⟨s.oracle, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, rfl⟩,
      by simp⟩
  | step x evs y rest z hs _ ih =>
    intro scope s
    obtain ⟨hpe, hpr⟩ := ChecksPass.append.1 hp
    obtain ⟨ω, k, mpre, spre, smid, hag, hr, hst, ht⟩ := topStep_sim π mode chk hs scope s
    have hdel : (Sum.inl <$> deliver (Runtime.ofPure P) chk evs ⟨[], scope, MAnyConfig.ofConfig y⟩ :
        MachM (Runtime.ofPure P) (Machine P (Runtime.ofPure P) Hdr ⊕ Outcome P (Runtime.ofPure P)))
        smid = some (.ok (.inl ⟨[], scope, MAnyConfig.ofConfig y⟩),
          { smid with trace := smid.trace ++ evs }) := by
      simp only [deliver, M.map_apply, M.bind_apply, commit_pass chk hpe smid]
      rfl
    obtain ⟨k₂, s₂, h₂, ht₂⟩ := ih hpr scope { smid with trace := smid.trace ++ evs }
    refine ⟨k + 1 + k₂, s₂, MReachC.trans π mode chk ⟨ω, hag,
      MReach.trans π mode chk hr ⟨_, _, by rw [hst, hdel], rfl⟩⟩ h₂, ?_⟩
    rw [ht₂, List.append_assoc]
    simp [ht]

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- Committing events whose checks pass up to an event `e` that `checkEvent` rejects with `x`
    ends there with `x`, every event up to `e` appended to the trace. -/
private theorem commit_reject {pre post : List (Event P)} {e : Event P}
    {x : Exit PEmpty.{u + 1} (Event P)} (hp : ChecksPass chk pre)
    (he : ∀ s', checkEvent (Runtime.ofPure P) chk e s' = some (.error x, s'))
    (s : MState P (Runtime.ofPure P)) :
    commit (Runtime.ofPure P) chk (pre ++ e :: post) s =
      some (.error x, { s with trace := s.trace ++ (pre ++ [e]) }) := by
  induction pre generalizing s with
  | nil =>
    simp only [List.nil_append, commit, M.modify_bind_apply]
    rw [M.bind_apply, he]
  | cons e' pre ih =>
    obtain ⟨he', hpre⟩ := ChecksPass.append (A := [e']).1 hp
    simp only [List.cons_append, commit, M.modify_bind_apply]
    have hce : checkEvent (Runtime.ofPure P) chk e' { s with trace := s.trace ++ [e'] } =
        some (.ok ⟨⟩, { s with trace := s.trace ++ [e'] }) := by
      cases e' with
      | assert x => simp only [checkEvent, Runtime.ofPure, M.check, he' _ (.head _) rfl]; rfl
      | check x => simp only [checkEvent, Runtime.ofPure, M.check, he' _ (.head _) rfl]; rfl
      | assume x => simp only [checkEvent, Runtime.ofPure, M.assume, he' _ (.head _) rfl]; rfl
      | cover x => rfl
    rw [M.bind_apply, hce]
    dsimp only
    rw [ih hpre]
    simp

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- Committing events whose first rejected check is the assertion `a` fails there. -/
theorem commit_failed {pre post : List (Event P)} {a : EventArg P} (hp : ChecksPass chk pre)
    (ha : chk (.assert a) = false) (s : MState P (Runtime.ofPure P)) :
    commit (Runtime.ofPure P) chk (pre ++ Event.assert a :: post) s =
      some (.error (.failed (.assert a)), { s with trace := s.trace ++ (pre ++ [Event.assert a]) })
          :=
  commit_reject chk hp (fun _ => by simp only [checkEvent, Runtime.ofPure, M.check, ha]; rfl) s

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- Committing events whose first rejected check is the check-only assertion `a` fails there. -/
theorem commit_failedCheck {pre post : List (Event P)} {a : EventArg P}
    (hp : ChecksPass chk pre) (ha : chk (.check a) = false) (s : MState P (Runtime.ofPure P)) :
    commit (Runtime.ofPure P) chk (pre ++ Event.check a :: post) s =
      some (.error (.failed (.check a)), { s with trace := s.trace ++ (pre ++ [Event.check a]) })
          :=
  commit_reject chk hp (fun _ => by simp only [checkEvent, Runtime.ofPure, M.check, ha]; rfl) s

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- Committing events whose first rejected check is the assumption `a` blocks there. -/
private theorem commit_blocked {pre post : List (Event P)} {a : EventArg P}
    (hp : ChecksPass chk pre)
    (ha : chk (.assume a) = false) (s : MState P (Runtime.ofPure P)) :
    commit (Runtime.ofPure P) chk (pre ++ Event.assume a :: post) s =
      some (.error (.blocked (.assume a)), { s with trace := s.trace ++ (pre ++ [Event.assume a])
          }) :=
  commit_reject chk hp (fun _ => by simp only [checkEvent, Runtime.ofPure, M.assume, ha]; rfl) s

omit [HasBoolOps P] in
/-- A run of `k` continuing machine steps prefixes a fuelled run. -/
private theorem MReach.iterFuel : ∀ {k : Nat} {m m' : Machine P (Runtime.ofPure P) Hdr}
    {s s' : MState P (Runtime.ofPure P)}, MReach π mode chk k (m, s) (m', s') → ∀ n,
      iterFuel (Machine.step (Runtime.ofPure P) π mode chk) (k + n) m s =
        iterFuel (Machine.step (Runtime.ofPure P) π mode chk) n m' s'
  | 0, _, _, _, _, h, n => by cases h; simp
  | k + 1, m, m', s, s', ⟨m1, s1, he, hr⟩, n => by
    rw [Nat.add_right_comm, iterFuel_succ, he]
    exact MReach.iterFuel hr n

/-- A machine whose active configuration has no relational step, and whose active command is
    not a body-mode call of a callee that is not opaque, is stuck. -/
private theorem step_stuck_of_noStep (m : Machine P (Runtime.ofPure P) Hdr)
    (hwf : WellFormedSemanticEvalVar (P := P) m.cur.toConfig.getEnv.factory)
    (hnf : ¬ m.cur.toConfig.IsFinal)
    (hno : ∀ evs c', ¬ StepAnyE (mode.cmdRel π) m.cur.toConfig evs c')
    (hnc : mode = .body → ∀ n tyArgs args md ρ p,
      m.cur.toConfig.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = true)
    (s : MState P (Runtime.ofPure P)) :
    ∃ s', Machine.step (Runtime.ofPure P) π mode chk m s = some (.error .stuck, s') ∧
      s'.trace = s.trace := by
  have hs := MAnyConfig.step_sound π mode m.scope m.cur s hwf
  rw [Machine.step_nonFinal _ π mode chk m (MAnyConfig.nonFinal_of_not_final hnf)]
  simp only [Machine.advance, Machine.afterStep, Machine.push, M.bind_apply]
  revert hs
  rcases MAnyConfig.step (Runtime.ofPure P) π mode m.scope m.cur s with
    _ | ⟨_ | (⟨c', evs⟩ | ⟨n, tyArgs, args, md, ρ⟩), s1⟩
  · exact False.elim
  · rename_i e
    cases e with
    | stuck => exact fun ⟨_, _, ht⟩ => ⟨s1, rfl, ht⟩
    | _ => exact False.elim
  · exact fun ⟨h, _⟩ => absurd h (hno _ _)
  · rintro ⟨⟨hm, ha, hnop⟩, -, ht⟩
    cases hp : Calls.typeInstantiatedCallee π n tyArgs with
    | none =>
      refine ⟨s1, ?_, ht⟩
      simp only [hp]
      rfl
    | some p =>
      exact nomatch (hnop p hp).symm.trans
        (hnc hm n tyArgs args md _ p (MAnyConfig.active_toConfig ha).1 hp)

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- The machine start of a body is the reference configuration of its relational start. -/
private theorem bodyStart_ofEnv (b : Body P (CmdExt P)) (ρ : Env P) :
    bodyStart (Runtime.ofPure P) b (REnv.ofEnv ρ) = MAnyConfig.ofConfig (b.startConfig ρ) := by
  cases b <;> rfl

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- The relational active command of a configuration is at its environment. -/
private theorem activeCmd_getEnv {c : AnyConfig P (CmdExt P)} {cmd : CmdExt P} {ρ : Env P}
    (h : c.activeCmd = some (cmd, ρ)) : c.getEnv = ρ := by
  have := (MAnyConfig.active_toConfig (MAnyConfig.active_ofConfig h)).2
  rwa [MAnyConfig.toConfig_ofConfig] at this

/-- From a configuration whose active command is a call of a callee that is not opaque, the
    machine pushes the callee frame and reproduces a callee run. -/
private theorem pushRun {c c₁ : AnyConfig P (CmdExt P)} {n : String} {tyArgs : Option (List P.Ty)}
    {args : List (CallArg P)} {md : MetaData P} {ρ : Env P} {p : Procedure P (CmdExt P) Hdr}
    {σAO : SemanticStore P} {tr : List (Event P)}
    (ha : c.activeCmd = some (.call n tyArgs args md, ρ))
    (hπ : Calls.typeInstantiatedCallee π n tyArgs = some p) (hno : p.body.isOpaque = false)
    (hce : Calls.CallEntry ρ.factory ρ.store p args σAO)
    (hrun : ReflTransTrace (StepAnyE (EvalCmdExtE π)) (p.body.startConfig ⟨σAO, ρ.factory⟩) tr c₁)
    (frames : List (Frame P (Runtime.ofPure P) Hdr)) (scope : String)
    (s : MState P (Runtime.ofPure P)) :
    ∃ k s', MReachC π .body chk (1 + k) (⟨frames, scope, MAnyConfig.ofConfig c⟩, s)
      (⟨appendPending (⟨MAnyConfig.ofConfig c, scope, p, args, σAO,
          preEvents (Runtime.ofPure P) ρ.factory σAO md p⟩ :: frames) tr, n,
        MAnyConfig.ofConfig c₁⟩, s') ∧ s'.trace = s.trace := by
  have ha' := MAnyConfig.active_ofConfig ha
  have hpush := Machine.step_push π chk (m := ⟨frames, scope, MAnyConfig.ofConfig c⟩) ha' hπ hno
    (callEntryO_iff.2 hce)
  obtain ⟨k, s', h₂, ht⟩ := runSim π chk (fun h => ⟨h, cmdSim_all π chk h⟩) hrun
    ⟨MAnyConfig.ofConfig c, scope, p, args, σAO, preEvents (Runtime.ofPure P) ρ.factory σAO md p⟩
    frames n s
  refine ⟨k, s', MReachC.trans π .body chk (y := (_, s))
    ⟨s.oracle, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, _, s, ?_, rfl⟩ h₂, ht⟩
  rw [MState.withOracle_self, hpush]
  cases p.body <;> rfl

/-- A stuck body-mode configuration is reproduced by a machine run that ends stuck, from any
    state, with an extended oracle, at any frame stack; the trace is kept. -/
private theorem stuckSim {c : AnyConfig P (CmdExt P)} (h : StuckU π c) :
    WellFormedSemanticEvalVar (P := P) c.getEnv.factory →
    ∀ (frames : List (Frame P (Runtime.ofPure P) Hdr)) (scope : String)
      (s : MState P (Runtime.ofPure P)),
    ∃ k mst sst sfin, MReachC π .body chk k (⟨frames, scope, MAnyConfig.ofConfig c⟩, s) (mst, sst) ∧
      Machine.step (Runtime.ofPure P) π .body chk mst sst = some (.error .stuck, sfin) ∧
      sfin.trace = s.trace := by
  have hrefl : ∀ (x : Machine P (Runtime.ofPure P) Hdr × MState P (Runtime.ofPure P)),
      MReachC π .body chk 0 x x := fun x => ⟨x.2.oracle, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, rfl⟩
  induction h with
  | noStep hnc hnf hno =>
    intro hwf frames scope s
    obtain ⟨s', hs, ht⟩ := step_stuck_of_noStep π .body chk ⟨frames, scope, MAnyConfig.ofConfig _⟩
      (by rwa [MAnyConfig.toConfig_ofConfig]) (by rwa [MAnyConfig.toConfig_ofConfig])
      (by rwa [MAnyConfig.toConfig_ofConfig]) (fun _ => by rwa [MAnyConfig.toConfig_ofConfig]) s
    exact ⟨0, _, s, s', hrefl _, hs, ht⟩
  | noProc ha hπ =>
    intro _ frames scope s
    have ha' := MAnyConfig.active_ofConfig ha
    refine ⟨0, _, s, s, hrefl _, ?_, rfl⟩
    rw [Machine.step_nonFinal _ π .body chk _
      (MAnyConfig.nonFinal_of_not_final (MAnyConfig.not_final_of_active ha'))]
    simp only [Machine.advance, Machine.afterStep, Machine.push, M.bind_apply,
      MAnyConfig.step_active_call π scope _ (fun _ h => nomatch hπ.symm.trans h) s ha', hπ]
    rfl
  | @noEntry c n tyArgs args md ρ p ha hπ hne =>
    intro hwf frames scope s
    have ha' := MAnyConfig.active_ofConfig ha
    cases ho : p.body.isOpaque with
    | true =>
      have hno : ∀ evs c', ¬ StepAnyE (CallMode.body.cmdRel π) c evs c' := fun evs c' hst => by
        rcases StepAnyE.split hst with ⟨cmd, ρ', σ', ha2, hc, -⟩ | ⟨ha2, -⟩
        · rw [ha] at ha2
          cases ha2
          change EvalCmdExtE π _ _ _ _ _ at hc
          cases hc with
          | call_sem hπ' _ hentry => cases hπ.symm.trans hπ'; exact hne _ hentry
          | call_abstract_sem hπ' _ hentry => cases hπ.symm.trans hπ'; exact hne _ hentry
        · rw [ha] at ha2
          cases ha2
      obtain ⟨s', hs, ht⟩ := step_stuck_of_noStep π .body chk
        ⟨frames, scope, MAnyConfig.ofConfig c⟩ (by rwa [MAnyConfig.toConfig_ofConfig])
        (MAnyConfig.not_final_of_active ha') (by rwa [MAnyConfig.toConfig_ofConfig])
        (fun _ n' tyArgs' args' md' ρ' p' he hp' => by
          rw [MAnyConfig.toConfig_ofConfig, ha] at he
          cases he
          cases hπ.symm.trans hp'
          exact ho) s
      exact ⟨0, _, s, s', hrefl _, hs, ht⟩
    | false =>
    refine ⟨0, _, s, s, hrefl _, ?_, rfl⟩
    rw [Machine.step_nonFinal _ π .body chk _
      (MAnyConfig.nonFinal_of_not_final (MAnyConfig.not_final_of_active ha'))]
    simp only [Machine.advance, Machine.afterStep, Machine.push, M.bind_apply,
      MAnyConfig.step_active_call π scope _
        (fun q hq => Option.some.inj (hπ.symm.trans hq) ▸ ho) s ha', hπ,
      callEntry_eq, M.ofOption_apply]
    cases hce : callEntryO (Runtime.ofPure P) (REnv.ofEnv ρ).factory (REnv.ofEnv ρ).store p args
        with
    | none => rfl
    | some σAO => exact absurd (callEntryO_iff.1 hce) (hne σAO)
  | calleeStuck he hrun _ ih =>
    intro hwf frames scope s
    obtain ⟨n, tyArgs, args, md, ρ, p, σAO, ha, hπ, hno, hce, rfl⟩ := he
    obtain ⟨k₁, s₁, h₁, ht₁⟩ := pushRun π chk ha hπ hno hce hrun frames scope s
    have hs0 : (p.body.startConfig ⟨σAO, ρ.factory⟩).getEnv.factory = ρ.factory := by
      rw [startConfig_getEnv]
    have hwf1 : WellFormedSemanticEvalVar (P := P) _ :=
      (starAnyE_preserves_factory hrun ▸ hs0).symm ▸ (activeCmd_getEnv ha ▸ hwf)
    obtain ⟨k₂, mst, sst, sfin, h₂, hs, ht₂⟩ := ih hwf1 _ n s₁
    exact ⟨1 + k₁ + k₂, mst, sst, sfin, MReachC.trans π .body chk h₁ h₂, hs, ht₂.trans ht₁⟩
  | calleeExits he hrun =>
    intro _ frames scope s
    obtain ⟨n, tyArgs, args, md, ρ, p, σAO, ha, hπ, hno, hce, rfl⟩ := he
    obtain ⟨k₁, s₁, h₁, ht₁⟩ := pushRun π chk ha hπ hno hce hrun frames scope s
    exact ⟨1 + k₁, _, s₁, s₁, h₁, rfl, ht₁⟩
  | @exitFails c c₁ n tyArgs args md ρ p σAO tr σEnd ha hπ hnop hce hrun hend hno =>
    intro _ frames scope s
    obtain ⟨k₁, s₁, h₁, ht₁⟩ := pushRun π chk ha hπ hnop hce hrun frames scope s
    refine ⟨1 + k₁, _, s₁, s₁, h₁, ?_, ht₁⟩
    have ha' := MAnyConfig.active_ofConfig ha
    have hnone : callExitO (Runtime.ofPure P) ρ.factory ρ.store p args σEnd = none := by
      cases hcx : callExitO (Runtime.ofPure P) ρ.factory ρ.store p args σEnd with
      | none => rfl
      | some σ' => exact absurd (callExitO_iff.1 hcx) (hno σ')
    rcases c₁ with (_ | _ | ⟨ρ'⟩ | _ | _ | _) | (_ | _ | ⟨ρ'⟩) <;> try exact hend.elim
    · cases hend
      show Machine.pop (Runtime.ofPure P) chk _ _ _ s₁ = _
      simp only [Machine.pop, M.bind_apply, M.ofOption_apply, ha', callExit_eq]
      have hnone' : callExitO (Runtime.ofPure P) (REnv.ofEnv ρ).factory (REnv.ofEnv ρ).store p args
          (REnv.ofEnv ρ').store = none := hnone
      simp only [hnone']
    · cases hend
      show Machine.pop (Runtime.ofPure P) chk _ _ _ s₁ = _
      simp only [Machine.pop, M.bind_apply, M.ofOption_apply, ha', callExit_eq]
      have hnone' : callExitO (Runtime.ofPure P) (REnv.ofEnv ρ).factory (REnv.ofEnv ρ).store p args
          (RStore.project σAO (REnv.ofEnv ρ').store) = none := hnone
      simp only [hnone']

/-- A machine position from which the relational run diverges: at top level by `DivergesC`, inside
    a callee in body mode by `DivergesU`. -/
@[expose] def DivPos (x : Machine P (Runtime.ofPure P) Hdr × MState P (Runtime.ofPure P)) : Prop :=
  (x.1.frames = [] ∧ DivergesC π mode chk x.1.cur.toConfig) ∨
  (x.1.frames ≠ [] ∧ mode = .body ∧ DivergesU π x.1.cur.toConfig)

/-- From a diverging position, the machine reaches another diverging position in at least one
    step, with an extended oracle. -/
theorem divPos_step {x : Machine P (Runtime.ofPure P) Hdr × MState P (Runtime.ofPure P)}
    (h : DivPos π mode chk x) :
    ∃ y, DivPos π mode chk y ∧ ∃ k, MReachC π mode chk (k + 1) x y := by
  obtain ⟨⟨frames, scope, cur⟩, s⟩ := x
  obtain ⟨c, rfl⟩ : ∃ c, cur = MAnyConfig.ofConfig c := ⟨_, (MAnyConfig.ofConfig_toConfig cur).symm⟩
  rcases h with ⟨hf, hd⟩ | ⟨hf, hm, hd⟩
  · dsimp only at hf hd
    subst hf
    rw [MAnyConfig.toConfig_ofConfig, DivergesC] at hd
    rcases hd with ⟨evs, c', hst, hp, hd'⟩ |
      ⟨hm, c₀, ⟨n, tyArgs, args, md, ρ, p, σAO, ha, hπ, hno, hce, rfl⟩, hd'⟩
    · obtain ⟨ω, k, mpre, spre, smid, hag, hr, hs, ht⟩ :=
        topStep_sim π mode chk hst scope s
      refine ⟨(⟨[], scope, MAnyConfig.ofConfig c'⟩, { smid with trace := smid.trace ++ evs }),
        .inl ⟨rfl, by rwa [MAnyConfig.toConfig_ofConfig]⟩, k, ω, hag,
        MReach.trans π mode chk hr ⟨_, _, ?_, rfl⟩⟩
      rw [hs]
      simp only [deliver, M.map_apply, M.bind_apply, commit_pass chk hp smid]
      rfl
    · subst hm
      obtain ⟨k, s', h₁, -⟩ := pushRun π chk ha hπ hno hce (.refl _) [] scope s
      exact ⟨_, .inr ⟨by simp [appendPending], rfl, by rwa [MAnyConfig.toConfig_ofConfig]⟩, k,
        Nat.add_comm 1 k ▸ h₁⟩
  · dsimp only at hf hm hd
    subst hm
    obtain ⟨fr, rest, rfl⟩ : ∃ fr rest, frames = fr :: rest := by
      cases frames with
      | nil => exact absurd rfl hf
      | cons fr rest => exact ⟨fr, rest, rfl⟩
    rw [MAnyConfig.toConfig_ofConfig, DivergesU] at hd
    rcases hd with ⟨evs, c', hst, hd'⟩ |
      ⟨c₀, ⟨n, tyArgs, args, md, ρ, p, σAO, ha, hπ, hno, hce, rfl⟩, hd'⟩
    · rcases StepAnyE.split hst with ⟨cmd, ρ, σ', ha, hc, hp⟩ | ⟨ha, hR⟩
      · obtain ⟨k, s', h₁, -⟩ := CmdSim.callee π chk (cmdSim_all π chk hc) (fr := fr)
          (rest := rest) (scope := scope) (MAnyConfig.active_ofConfig ha) s
        exact ⟨_, .inr ⟨by simp [appendPending], rfl, by rwa [MAnyConfig.toConfig_ofConfig]⟩, k,
          hp ▸ h₁⟩
      · obtain ⟨ω, s1, hag, heq, -⟩ := advance_of_step π .body chk
          ⟨fr :: rest, scope, MAnyConfig.ofConfig c⟩
          (by rw [MAnyConfig.toConfig_ofConfig]; exact hR _)
          (fun _ n tyArgs args md ρ p he => by
            rw [MAnyConfig.toConfig_ofConfig, ha] at he; cases he) s
        exact ⟨(⟨appendPending (fr :: rest) evs, scope, MAnyConfig.ofConfig c'⟩, s1),
          .inr ⟨by simp [appendPending], rfl, by rwa [MAnyConfig.toConfig_ofConfig]⟩, 0, ω, hag,
          _, _, by rw [heq, deliver_cons], rfl⟩
    · obtain ⟨k, s', h₁, -⟩ := pushRun π chk ha hπ hno hce (.refl _) (fr :: rest) scope s
      exact ⟨_, .inr ⟨by simp [appendPending], rfl, by rwa [MAnyConfig.toConfig_ofConfig]⟩, k,
        Nat.add_comm 1 k ▸ h₁⟩

/-- An infinite chain of diverging positions, each reached from the previous one. -/
@[expose] noncomputable def divChain (x₀ : {x // DivPos π mode chk x}) :
    Nat → {x // DivPos π mode chk x}
  | 0 => x₀
  | n + 1 => ⟨Classical.choose (divPos_step π mode chk (divChain x₀ n).2),
      (Classical.choose_spec (divPos_step π mode chk (divChain x₀ n).2)).1⟩

/-- Each position of the chain reaches the next one in at least one step, under an oracle
    extension. -/
private theorem divChain_step (x₀ : {x // DivPos π mode chk x}) (n : Nat) :
    ∃ k, MReachC π mode chk (k + 1) (divChain π mode chk x₀ n).1 (divChain π mode chk x₀ (n + 1)).1
        :=
  (Classical.choose_spec (divPos_step π mode chk (divChain π mode chk x₀ n).2)).2

/-- Along the chain, visit counts grow and oracles agree below earlier visit counts. -/
private theorem divChain_agree (x₀ : {x // DivPos π mode chk x}) (n : Nat) : ∀ d, ∀ site,
    ((divChain π mode chk x₀ n).1.2.visits site ≤ (divChain π mode chk x₀ (n + d)).1.2.visits site)
        ∧
    ∀ i, i < (divChain π mode chk x₀ n).1.2.visits site →
      (divChain π mode chk x₀ (n + d)).1.2.oracle.value site i =
        (divChain π mode chk x₀ n).1.2.oracle.value site i ∧
      (divChain π mode chk x₀ (n + d)).1.2.oracle.branch site i =
        (divChain π mode chk x₀ n).1.2.oracle.branch site i := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ d ih =>
    intro site
    obtain ⟨k, ω, hag, hr⟩ := divChain_step π mode chk x₀ (n + d)
    rw [show n + (d + 1) = n + d + 1 by omega]
    generalize (divChain π mode chk x₀ (n + d + 1)).1 = y at hr ⊢
    generalize (divChain π mode chk x₀ (n + d)).1 = x at hr hag ih
    obtain ⟨mx, sx⟩ := x
    obtain ⟨my, sy⟩ := y
    obtain ⟨hmono, horc, -⟩ := MReach.local π mode chk hr
    refine ⟨Nat.le_trans (ih site).1 (hmono site), fun i hi => ?_⟩
    have h1 := hag.2.2 site i (Nat.lt_of_lt_of_le hi (ih site).1)
    have h2 := (ih site).2 i hi
    rw [horc]
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The limit oracle of the chain: at each site and visit, the choice of some chain position whose
    visit counts cover that visit, and the start's choice at visits no position covers. -/
@[expose] noncomputable def divLimit (x₀ : {x // DivPos π mode chk x}) : Oracle P (Runtime.ofPure
    P) :=
  open Classical in
  { value := fun site i =>
      if h : ∃ n, i < (divChain π mode chk x₀ n).1.2.visits site then
        (divChain π mode chk x₀ (Classical.choose h)).1.2.oracle.value site i
      else x₀.1.2.oracle.value site i
    branch := fun site i =>
      if h : ∃ n, i < (divChain π mode chk x₀ n).1.2.visits site then
        (divChain π mode chk x₀ (Classical.choose h)).1.2.oracle.branch site i
      else x₀.1.2.oracle.branch site i }

/-- The limit oracle agrees with the oracle of every chain position below that position's visit
    counts. -/
private theorem divLimit_agree (x₀ : {x // DivPos π mode chk x}) (n : Nat) (site : Site P) (i : Nat)
    (hi : i < (divChain π mode chk x₀ n).1.2.visits site) :
    (divLimit π mode chk x₀).value site i = (divChain π mode chk x₀ n).1.2.oracle.value site i ∧
    (divLimit π mode chk x₀).branch site i = (divChain π mode chk x₀ n).1.2.oracle.branch site i :=
        by
  have h : ∃ n, i < (divChain π mode chk x₀ n).1.2.visits site := ⟨n, hi⟩
  have hN := Classical.choose_spec h
  have key : ∀ a b, a ≤ b → i < (divChain π mode chk x₀ a).1.2.visits site →
      (divChain π mode chk x₀ b).1.2.oracle.value site i =
          (divChain π mode chk x₀ a).1.2.oracle.value site i ∧
        (divChain π mode chk x₀ b).1.2.oracle.branch site i =
          (divChain π mode chk x₀ a).1.2.oracle.branch site i := fun a b hab ha => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (divChain_agree π mode chk x₀ a d site).2 i ha
  have h1 := key (Classical.choose h) (max (Classical.choose h) n) (Nat.le_max_left _ _) hN
  have h2 := key n (max (Classical.choose h) n) (Nat.le_max_right _ _) hi
  simp only [divLimit, h, ↓reduceDIte]
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- Under the limit oracle, the start of the chain reaches its `n`-th position in at least `n`
    machine steps. -/
private theorem divLimit_reach (x₀ : {x // DivPos π mode chk x}) : ∀ n, ∃ K, n ≤ K ∧
    MReach π mode chk K (x₀.1.1, x₀.1.2.withOracle (divLimit π mode chk x₀))
      ((divChain π mode chk x₀ n).1.1,
        (divChain π mode chk x₀ n).1.2.withOracle (divLimit π mode chk x₀))
  | 0 => ⟨0, Nat.le_refl _, rfl⟩
  | n + 1 => by
    obtain ⟨K, hK, hr⟩ := divLimit_reach x₀ n
    obtain ⟨k, ω, hag, hs⟩ := divChain_step π mode chk x₀ n
    have hagn := fun site i hi => divLimit_agree π mode chk x₀ (n + 1) site i hi
    generalize (divChain π mode chk x₀ (n + 1)).1 = y at hs hagn ⊢
    generalize (divChain π mode chk x₀ n).1 = x at hr hag hs
    obtain ⟨mx, sx⟩ := x
    obtain ⟨my, sy⟩ := y
    obtain ⟨-, horc, hloc⟩ := MReach.local π mode chk hs
    have hs' := hloc (sx.withOracle (divLimit π mode chk x₀)) ⟨rfl, rfl, fun site i hi => by
      have h := hagn site i hi
      simp only [MState.withOracle] at horc ⊢
      rw [← horc]
      exact h⟩
    exact ⟨K + (k + 1), by omega, MReach.trans π mode chk hr hs'⟩

/-- A diverging position diverges under the limit oracle of its chain: no fuelled run
    finishes. -/
private theorem divPos_iterFuel (x₀ : {x // DivPos π mode chk x}) (fuel : Nat) :
    iterFuel (Machine.step (Runtime.ofPure P) π mode chk) fuel x₀.1.1
      (x₀.1.2.withOracle (divLimit π mode chk x₀)) = none := by
  obtain ⟨K, hK, hr⟩ := divLimit_reach π mode chk x₀ fuel
  have he := MReach.iterFuel π mode chk hr 0
  rw [Nat.add_zero] at he
  cases hf : iterFuel (Machine.step (Runtime.ofPure P) π mode chk) fuel x₀.1.1
    (x₀.1.2.withOracle (divLimit π mode chk x₀)) with
  | none => rfl
  | some r => exact absurd (he.symm.trans (iterFuel_mono hK hf)) (by simp [iterFuel])

/-- A fuelled run whose first step raises an error ends with that error. -/
private theorem iterFuel_one_error {σ ε κ α β : Type w} {f : α → M σ ε κ (α ⊕ β)} {a : α} {s s' : σ}
    {e : Exit ε κ} (h : f a s = some (.error e, s')) : iterFuel f 1 a s = some (.error e, s') := by
  rw [iterFuel_succ, h]

/-- A fuelled run whose first step returns a result ends with that result. -/
private theorem iterFuel_one_inr {σ ε κ α β : Type w} {f : α → M σ ε κ (α ⊕ β)} {a : α} {s s' : σ}
    {b : β} (h : f a s = some (.ok (.inr b), s')) : iterFuel f 1 a s = some (.ok b, s') := by
  rw [iterFuel_succ, h]

omit [HasBoolOps P] in
/-- If the top-level machine of `c₀` reaches, under an oracle extension of the initial state of
    `ω₀`, a machine whose next fuelled step ends with `r`, then some oracle's run observes
    `r`. -/
private theorem obs_of_reachC {scope : String} {c₀ : AnyConfig P (CmdExt P)}
    {ω₀ : Oracle P (Runtime.ofPure P)} {k : Nat} {m' : Machine P (Runtime.ofPure P) Hdr}
    {s' : MState P (Runtime.ofPure P)}
    {r : Except (Exit PEmpty (Event P)) (Outcome P (Runtime.ofPure P)) × MState P (Runtime.ofPure
        P)}
    {o : Obs P}
    (hr : MReachC π mode chk k (⟨[], scope, MAnyConfig.ofConfig c₀⟩, MState.init ω₀) (m', s'))
    (hs : iterFuel (Machine.step (Runtime.ofPure P) π mode chk) 1 m' s' = some r)
    (ho : Obs.ofRun (some r) = o) :
    ∃ ω : Oracle P (Runtime.ofPure P),
      Obs.ofRun (denote (Runtime.ofPure P) π mode chk scope (MAnyConfig.ofConfig c₀) (MState.init
          ω)) = o := by
  obtain ⟨ω, -, hr⟩ := hr
  exact ⟨ω, (congrArg Obs.ofRun ((iter_eq_some_iff _ _ _ _).2
    ⟨k + 1, (MReach.iterFuel π mode chk hr 1).trans hs⟩)).trans ho⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- A top-level delivery whose commit raises an error raises it. -/
private theorem deliver_top_error {evs : List (Event P)} {scope : String}
    {c : MAnyConfig P (Runtime.ofPure P) (CmdExt P)} {s s' : MState P (Runtime.ofPure P)}
    {e : Exit PEmpty (Event P)} (h : commit (Runtime.ofPure P) chk evs s = some (.error e, s')) :
    (Sum.inl (β := Outcome P (Runtime.ofPure P)) <$>
      deliver (Runtime.ofPure P) chk evs (⟨[], scope, c⟩ : Machine P (Runtime.ofPure P) Hdr)) s =
      some (.error e, s') := by
  rw [M.map_apply]
  simp only [deliver]
  rw [M.bind_apply, h]

/-- **relational ⇒ monadic (completeness).** Every relational observation is the observation of the
    monadic run for some oracle. -/
theorem denote_complete (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (chk : Event P → Bool) (scope : String) (c₀ : AnyConfig P (CmdExt P)) (o : Obs P)
    (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory)
    (h : RelObs π mode chk c₀ o) :
    ∃ ω : Oracle P (Runtime.ofPure P),
      Obs.ofRun (denote (Runtime.ofPure P) π mode chk scope (MAnyConfig.ofConfig c₀) (MState.init
          ω)) = o := by
  have ω₀ : Oracle P (Runtime.ofPure P) := ⟨fun _ _ => HasBool.ttVal c₀.getEnv.factory, fun _ _ =>
      true⟩
  cases h with
  | normal hrun hterm hp =>
    obtain ⟨k, s', hr, htr⟩ := topRun_sim π mode chk hrun hp scope (MState.init ω₀)
    rename_i c _
    rcases c with (_ | _ | ρ' | _ | _ | _) | (_ | _ | ρ') <;>
      simp only [AnyConfig.TerminalAt] at hterm <;> subst hterm <;>
      exact obs_of_reachC π mode chk hr (iterFuel_one_inr rfl) (by simp [Obs.ofRun, htr,
          MState.init])
  | exiting hrun hp =>
    obtain ⟨k, s', hr, htr⟩ := topRun_sim π mode chk hrun hp scope (MState.init ω₀)
    exact obs_of_reachC π mode chk hr (iterFuel_one_inr rfl) (by simp [Obs.ofRun, htr, MState.init])
  | failed hrun hp hst hpre ha =>
    obtain ⟨k, s₁, hr, htr⟩ := topRun_sim π mode chk hrun hp scope (MState.init ω₀)
    obtain ⟨ω', k', mpre, spre, smid, hag, hr', hstep, htr'⟩ := topStep_sim π mode chk hst scope s₁
    exact obs_of_reachC π mode chk (hr.trans π mode chk ⟨ω', hag, hr'⟩)
      (iterFuel_one_error (hstep.trans (deliver_top_error chk (commit_failed chk hpre ha smid))))
      (by simp [Obs.ofRun, htr', htr, MState.init])
  | failedCheck hrun hp hst hpre ha =>
    obtain ⟨k, s₁, hr, htr⟩ := topRun_sim π mode chk hrun hp scope (MState.init ω₀)
    obtain ⟨ω', k', mpre, spre, smid, hag, hr', hstep, htr'⟩ := topStep_sim π mode chk hst scope s₁
    exact obs_of_reachC π mode chk (hr.trans π mode chk ⟨ω', hag, hr'⟩)
      (iterFuel_one_error (hstep.trans
        (deliver_top_error chk (commit_failedCheck chk hpre ha smid))))
      (by simp [Obs.ofRun, htr', htr, MState.init])
  | blocked hrun hp hst hpre ha =>
    obtain ⟨k, s₁, hr, htr⟩ := topRun_sim π mode chk hrun hp scope (MState.init ω₀)
    obtain ⟨ω', k', mpre, spre, smid, hag, hr', hstep, htr'⟩ := topStep_sim π mode chk hst scope s₁
    exact obs_of_reachC π mode chk (hr.trans π mode chk ⟨ω', hag, hr'⟩)
      (iterFuel_one_error (hstep.trans (deliver_top_error chk (commit_blocked chk hpre ha smid))))
      (by simp [Obs.ofRun, htr', htr, MState.init])
  | stuck hrun hp hst =>
    obtain ⟨k, s₁, hr, htr⟩ := topRun_sim π mode chk hrun hp scope (MState.init ω₀)
    cases mode with
    | body =>
      obtain ⟨k', mst, sst, sfin, hr', hstep, htr'⟩ :=
        stuckSim π chk (hst : StuckU π _) (starAnyE_preserves_factory hrun ▸ hwf) [] scope s₁
      exact obs_of_reachC π .body chk (hr.trans π .body chk hr') (iterFuel_one_error hstep)
        (by simp [Obs.ofRun, htr', htr, MState.init])
    | contract =>
      obtain ⟨hnf, hno⟩ := hst
      obtain ⟨s'', hstep, htr'⟩ := step_stuck_of_noStep π .contract chk
        ⟨[], scope, MAnyConfig.ofConfig _⟩
        (by rw [MAnyConfig.toConfig_ofConfig]; exact starAnyE_preserves_factory hrun ▸ hwf)
        (by rw [MAnyConfig.toConfig_ofConfig]; exact hnf)
        (by rw [MAnyConfig.toConfig_ofConfig]; exact hno) (fun h => nomatch h) s₁
      exact obs_of_reachC π .contract chk hr (iterFuel_one_error hstep)
        (by simp [Obs.ofRun, htr', htr, MState.init])
  | diverges hd =>
    let x₀ : {x // DivPos π mode chk x} := ⟨(⟨[], scope, MAnyConfig.ofConfig c₀⟩, MState.init ω₀),
      .inl ⟨rfl, by rw [MAnyConfig.toConfig_ofConfig]; exact hd⟩⟩
    have hn : denote (Runtime.ofPure P) π mode chk scope (MAnyConfig.ofConfig c₀)
        (MState.init (divLimit π mode chk x₀)) = none :=
      (iter_eq_none_iff _ _ _).2 (divPos_iterFuel π mode chk x₀)
    exact ⟨_, by rw [hn]; rfl⟩

end -- public section

end Imperative.Monadic
