/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.StepSound

/-! # Soundness of the monadic semantics (monadic ⇒ relational)

The machine invariant `MInv` relates a monadic machine to the reference relations: each frame
records the callee run since its entry, and the bottom configuration is reached from the start
configuration with the committed trace, whose checks pass. Every machine step keeps it
(`Machine.step_sound`), so every finished run observes a relational observation
(`run_sound`). A diverging run either returns infinitely often to top level, each return a
relational step with passing checks, or enters a callee that never returns
(`divergesC_of_machine`, `divergesU_of_machine`).

Key theorems: `denote_sound` (both call modes) and its body-mode instance `denote_sound_body`,
each for every `P`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u

variable {P : PureExpr.{u}} [HasBool P] [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty]

/-- One step is a traced run with the step's events. -/
theorem rtt_single {A E : Type _} {r : A → List E → A → Prop} {x y : A} {evs : List E}
    (h : r x evs y) : ReflTransTrace r x evs y := by
  simpa using ReflTransTrace.step _ _ _ _ _ h (.refl _)

section MachineSound
variable [HasOldIdent P] [HasBoolOps P] [HasFvars P] {Hdr : Type}
  [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  (π : String → Option (Procedure P (CmdExt P) Hdr))

omit [HasBool P] [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P]
    [HasFvars P] in
/-- A body starts in its entry environment. -/
theorem startConfig_getEnv (b : Body P (CmdExt P)) (ρ : Env P) :
    (b.startConfig ρ).getEnv = ρ := by
  cases b <;> rfl

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A body-mode run of a body that is not opaque from its start configuration to a body end is a
    `BigStepE` run. -/
private theorem bigStepE_of_run {b : Body P (CmdExt P)} (hb : b.isOpaque = false) {ρ : Env P}
    {tr : Trace P} {c₁ : AnyConfig P (CmdExt P)}
    (h : ReflTransTrace (StepAnyE (EvalCmdExtE π)) (b.startConfig ρ) tr c₁)
    {σEnd : SemanticStore P} (hend : BodyEnd ρ.store c₁ σEnd) : BigStepE π b ρ σEnd tr := by
  cases b with
  | abstract => cases hb
  | structured ss =>
    obtain ⟨c', rfl, hr⟩ := starAnyE_stmt h
    cases c' with
    | terminal ρ' =>
      cases hend
      exact .structured hr
    | _ => exact hend.elim
  | cfg g =>
    obtain ⟨c', rfl, hr⟩ := starAnyE_cfg h
    cases c' with
    | terminal ρ' =>
      cases hend
      exact .cfg hr
    | _ => exact hend.elim

/-- Frame `fr` is the frame of a call its caller configuration is running, whose callee is not
    opaque, and the callee has run from its entry configuration to `cur`; its pending events are
    the call's precondition events followed by the callee's trace. -/
@[expose] def FrameOK (fr : Frame P (Runtime.ofPure P) Hdr) (cur : MAnyConfig P (Runtime.ofPure P)
    (CmdExt P)) :
    Prop :=
  ∃ n tyArgs md ρc tr, fr.caller.active = some (.call n tyArgs fr.callArgs md, ρc) ∧
    Calls.typeInstantiatedCallee π n tyArgs = some fr.proc ∧ fr.proc.body.isOpaque = false ∧
    Calls.CallEntry ρc.factory ρc.store fr.proc fr.callArgs fr.entry ∧
    ReflTransTrace (StepAnyE (EvalCmdExtE π))
      (fr.proc.body.startConfig ⟨fr.entry, ρc.factory⟩) tr cur.toConfig ∧
    fr.pending = preEvents (Runtime.ofPure P) ρc.factory fr.entry md fr.proc ++ tr

/-- Every frame is `FrameOK` for the configuration above it, and the bottom frame's caller (or
    `cur` when there are no frames) is `top`. -/
@[expose] def FramesOK : List (Frame P (Runtime.ofPure P) Hdr) → MAnyConfig P (Runtime.ofPure P)
    (CmdExt P) →
    MAnyConfig P (Runtime.ofPure P) (CmdExt P) → Prop
  | [], cur, top => top = cur
  | fr :: rest, cur, top => FrameOK π fr cur ∧ FramesOK rest fr.caller top

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- The callee of a well-formed frame was entered from its caller, and has run from its entry
    configuration to the configuration above the frame. -/
private theorem FrameOK.calleeEntry {fr : Frame P (Runtime.ofPure P) Hdr}
    {cur : MAnyConfig P (Runtime.ofPure P) (CmdExt P)} (h : FrameOK π fr cur) :
    ∃ tr, CalleeEntry π fr.caller.toConfig
        (fr.proc.body.startConfig ⟨fr.entry, (fr.caller.toConfig.getEnv).factory⟩) ∧
      ReflTransTrace (StepAnyE (EvalCmdExtE π))
        (fr.proc.body.startConfig ⟨fr.entry, (fr.caller.toConfig.getEnv).factory⟩) tr cur.toConfig
            := by
  obtain ⟨n, tyArgs, md, ρc, tr, hact, hp, hno, hce, hrun, -⟩ := h
  obtain ⟨hact', henv⟩ := MAnyConfig.active_toConfig hact
  rw [henv]
  exact ⟨tr, ⟨n, tyArgs, fr.callArgs, md, ρc.toEnv, fr.proc, fr.entry, hact', hp, hno, hce, rfl⟩,
    hrun⟩

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A stuck configuration above well-formed frames makes the bottom caller stuck. -/
private theorem stuck_lift : ∀ {frames : List (Frame P (Runtime.ofPure P) Hdr)}
    {x top : MAnyConfig P (Runtime.ofPure P) (CmdExt P)},
    FramesOK π frames x top → StuckU π x.toConfig → StuckU π top.toConfig
  | [], _, _, h, hs => h ▸ hs
  | fr :: rest, _, _, ⟨hfr, hrest⟩, hs => by
    obtain ⟨tr, he, hrun⟩ := hfr.calleeEntry
    exact stuck_lift hrest (.calleeStuck he hrun hs)

variable (mode : CallMode) (chk : Event P → Bool) (c₀ : AnyConfig P (CmdExt P))

/-- The machine invariant: the frames are well formed over a top-level configuration that the
    reference relation reaches from `c₀` with the committed trace, which passes its checks; the
    active configuration keeps `c₀`'s factory; contract mode has no frames. -/
structure MInv (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P)) : Prop where
  top : ∃ t, FramesOK π m.frames m.cur t ∧
    ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ s.trace t.toConfig ∧ ChecksPass chk s.trace
  fac : m.cur.toConfig.getEnv.factory = c₀.getEnv.factory
  contract : mode = .contract → m.frames = []

/-- The meaning of a machine step result: the invariant for a continuing machine, a relational
    observation for a finished run. -/
@[expose] def SoundRes (Q : Machine P (Runtime.ofPure P) Hdr → MState P (Runtime.ofPure P) → Prop) :
    Option (Except (Exit PEmpty.{u + 1} (Event P))
      (Machine P (Runtime.ofPure P) Hdr ⊕ Outcome P (Runtime.ofPure P)) ×
        MState P (Runtime.ofPure P)) → Prop
  | some (.ok (.inl m'), s') => MInv π mode chk c₀ m' s' ∧ Q m' s'
  | some (.ok (.inr o), s') => RelObs π mode chk c₀ (Obs.ofRun (some (.ok o, s')))
  | some (.error e, s') => RelObs π mode chk c₀ (Obs.ofRun (some (.error e, s')))
  | none => False

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- `SoundRes` is monotone in the description of continuing machines. -/
private theorem SoundRes.mono
    {Q Q' : Machine P (Runtime.ofPure P) Hdr → MState P (Runtime.ofPure P) → Prop}
    (hQ : ∀ m s, Q m s → Q' m s) :
    ∀ {r}, SoundRes π mode chk c₀ Q r → SoundRes π mode chk c₀ Q' r
  | some (.ok (.inl _), _), ⟨h, hq⟩ => ⟨h, hQ _ _ hq⟩
  | some (.ok (.inr _), _), h => h
  | some (.error _, _), h => h

/-- The effect of a delivery on the trace: committed and checked at top level, unchanged inside
    a callee. -/
@[expose] def TraceDesc (frames : List (Frame P (Runtime.ofPure P) Hdr)) (s s' : MState P
    (Runtime.ofPure P))
    (evs : List (Event P)) : Prop :=
  match frames with
  | [] => s'.trace = s.trace ++ evs ∧ ChecksPass chk evs
  | _ :: _ => s'.trace = s.trace

/-- The skeleton of a frame: everything but its pending events. -/
@[expose] def Frame.skel (fr : Frame P (Runtime.ofPure P) Hdr) :=
  (fr.caller, fr.callerScope, fr.proc, fr.callArgs, fr.entry)

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Delivering the events of a relational step keeps the machine invariant, commits and checks
    them at top level, and keeps them pending inside a callee. -/
private theorem deliver_sound (frames : List (Frame P (Runtime.ofPure P) Hdr)) (scope : String)
    (x cur' : MAnyConfig P (Runtime.ofPure P) (CmdExt P)) (evs : List (Event P))
    (s : MState P (Runtime.ofPure P)) (t : MAnyConfig P (Runtime.ofPure P) (CmdExt P))
    (hfr : FramesOK π frames x t)
    (htop : ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ s.trace t.toConfig)
    (hcp : ChecksPass chk s.trace)
    (hstep : StepAnyE (mode.cmdRel π) x.toConfig evs cur'.toConfig)
    (hfac : cur'.toConfig.getEnv.factory = c₀.getEnv.factory)
    (hcon : mode = .contract → frames = []) :
    SoundRes π mode chk c₀ (fun m'' s'' => m''.frames.map Frame.skel = frames.map Frame.skel ∧
        m''.cur = cur' ∧ TraceDesc chk frames s s'' evs)
      ((Sum.inl <$> deliver (Runtime.ofPure P) chk evs ⟨frames, scope, cur'⟩ :
        MachM (Runtime.ofPure P) (Machine P (Runtime.ofPure P) Hdr ⊕ Outcome P (Runtime.ofPure P)))
        s) := by
  rw [M.map_apply]
  cases frames with
  | nil =>
    cases hfr
    simp only [deliver, M.bind_apply]
    have hc := commit_res chk evs s
    revert hc
    rcases commit (Runtime.ofPure P) chk evs s with _ | ⟨_ | _, s'⟩
    · exact id
    · rename_i e
      cases e with
      | failed =>
        rintro ⟨pre, post, e, rfl, hp, hasn, ha, ht⟩
        show RelObs π mode chk c₀ (.failed s'.trace)
        rw [ht, ← List.append_assoc]
        cases e with
        | assert a => exact .failed htop hcp hstep hp ha
        | check a => exact .failedCheck htop hcp hstep hp ha
        | assume a | cover a => cases hasn
      | blocked =>
        rintro ⟨pre, post, a, rfl, hp, ha, ht⟩
        show RelObs π mode chk c₀ (.blocked s'.trace)
        rw [ht, ← List.append_assoc]
        exact .blocked htop hcp hstep hp ha
      | _ => exact fun h => False.elim h
    · rintro ⟨hp, rfl⟩
      refine ⟨⟨⟨cur', rfl, ReflTransTrace.trans _ htop (rtt_single hstep), ?_⟩,
        hfac, fun _ => rfl⟩, rfl, rfl, rfl, hp⟩
      intro e he hc
      rcases List.mem_append.1 he with he | he
      · exact hcp e he hc
      · exact hp e (by simpa using he) hc
  | cons fr rest =>
    obtain ⟨⟨n, tyArgs, md, ρc, tr, hact, hp, hno, hce, hrun, hpend⟩, hrest⟩ := hfr
    have hbody : mode = .body := by
      cases mode with
      | body => rfl
      | contract => cases hcon rfl
    subst hbody
    refine ⟨⟨⟨t, ⟨⟨n, tyArgs, md, ρc, tr ++ evs, hact, hp, hno, hce,
      ReflTransTrace.trans _ hrun (rtt_single hstep), ?_⟩, hrest⟩, htop, hcp⟩,
      hfac, nofun⟩, rfl, rfl, rfl⟩
    simp [hpend]

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Returning from the innermost call is a relational call step of its caller, or a stuck
    caller when the call exit fails. -/
private theorem pop_sound (fr : Frame P (Runtime.ofPure P) Hdr)
    (rest : List (Frame P (Runtime.ofPure P) Hdr))
    (cur : MAnyConfig P (Runtime.ofPure P) (CmdExt P)) (σEnd : RStore P (Runtime.ofPure P))
    (s : MState P (Runtime.ofPure P)) (t : MAnyConfig P (Runtime.ofPure P) (CmdExt P))
    (hfr : FrameOK π fr cur) (hrest : FramesOK π rest fr.caller t)
    (htop : ReflTransTrace (StepAnyE (mode.cmdRel π)) c₀ s.trace t.toConfig)
    (hcp : ChecksPass chk s.trace) (hend : BodyEnd fr.entry cur.toConfig σEnd)
    (hfac : cur.toConfig.getEnv.factory = c₀.getEnv.factory)
    (hcon : mode = .contract → fr :: rest = []) :
    SoundRes π mode chk c₀ (fun m' s' => ∃ evs, m'.frames.map Frame.skel = rest.map Frame.skel ∧
        StepAnyE (EvalCmdExtE π) fr.caller.toConfig evs m'.cur.toConfig ∧
        TraceDesc chk rest s s' evs)
      (Machine.pop (Runtime.ofPure P) chk fr rest σEnd s) := by
  have hbody : mode = .body := by
    cases mode with
    | body => rfl
    | contract => cases hcon rfl
  subst hbody
  obtain ⟨n, tyArgs, md, ρc, tr, hact, hp, hno, hce, hrun, hpend⟩ := hfr
  have hfacc : ρc.factory = c₀.getEnv.factory :=
    (congrArg Env.factory (startConfig_getEnv fr.proc.body _)).symm.trans
      ((starAnyE_preserves_factory hrun).trans hfac)
  simp only [Machine.pop, M.bind_apply, M.ofOption_apply, hact, callExit_eq]
  cases hcx : callExitO (Runtime.ofPure P) ρc.factory ρc.store fr.proc fr.callArgs σEnd with
  | none =>
    refine .stuck htop hcp (stuck_lift π hrest (.exitFails (MAnyConfig.active_toConfig hact).1 hp
      hno hce hrun hend fun σ' h => ?_))
    cases hcx.symm.trans (callExitO_iff.2 h)
  | some σ' =>
    have hstep := MAnyConfig.plug_step hact
      (EvalCmdExtE.call_sem hp hno hce (bigStepE_of_run π hno hrun hend) (callExitO_iff.1 hcx))
    have hst : StepAnyE (CallMode.body.cmdRel π) fr.caller.toConfig
        (fr.pending ++ postEvents (Runtime.ofPure P) ρc.factory σEnd md fr.proc)
        (fr.caller.plug { ρc with store := σ' }).toConfig := by
      rw [hpend, preEvents_ofPure, postEvents_ofPure]
      exact hstep.1
    exact SoundRes.mono π .body chk c₀ (fun m'' s'' ⟨h1, h2, h3⟩ => ⟨_, h1, h2 ▸ hst, h3⟩)
      (deliver_sound π .body chk c₀ rest fr.callerScope fr.caller _ _ s t hrest htop hcp hst
        (hstep.2 ▸ hfacc) nofun)

/-- The relation of a step at a frame stack: the call mode's relation at top level, calls that
    run their bodies inside a callee. -/
@[expose] def stepRel (frames : List (Frame P (Runtime.ofPure P) Hdr)) : EvalCmdParamE P (CmdExt P)
    (Event P) :=
  match frames with
  | [] => mode.cmdRel π
  | _ :: _ => EvalCmdExtE π

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Without frames in contract mode, the relation at a frame stack is the call mode's. -/
private theorem stepRel_eq {frames : List (Frame P (Runtime.ofPure P) Hdr)}
    (h : mode = .contract → frames = []) : stepRel π mode frames = mode.cmdRel π := by
  cases frames with
  | nil => rfl
  | cons =>
    cases mode with
    | body => rfl
    | contract => cases h rfl

/-- One non-final machine step: a step of the active configuration at the same depth, or a call
    that pushes a frame. -/
@[expose] def AdvDesc (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P))
    (m' : Machine P (Runtime.ofPure P) Hdr) (s' : MState P (Runtime.ofPure P)) : Prop :=
  (∃ evs, m'.frames.map Frame.skel = m.frames.map Frame.skel ∧
    StepAnyE (stepRel π mode m.frames) m.cur.toConfig evs m'.cur.toConfig ∧
    TraceDesc chk m.frames s s' evs) ∨
  (∃ fr, m'.frames = fr :: m.frames ∧ fr.caller = m.cur ∧
    CalleeEntry π m.cur.toConfig m'.cur.toConfig ∧ s'.trace = s.trace)

/-- One machine step: a non-final step, or a return from the innermost call. -/
@[expose] def StepDesc (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P))
    (m' : Machine P (Runtime.ofPure P) Hdr) (s' : MState P (Runtime.ofPure P)) : Prop :=
  AdvDesc π mode chk m s m' s' ∨
  ∃ fr rest evs, m.frames = fr :: rest ∧ m'.frames.map Frame.skel = rest.map Frame.skel ∧
    StepAnyE (EvalCmdExtE π) fr.caller.toConfig evs m'.cur.toConfig ∧ TraceDesc chk rest s s' evs

/-- A machine step at a non-final configuration keeps the invariant and is a relational step of
    the active configuration or a call entry, or it is stuck with a stuck relational
    configuration. -/
private theorem advance_sound (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory)
    (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P))
    (h : MInv π mode chk c₀ m s) (hnf : ¬ m.cur.toConfig.IsFinal) :
    SoundRes π mode chk c₀ (AdvDesc π mode chk m s)
      (Machine.advance (Runtime.ofPure P) π mode chk m s) := by
  obtain ⟨⟨t, hfr, htop, hcp⟩, hfac, hcon⟩ := h
  have hs := MAnyConfig.step_sound π mode m.scope m.cur s (hfac ▸ hwf)
  simp only [Machine.advance, M.bind_apply]
  revert hs
  rcases MAnyConfig.step (Runtime.ofPure P) π mode m.scope m.cur s with
    _ | ⟨_ | (⟨c', evs⟩ | ⟨n, tyArgs, args, md, ρ⟩), s1⟩
  · exact id
  · rename_i e
    cases e with
    | stuck =>
      rintro ⟨⟨hno, hcall⟩, h1, h2⟩
      show RelObs π mode chk c₀ (.stuck s1.trace)
      rw [h2]
      refine .stuck htop hcp ?_
      cases mode with
      | contract =>
        rw [hcon rfl] at hfr
        cases hfr
        exact ⟨hnf, hno⟩
      | body =>
        exact stuck_lift π hfr (.noStep (fun n tyArgs args md ρ p ha hp =>
          (hcall n tyArgs args md ρ p ha hp).resolve_left nofun) hnf hno)
    | _ => exact fun h => False.elim h
  · rintro ⟨hst, h1, h2⟩
    refine SoundRes.mono π mode chk c₀ (fun m'' s'' ⟨hs1, hs2, hs3⟩ => .inl ⟨evs, hs1,
      stepRel_eq π mode hcon ▸ hs2 ▸ hst, ?_⟩)
      (deliver_sound π mode chk c₀ m.frames m.scope m.cur c' evs s1 t hfr (h2 ▸ htop)
        (h2 ▸ hcp) hst ((StepAnyE.preserves_factory hst).symm.trans hfac) hcon)
    cases hm : m.frames with
    | nil => rw [hm] at hs3; exact ⟨hs3.1.trans (by rw [h2]), hs3.2⟩
    | cons => rw [hm] at hs3; exact hs3.trans h2
  · rintro ⟨⟨rfl, hact, hnop⟩, h1, h2⟩
    obtain ⟨hact', henv⟩ := MAnyConfig.active_toConfig hact
    dsimp only [Machine.afterStep, Machine.push]
    cases hp : Calls.typeInstantiatedCallee π n tyArgs with
    | none =>
      show RelObs π .body chk c₀ (.stuck s1.trace)
      rw [h2]
      exact .stuck htop hcp (stuck_lift π hfr (.noProc hact' hp))
    | some p =>
      simp only [callEntry_eq, M.bind_apply, M.ofOption_apply]
      cases hce : callEntryO (Runtime.ofPure P) ρ.factory ρ.store p args with
      | none =>
        show RelObs π .body chk c₀ (.stuck s1.trace)
        rw [h2]
        exact .stuck htop hcp (stuck_lift π hfr (.noEntry hact' hp fun σAO h =>
          nomatch hce.symm.trans (callEntryO_iff.2 h)))
      | some σAO =>
        refine ⟨⟨⟨t, ⟨⟨n, tyArgs, md, ρ, [], hact, hp, hnop p hp, callEntryO_iff.1 hce, ?_,
          by simp⟩, hfr⟩, h2 ▸ htop, h2 ▸ hcp⟩, ?_, nofun⟩, .inr ⟨_, rfl, rfl,
          ⟨n, tyArgs, args, md, ρ.toEnv, p, σAO, hact', hp, hnop p hp, callEntryO_iff.1 hce, ?_⟩,
          h2⟩⟩
        · cases p.body <;> exact .refl _
        · rw [← hfac, henv]
          cases p.body <;> rfl
        · cases p.body <;> rfl

/-- One machine step keeps the invariant and is described by `StepDesc`, or it finishes with a
    relational observation. -/
theorem Machine.step_sound (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory)
    (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P))
    (h : MInv π mode chk c₀ m s) :
    SoundRes π mode chk c₀ (StepDesc π mode chk m s)
      (Machine.step (Runtime.ofPure P) π mode chk m s) := by
  have hadv := advance_sound π mode chk c₀ hwf m s h
  obtain ⟨⟨t, hfr, htop, hcp⟩, hfac, hcon⟩ := h
  obtain ⟨frames, scope, cur⟩ := m
  rcases cur with c | c
  · cases c with
    | terminal ρ' =>
      cases frames with
      | nil =>
        cases hfr
        exact .normal htop rfl hcp
      | cons fr rest =>
        exact SoundRes.mono π mode chk c₀ (fun _ _ ⟨evs, h1, h2, h3⟩ => .inr ⟨fr, rest, evs, rfl,
          h1, h2, h3⟩) (pop_sound π mode chk c₀ fr rest _ ρ'.store s t hfr.1 hfr.2 htop hcp rfl
            hfac hcon)
    | exiting l ρ' =>
      cases frames with
      | nil =>
        cases hfr
        exact .exiting htop hcp
      | cons fr rest =>
        have hbody : mode = .body := by
          cases mode with
          | body => rfl
          | contract => cases hcon rfl
        subst hbody
        obtain ⟨tr, he, hrun⟩ := hfr.1.calleeEntry
        exact .stuck htop hcp (stuck_lift π hfr.2 (.calleeExits he hrun))
    | _ =>
      rw [Machine.step_nonFinal (Runtime.ofPure P) π mode chk _ ?_]
      · exact SoundRes.mono π mode chk c₀ (fun _ _ h => .inl h) (hadv nofun)
      · exact ⟨fun _ h => (nomatch h), fun _ _ h => nomatch h⟩
  · cases c with
    | terminal ρ' =>
      cases frames with
      | nil =>
        cases hfr
        exact .normal htop rfl hcp
      | cons fr rest =>
        exact SoundRes.mono π mode chk c₀ (fun _ _ ⟨evs, h1, h2, h3⟩ => .inr ⟨fr, rest, evs, rfl,
          h1, h2, h3⟩) (pop_sound π mode chk c₀ fr rest _ (fr.entry.project ρ'.store) s t hfr.1
            hfr.2 htop hcp rfl hfac hcon)
    | _ =>
      rw [Machine.step_nonFinal (Runtime.ofPure P) π mode chk _ ?_]
      · exact SoundRes.mono π mode chk c₀ (fun _ _ h => .inl h) (hadv nofun)
      · exact fun _ h => nomatch h

/-- The meaning of a finished run. -/
@[expose] def RunRes (r : Except (Exit PEmpty.{u + 1} (Event P)) (Outcome P (Runtime.ofPure P)) ×
    MState P (Runtime.ofPure P)) : Prop :=
  RelObs π mode chk c₀ (Obs.ofRun (some r))

/-- Every finished fuelled run of the machine from an invariant state observes a relational
    observation. -/
theorem run_sound (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory) (n : Nat) :
    ∀ (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P)) r,
      MInv π mode chk c₀ m s →
      iterFuel (Machine.step (Runtime.ofPure P) π mode chk) n m s = some r →
      RelObs π mode chk c₀ (Obs.ofRun (some r)) := by
  induction n with
  | zero => intro m s r _ h; cases h
  | succ n ih =>
    intro m s r hinv h
    rw [iterFuel_succ] at h
    have hs := Machine.step_sound π mode chk c₀ hwf m s hinv
    revert hs h
    rcases Machine.step (Runtime.ofPure P) π mode chk m s with _ | ⟨_ | (m' | o), s'⟩
    · exact fun h => nomatch h
    · intro h hs; cases h; exact hs
    · intro h hs; exact ih m' s' r hs.1 h
    · intro h hs; cases h; exact hs

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- The initial machine of a configuration satisfies the invariant. -/
private theorem minv_init (scope : String) (ω : Oracle P (Runtime.ofPure P)) :
    MInv π mode chk c₀ ⟨[], scope, MAnyConfig.ofConfig c₀⟩ (MState.init ω) :=
  ⟨⟨_, rfl, by rw [MAnyConfig.toConfig_ofConfig]; exact .refl _, fun _ h _ => (nomatch h)⟩,
    by rw [MAnyConfig.toConfig_ofConfig], fun _ => rfl⟩

/-- **monadic ⇒ relational**, finished runs: every finished monadic run observes a relational
    observation. -/
private theorem denote_sound_some (scope : String)
    (ω : Oracle P (Runtime.ofPure P))
    (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory)
    (r : Except (Exit PEmpty.{u + 1} (Event P)) (Outcome P (Runtime.ofPure P)) ×
      MState P (Runtime.ofPure P))
    (h : denote (Runtime.ofPure P) π mode chk scope (MAnyConfig.ofConfig c₀) (MState.init ω) =
      some r) :
    RelObs π mode chk c₀ (Obs.ofRun (some r)) := by
  obtain ⟨n, hn⟩ := (denote_eq_some_iff _ _ _ _ _ _ _ _).1 h
  exact run_sound π mode chk c₀ hwf n _ _ r (minv_init π mode chk c₀ scope ω) hn

/-- The machine run from `(m, s)` diverges. -/
@[expose] def MDiv (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure P)) : Prop
    :=
  ∀ n, iterFuel (Machine.step (Runtime.ofPure P) π mode chk) n m s = none

/-- `(m', s')` is reached from `(m, s)` in `k` continuing machine steps. -/
@[expose] def MReach : Nat → Machine P (Runtime.ofPure P) Hdr × MState P (Runtime.ofPure P) →
    Machine P (Runtime.ofPure P) Hdr × MState P (Runtime.ofPure P) → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ m' s', Machine.step (Runtime.ofPure P) π mode chk x.1 x.2 =
      some (.ok (.inl m'), s') ∧ MReach k (m', s') y

omit [HasBoolOps P] in
/-- A diverging machine takes a continuing step to a diverging machine. -/
private theorem MDiv.step {m : Machine P (Runtime.ofPure P) Hdr} {s : MState P (Runtime.ofPure P)}
    (h : MDiv π mode chk m s) (hne : Machine.step (Runtime.ofPure P) π mode chk m s ≠ none) :
    ∃ m' s', Machine.step (Runtime.ofPure P) π mode chk m s = some (.ok (.inl m'), s') ∧
      MDiv π mode chk m' s' := by
  rcases hs : Machine.step (Runtime.ofPure P) π mode chk m s with _ | ⟨_ | (m' | o), s'⟩
  · exact absurd hs hne
  · have h1 := h 1
    rw [iterFuel_succ, hs] at h1
    cases h1
  · refine ⟨m', s', rfl, fun n => ?_⟩
    have hn := h (n + 1)
    rw [iterFuel_succ, hs] at hn
    exact hn
  · have h1 := h 1
    rw [iterFuel_succ, hs] at h1
    cases h1

/-- A diverging machine satisfying the invariant takes a step described by `StepDesc` to a
    diverging machine satisfying the invariant. -/
private theorem minv_div_step (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory)
    {m : Machine P (Runtime.ofPure P) Hdr} {s : MState P (Runtime.ofPure P)}
    (hi : MInv π mode chk c₀ m s) (hd : MDiv π mode chk m s) :
    ∃ m' s', Machine.step (Runtime.ofPure P) π mode chk m s = some (.ok (.inl m'), s') ∧
      MInv π mode chk c₀ m' s' ∧ StepDesc π mode chk m s m' s' ∧ MDiv π mode chk m' s' := by
  have hs := Machine.step_sound π mode chk c₀ hwf m s hi
  obtain ⟨m', s', he, hd'⟩ := MDiv.step π mode chk hd (fun h => by rw [h] at hs; exact hs)
  rw [he] at hs
  exact ⟨m', s', he, hs.1, hs.2, hd'⟩

/-- The continuing step of a diverging machine satisfying the invariant is described by
    `StepDesc` and leads to a diverging machine satisfying the invariant. -/
private theorem minv_div_of_step (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory)
    {m m' : Machine P (Runtime.ofPure P) Hdr} {s s' : MState P (Runtime.ofPure P)}
    (hi : MInv π mode chk c₀ m s) (hd : MDiv π mode chk m s)
    (he : Machine.step (Runtime.ofPure P) π mode chk m s = some (.ok (.inl m'), s')) :
    MInv π mode chk c₀ m' s' ∧ StepDesc π mode chk m s m' s' ∧ MDiv π mode chk m' s' := by
  have hs := Machine.step_sound π mode chk c₀ hwf m s hi
  rw [he] at hs
  refine ⟨hs.1, hs.2, fun n => ?_⟩
  have hn := hd (n + 1)
  rw [iterFuel_succ, he] at hn
  exact hn

/-- The frame skeletons of a stack end with `Bs`. -/
@[expose] def SkelSuffix (frames : List (Frame P (Runtime.ofPure P) Hdr))
    (Bs : List (MAnyConfig P (Runtime.ofPure P) (CmdExt P) × String × Procedure P (CmdExt P) Hdr ×
      List (CallArg P) × RStore P (Runtime.ofPure P))) : Prop :=
  ∃ ext, frames.map Frame.skel = ext ++ Bs

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A machine step keeps a suffix of the frame skeletons when it does not go below it, and goes
    below it only by returning from the frame at the suffix's top. -/
private theorem skelSuffix_step {m m' : Machine P (Runtime.ofPure P) Hdr}
    {s s' : MState P (Runtime.ofPure P)} {Bs} (hd : StepDesc π mode chk m s m' s')
    (hsuf : SkelSuffix m.frames Bs) :
    (Bs.length ≤ m'.frames.length → SkelSuffix m'.frames Bs) ∧
    (m'.frames.length < Bs.length → ∃ fr rest evs, m.frames = fr :: rest ∧
      Bs = fr.skel :: rest.map Frame.skel ∧ m'.frames.map Frame.skel = rest.map Frame.skel ∧
      StepAnyE (EvalCmdExtE π) fr.caller.toConfig evs m'.cur.toConfig ∧
      TraceDesc chk rest s s' evs) := by
  obtain ⟨ext, hext⟩ := hsuf
  have hlen : ∀ {l : List (Frame P (Runtime.ofPure P) Hdr)} {x},
      l.map Frame.skel = x → l.length = x.length := fun h => by rw [← h, List.length_map]
  rcases hd with (⟨evs, hsk, -, -⟩ | ⟨fr, hfr, -, -, -⟩) | ⟨fr, rest, evs, hfr, hsk, hst, htr⟩
  · refine ⟨fun _ => ⟨ext, hsk.trans hext⟩, fun hl => ?_⟩
    have := hlen (hsk.trans hext)
    simp at this
    omega
  · refine ⟨fun _ => ⟨fr.skel :: ext, by simp [hfr, hext]⟩, fun hl => ?_⟩
    have := hlen hext
    simp [hfr] at hl this
    omega
  · rw [hfr] at hext
    cases ext with
    | nil =>
      simp only [List.nil_append, List.map_cons] at hext
      refine ⟨fun hl => ?_, fun _ => ⟨fr, rest, evs, hfr, hext.symm, hsk, hst, htr⟩⟩
      have h1 := hlen hsk
      have h2 := congrArg List.length hext
      simp at h1 h2
      omega
    | cons e ext =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hext
      refine ⟨fun _ => ⟨ext, hsk.trans hext.2⟩, fun hl => ?_⟩
      have h1 := hlen (hsk.trans hext.2)
      simp at h1
      omega

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- A stack whose skeletons end with `Bs` has at least `Bs.length` frames. -/
private theorem skelSuffix_length {frames : List (Frame P (Runtime.ofPure P) Hdr)} {Bs}
    (h : SkelSuffix frames Bs) : Bs.length ≤ frames.length := by
  obtain ⟨ext, hext⟩ := h
  have := congrArg List.length hext
  simp at this
  omega

/-- From a diverging machine whose frame skeletons end with `Bs`, a reachable state with fewer
    frames is preceded by a return from the frame at position `Bs.length`: a relational call
    step of that frame's caller. -/
private theorem first_return (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory) (Bs) :
    ∀ (k : Nat) (w : Machine P (Runtime.ofPure P) Hdr) (sw : MState P (Runtime.ofPure P)) y,
      MInv π mode chk c₀ w sw → MDiv π mode chk w sw → SkelSuffix w.frames Bs →
      MReach π mode chk k (w, sw) y → y.1.frames.length < Bs.length →
      ∃ (j : Nat) (w1 : Machine P (Runtime.ofPure P) Hdr) (sw1 : MState P (Runtime.ofPure P))
        (fr : Frame P (Runtime.ofPure P) Hdr) (rest : List (Frame P (Runtime.ofPure P) Hdr))
        (evs : List (Event P)),
        MReach π mode chk j (w, sw) (w1, sw1) ∧ MInv π mode chk c₀ w1 sw1 ∧
        MDiv π mode chk w1 sw1 ∧ Bs = fr.skel :: rest.map Frame.skel ∧
        w1.frames.map Frame.skel = rest.map Frame.skel ∧
        StepAnyE (EvalCmdExtE π) fr.caller.toConfig evs w1.cur.toConfig ∧
        (rest = [] → ChecksPass chk evs) := by
  intro k
  induction k with
  | zero =>
    intro w sw y _ _ hsuf hr hl
    cases hr
    exact absurd (skelSuffix_length hsuf) (by simp only at hl; omega)
  | succ k ih =>
    intro w sw y hi hd hsuf hr hl
    obtain ⟨m', s', he1, hr'⟩ := hr
    obtain ⟨hi', hdesc, hd'⟩ := minv_div_of_step π mode chk c₀ hwf hi hd he1
    have hss := skelSuffix_step π mode chk hdesc hsuf
    by_cases hlt : m'.frames.length < Bs.length
    · obtain ⟨fr, rest, evs, -, hBs, hsk, hst, htr⟩ := hss.2 hlt
      refine ⟨1, m', s', fr, rest, evs, ⟨m', s', he1, rfl⟩, hi', hd', hBs, hsk, hst, ?_⟩
      rintro rfl
      exact htr.2
    · obtain ⟨j, w1, sw1, fr, rest, evs, hr1, h1⟩ :=
        ih m' s' y hi' hd' (hss.1 (by omega)) hr' hl
      exact ⟨j + 1, w1, sw1, fr, rest, evs, ⟨m', s', he1, hr1⟩, h1⟩

omit [HasBoolOps P] in
/-- Reachability composes. -/
theorem MReach.trans : ∀ {j k : Nat} {x y z : Machine P (Runtime.ofPure P) Hdr × MState P
    (Runtime.ofPure P)},
    MReach π mode chk j x y → MReach π mode chk k y z → MReach π mode chk (j + k) x z
  | 0, k, x, y, z, h, h' => by cases h; simpa using h'
  | j + 1, k, x, y, z, ⟨m', s', he, h⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨m', s', he, MReach.trans h h'⟩

/-- Every state reached from `(m, s)` has at least `L` frames. -/
@[expose] def MAbove (L : Nat) (m : Machine P (Runtime.ofPure P) Hdr) (s : MState P (Runtime.ofPure
    P)) :
    Prop :=
  ∀ k y, MReach π mode chk k (m, s) y → L ≤ y.1.frames.length

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Frames with the same skeleton have the same caller. -/
private theorem frame_skel_caller {fr fr' : Frame P (Runtime.ofPure P) Hdr}
    (h : fr.skel = fr'.skel) :
    fr.caller = fr'.caller := congrArg Prod.fst h

/-- A diverging machine that never returns below its depth diverges relationally in body
    mode from its active configuration. -/
private theorem divergesU_of_machine (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory) (c : AnyConfig P (CmdExt P))
    (h : ∃ m s, MInv π mode chk c₀ m s ∧ MDiv π mode chk m s ∧ m.cur.toConfig = c ∧
      m.frames ≠ [] ∧ MAbove π mode chk m.frames.length m s) :
    DivergesU π c := by
  refine DivergesU.coinduct π (fun c => ∃ m s, MInv π mode chk c₀ m s ∧ MDiv π mode chk m s ∧
    m.cur.toConfig = c ∧ m.frames ≠ [] ∧ MAbove π mode chk m.frames.length m s)
    (fun c hc => ?_) c h
  obtain ⟨m, s, hi, hd, hc, hne, hab⟩ := hc
  subst hc
  obtain ⟨m', s', he, hi', hdesc, hd'⟩ := minv_div_step π mode chk c₀ hwf hi hd
  have hab' : ∀ k y, MReach π mode chk k (m', s') y → m.frames.length ≤ y.1.frames.length :=
    fun k y hr => hab (k + 1) y ⟨m', s', he, hr⟩
  have hlen : ∀ {l l' : List (Frame P (Runtime.ofPure P) Hdr)},
      l.map Frame.skel = l'.map Frame.skel → l.length = l'.length := fun h => by
    rw [← List.length_map (f := Frame.skel), h, List.length_map]
  rcases hdesc with (⟨evs, hsk, hst, -⟩ | ⟨fr, hfr, hcaller, hce, -⟩) | ⟨fr, rest, evs, hfr, hsk,
      -, -⟩
  · refine .inl ⟨evs, m'.cur.toConfig, ?_, m', s', hi', hd', rfl, ?_, ?_⟩
    · cases hm : m.frames with
      | nil => exact absurd hm hne
      | cons => rw [hm] at hst; exact hst
    · intro h0
      have := hlen hsk
      rw [h0] at this
      exact hne (List.eq_nil_of_length_eq_zero this.symm)
    · rw [hlen hsk]
      exact hab'
  · by_cases habove : MAbove π mode chk m'.frames.length m' s'
    · exact .inr ⟨_, hce, m', s', hi', hd', rfl, by simp [hfr], habove⟩
    · obtain ⟨k, y, hr, hl⟩ : ∃ k y, MReach π mode chk k (m', s') y ∧
          y.1.frames.length < m'.frames.length := by
        refine Classical.byContradiction fun hno => habove fun k y hr => ?_
        exact Nat.le_of_not_lt fun hl => hno ⟨k, y, hr, hl⟩
      obtain ⟨j, w1, sw1, fr', rest, evs, hr1, hi1, hd1, hBs, hsk1, hst1, -⟩ :=
        first_return π mode chk c₀ hwf (m'.frames.map Frame.skel) k m' s' y hi' hd'
          ⟨[], rfl⟩ hr (by simpa using hl)
      rw [hfr, List.map_cons, List.cons.injEq] at hBs
      refine .inl ⟨evs, w1.cur.toConfig, ?_, w1, sw1, hi1, hd1, rfl, ?_, ?_⟩
      · rw [← hcaller, frame_skel_caller hBs.1]
        exact hst1
      · intro h0
        have h1 := hlen (hsk1.trans hBs.2.symm)
        rw [h0] at h1
        exact hne (List.eq_nil_of_length_eq_zero h1.symm)
      · rw [hlen (hsk1.trans hBs.2.symm)]
        exact fun k' y' hr' => hab (1 + j + k') y' (by
          have := MReach.trans π mode chk (MReach.trans π mode chk
            (show MReach π mode chk 1 (m, s) (m', s') from ⟨m', s', he, rfl⟩) hr1) hr'
          exact this)
  · have h1 := hab 1 (m', s') ⟨m', s', he, rfl⟩
    have h2 := hlen hsk
    rw [hfr] at h1
    simp at h1 h2
    omega

/-- A diverging machine without frames diverges relationally, with passing checks, from its
    active configuration. -/
private theorem divergesC_of_machine (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory) (c : AnyConfig P (CmdExt P))
    (h : ∃ m s, MInv π mode chk c₀ m s ∧ MDiv π mode chk m s ∧ m.cur.toConfig = c ∧
      m.frames = []) :
    DivergesC π mode chk c := by
  refine DivergesC.coinduct π mode chk (fun c => ∃ m s, MInv π mode chk c₀ m s ∧
    MDiv π mode chk m s ∧ m.cur.toConfig = c ∧ m.frames = []) (fun c hc => ?_) c h
  obtain ⟨m, s, hi, hd, hc, hnil⟩ := hc
  subst hc
  obtain ⟨m', s', he, hi', hdesc, hd'⟩ := minv_div_step π mode chk c₀ hwf hi hd
  rcases hdesc with (⟨evs, hsk, hst, htr⟩ | ⟨fr, hfr, hcaller, hce, -⟩) | ⟨fr, rest, evs, hfr, -,
      -, -⟩
  · rw [hnil] at hsk hst htr
    exact .inl ⟨evs, m'.cur.toConfig, hst, htr.2, m', s', hi', hd', rfl,
      List.eq_nil_of_map_eq_nil hsk⟩
  · have hbody : mode = .body := by
      cases mode with
      | body => rfl
      | contract => exact absurd (hi'.contract rfl) (by simp [hfr])
    subst hbody
    by_cases habove : MAbove π .body chk m'.frames.length m' s'
    · exact .inr ⟨rfl, _, hce, divergesU_of_machine π .body chk c₀ hwf _
        ⟨m', s', hi', hd', rfl, by simp [hfr], habove⟩⟩
    · obtain ⟨k, y, hr, hl⟩ : ∃ k y, MReach π .body chk k (m', s') y ∧
          y.1.frames.length < m'.frames.length := by
        refine Classical.byContradiction fun hno => habove fun k y hr => ?_
        exact Nat.le_of_not_lt fun hl => hno ⟨k, y, hr, hl⟩
      obtain ⟨j, w1, sw1, fr', rest, evs, -, hi1, hd1, hBs, hsk1, hst1, hcp⟩ :=
        first_return π .body chk c₀ hwf (m'.frames.map Frame.skel) k m' s' y hi' hd'
          ⟨[], rfl⟩ hr (by simpa using hl)
      rw [hfr, hnil, List.map_cons, List.map_nil, List.cons.injEq] at hBs
      have hrest : rest = [] := List.eq_nil_of_map_eq_nil hBs.2.symm
      subst hrest
      refine .inl ⟨evs, w1.cur.toConfig, ?_, hcp rfl, w1, sw1, hi1, hd1, rfl,
        List.eq_nil_of_map_eq_nil hsk1⟩
      rw [← hcaller, frame_skel_caller hBs.1]
      exact hst1
  · rw [hnil] at hfr
    cases hfr

/-- **monadic ⇒ relational.** For every oracle, the observation of the monadic run is a relational
    observation. -/
private theorem denote_sound_gen (scope : String)
    (ω : Oracle P (Runtime.ofPure P))
    (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory) :
    RelObs π mode chk c₀
      (Obs.ofRun (denote (Runtime.ofPure P) π mode chk scope (MAnyConfig.ofConfig c₀)
        (MState.init ω))) := by
  cases hden : denote (Runtime.ofPure P) π mode chk scope (MAnyConfig.ofConfig c₀) (MState.init ω)
    with
  | some r => exact denote_sound_some π mode chk c₀ scope ω hwf r hden
  | none =>
    refine .diverges (divergesC_of_machine π mode chk c₀ hwf c₀
      ⟨_, _, minv_init π mode chk c₀ scope ω, ?_, MAnyConfig.toConfig_ofConfig c₀, rfl⟩)
    exact (denote_eq_none_iff _ _ _ _ _ _ _).1 hden

end MachineSound

/-- **monadic ⇒ relational (soundness), both call modes.** For every oracle, the observation of
    the monadic run is a relational observation, for every `P`: in both modes a call run as its
    callee's contract havocs its outputs by `opaqueCall`, which is stuck only when no havoc and
    write-back exist. -/
theorem denote_sound {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P
    Hdr] [ProcedureTypeInstantiation P Hdr]
    [HasOldIdent P] [HasBoolOps P] [HasFvars P]
    (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (chk : Event P → Bool) (scope : String) (ω : Oracle P (Runtime.ofPure P))
    (c₀ : AnyConfig P (CmdExt P))
    (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory) :
    RelObs π mode chk c₀
      (Obs.ofRun (denote (Runtime.ofPure P) π mode chk scope (MAnyConfig.ofConfig c₀) (MState.init
          ω))) :=
  denote_sound_gen π mode chk c₀ scope ω hwf

/-- **monadic ⇒ relational (soundness), body mode.** `denote_sound` at `.body`. -/
theorem denote_sound_body {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
    [ProcedureTypeInstantiation P Hdr] [HasOldIdent P] [HasBoolOps P] [HasFvars P]
    (π : String → Option (Procedure P (CmdExt P) Hdr))
    (chk : Event P → Bool) (scope : String) (ω : Oracle P (Runtime.ofPure P))
    (c₀ : AnyConfig P (CmdExt P))
    (hwf : WellFormedSemanticEvalVar (P := P) c₀.getEnv.factory) :
    RelObs π .body chk c₀
      (Obs.ofRun (denote (Runtime.ofPure P) π .body chk scope (MAnyConfig.ofConfig c₀) (MState.init
          ω))) :=
  denote_sound π .body chk scope ω c₀ hwf

end -- public section

end Imperative.Monadic
