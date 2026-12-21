/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Compositional
public import Strata.DL.Imperative.Monadic.MachineProps

/-! # Equivalence of the compositional semantics with the machine

For every runtime, procedure table, call mode and check reading, the compositional meaning of a
configuration equals the machine's denotation, as a function of the monad state: the two have
the same finished results, with the same final states, and diverge together
(`cdenote_eq_denote`).

The proof has two directions.

- *Machine ⇒ compositional.* The compositional meaning extends to machine states (`CM`): the
  active configuration's meaning at the level of the innermost frame, followed by a return to
  each caller. `CM` satisfies the one-step equation of the machine (`CM_step`), from the one-step
  equations of configurations (`cconf_step`, `ccfgConf_step`) and one unfolding of
  `callMeaning`; so every finished fuelled machine run is a finished run of `CM`.
- *Compositional ⇒ machine.* The proof is stated for a *runner* `Kr`: a computation from every
  machine state that satisfies the machine's one-step equation below given frames (`KRuns`), with
  `fin` its reading of a final outcome. A finished compositional run of a configuration is
  reproduced by the runner in every sequence and block context below frames where it is a runner
  (`landsK_stmt`, `landsK_cfgConf`), by induction on statements, on the fuel of loops and CFG
  iterations, and by fixpoint induction on `callMeaning`; so a runner below every non-empty stack
  of frames reproduces every finished result of the procedures' meaning (`callOKK_callMeaning`).
  The machine run `mrun` is a runner below every stack of frames (`kruns_mrun`), which gives
  `lands_conf`, `lands_cfgConf` and `callOK_callMeaning`. A run of the machine that stops only at
  configurations without call frames is a runner below every non-empty stack of frames.

Key definitions: `KRuns`, `LandsAtK`, `CallOKK`. Key theorems: `cdenote_eq_denote`, `kruns_mrun`,
`landsK_stmt`, `landsK_cfgConf`, `callOKK_callMeaning`, `callOK_callMeaning`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

variable {P : PureExpr.{u}}

section Common
variable {R : Runtime.{u, v} P}

/-- The configuration at which an outcome ends. -/
@[expose] def Outcome.toConfig : Outcome P R → MConfig P R (CmdExt P)
  | .normal ρ => .terminal ρ
  | .exiting l ρ => .exiting l ρ

variable (R) in
/-- Delivering no events returns the pending events unchanged. -/
private theorem emit_nil (chk : R.Event → Bool) (top : Bool) (pend : List R.Event) :
    emit R chk top [] pend = pure pend := by
  cases top
  · simp [emit]
  · simp [emit, commit]

/-- `Outcome.andThen` of the empty statement list is `pure`. -/
private theorem andThen_nil (k : REnv P R → List R.Event → MachM R (Outcome P R × List R.Event))
    (hk : ∀ ρ p, k ρ p = pure (.normal ρ, p)) :
    Outcome.andThen k = pure := by
  funext x
  rcases x with ⟨_ | _, _⟩
  · exact hk _ _
  · rfl

end Common

variable [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

section Aux
variable {R : Runtime.{u, v} P}

/-- Two configurations of the same body kind. -/
@[expose] def MAnyConfig.SameKind : MAnyConfig P R (CmdExt P) → MAnyConfig P R (CmdExt P) → Prop
  | .stmt _, .stmt _ => True
  | .cfg _, .cfg _ => True
  | _, _ => False

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Completing the active command keeps the kind of a configuration. -/
private theorem MAnyConfig.sameKind_plug (c : MAnyConfig P R (CmdExt P)) (ρ : REnv P R) :
    c.SameKind (c.plug ρ) := by
  rcases c with _ | ⟨_ | ⟨_, _, _ | _, _, _⟩ | _⟩ <;> trivial

/-- The final store of a callee whose body configuration `cur` ends normally at `ρ'`: a
    structured body's final store, or a CFG body's final store projected through the entry store
    of its frame. -/
@[expose] def endStore (fr : Frame P R Hdr) : MAnyConfig P R (CmdExt P) → REnv P R → RStore P R
  | .stmt _, ρ' => ρ'.store
  | .cfg _, ρ' => fr.entry.project ρ'.store

/-- The pending events of the innermost frame. -/
@[expose] def headPend : List (Frame P R Hdr) → List R.Event
  | [] => []
  | fr :: _ => fr.pending

/-- A sequence and block context around a structured configuration, innermost first. -/
inductive Ctx (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v where
  | hole
  | seq (k : Ctx P R) (ss : List (Stmt P (CmdExt P)))
  | block (lbl : Option String) (σp : RStore P R) (k : Ctx P R)

/-- Plug a configuration into a context. -/
@[expose] def Ctx.fill : Ctx P R → MConfig P R (CmdExt P) → MConfig P R (CmdExt P)
  | .hole, c => c
  | .seq k ss, c => k.fill (.seq c ss)
  | .block lbl σp k, c => k.fill (.block lbl σp c)

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A context around an unfinished configuration is unfinished. -/
private theorem Ctx.fill_nonFinal : ∀ (K : Ctx P R) {c : MConfig P R (CmdExt P)}, c.NonFinal →
    (K.fill c).NonFinal
  | .hole, _, h => h
  | .seq k _, _, _ => k.fill_nonFinal ⟨nofun, nofun⟩
  | .block _ _ k, _, _ => k.fill_nonFinal ⟨nofun, nofun⟩

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Completing the active command commutes with a context. -/
private theorem Ctx.plug_fill : ∀ (K : Ctx P R) (c : MConfig P R (CmdExt P)) (ρ : REnv P R),
    (K.fill c).plug ρ = K.fill (c.plug ρ)
  | .hole, _, _ => rfl
  | .seq k ss, c, ρ => (k.plug_fill (.seq c ss) ρ).trans rfl
  | .block lbl σp k, c, ρ => (k.plug_fill (.block lbl σp c) ρ).trans rfl

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A context keeps the active command. -/
private theorem Ctx.active_fill : ∀ (K : Ctx P R) (c : MConfig P R (CmdExt P)),
    (K.fill c).active = c.active
  | .hole, _ => rfl
  | .seq k ss, c => (k.active_fill (.seq c ss)).trans rfl
  | .block lbl σp k, c => (k.active_fill (.block lbl σp c)).trans rfl

/-- The landing configuration of a structured configuration in the context `K`. -/
abbrev sTgt (K : Ctx P R) : Outcome P R → MAnyConfig P R (CmdExt P) :=
  fun o => .stmt (K.fill o.toConfig)

/-- The landing configuration of a CFG run. -/
abbrev cTgt : REnv P R → MAnyConfig P R (CmdExt P) := fun ρ' => .cfg (.terminal ρ')

/-- Replace the pending events of the innermost frame. -/
@[expose] def setPend : List (Frame P R Hdr) → List R.Event → List (Frame P R Hdr)
  | [], _ => []
  | fr :: rest, p => { fr with pending := p } :: rest

end Aux

/-! ## One-step equations of configuration meanings -/

section Step
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (chk : R.Event → Bool) (D : CallMeaning R) (top : Bool) (scope : String)

/-- The meaning of a structured configuration after one machine step from `c`: the delivery of
    the step's events, then the meaning of the next configuration; or, for a call, the procedure
    environment's meaning of the call, then the meaning of `c` with the call completed. -/
@[expose] def stepK (c : MConfig P R (CmdExt P)) (pend : List R.Event) :
    CfgStep P R (MConfig P R (CmdExt P)) → MachM R (Outcome P R × List R.Event)
  | .next c' evs => do
    let p' ← emit R chk top evs pend
    cconf R π mode chk D top scope c' p'
  | .call n tyArgs args md ρ => do
    let r ← D (n, tyArgs) args md ρ
    let p' ← emit R chk top r.2 pend
    cconf R π mode chk D top scope (c.plug { ρ with store := r.1 }) p'

/-- The meaning of a CFG configuration after one machine step from `c`, as `stepK`. -/
@[expose] def stepKCfg (c : MCFGConfig P R (CmdExt P)) (pend : List R.Event) :
    CfgStep P R (MCFGConfig P R (CmdExt P)) → MachM R (REnv P R × List R.Event)
  | .next c' evs => do
    let p' ← emit R chk top evs pend
    ccfgConf R π mode chk D top scope c' p'
  | .call n tyArgs args md ρ => do
    let r ← D (n, tyArgs) args md ρ
    let p' ← emit R chk top r.2 pend
    match c with
    | .inBlock g t (_ :: cs) tr _ =>
      ccfgConf R π mode chk D top scope (.inBlock g t cs tr { ρ with store := r.1 }) p'
    | c => ccfgConf R π mode chk D top scope c p'

/-- The meaning of a command, after its machine step. -/
private theorem cmdMean_eq (c : CmdExt P) (ρ : REnv P R) (pend : List R.Event) :
    cmdMean R π mode chk D top scope c ρ pend = cmdStep R π mode scope c ρ >>= (fun
      | .done σ' evs => do
        let p' ← emit R chk top evs pend
        pure ({ ρ with store := σ' }, p')
      | .call n tyArgs args md ρ' => do
        let r ← D (n, tyArgs) args md ρ'
        let p' ← emit R chk top r.2 pend
        pure ({ ρ' with store := r.1 }, p')) := rfl

/-- One-step equation of the meaning of a structured configuration that is neither terminal nor
    exiting. -/
private theorem cconf_step : ∀ (c : MConfig P R (CmdExt P)) (pend : List R.Event), c.NonFinal →
    cconf R π mode chk D top scope c pend =
      MConfig.step R π mode scope c >>= stepK R π mode chk D top scope c pend
  | .stmt (.cmd c) ρ, pend, _ => by
    simp only [cconf, cstmt, cmdMean_eq, MConfig.step, bind_map_left, bind_assoc]
    congr 1
    funext x
    cases x <;> simp [CmdStep.toCfg, stepK, MConfig.plug, cconf]
  | .stmt (.block l ss md) ρ, pend, _ => by
    simp [cconf, cstmt, MConfig.step, stepK, emit_nil]
  | .stmt (.ite g tss ess md) ρ, pend, _ => by
    cases g <;>
    · simp only [cconf, cstmt, MConfig.step, guardVal, bind_assoc, pure_bind, stepK, emit_nil]
      congr 1
      funext b
      rcases b with ⟨_ | _⟩ <;> simp
  | .stmt (.loop g m inv body md) ρ, pend, _ => by
    rw [cconf, cstmt, iter.eq_1]
    cases g <;>
    · simp only [MConfig.step, loopStep, guardVal, bind_assoc, pure_bind, stepK, emit_nil]
      congr 1
      funext b
      rcases b with ⟨_ | _⟩
      · simp [cconf]
      · simp only [cconf, bind_assoc, ite_true, pure_bind, cstmts, andThen_nil _ (fun _ _ => rfl),
          bind_pure]
        congr 1
        funext x
        rcases x with ⟨o, p⟩
        rcases o with ρ' | ⟨l, ρ'⟩ <;> simp [closeBlock, Outcome.andThen, cstmt]
  | .stmt (.exit l md) ρ, pend, _ => by simp [cconf, cstmt, MConfig.step, stepK, emit_nil]
  | .stmts [] ρ, pend, _ => by simp [cconf, cstmts, MConfig.step, stepK, emit_nil]
  | .stmts (s :: ss) ρ, pend, _ => by simp [cconf, cstmts, MConfig.step, stepK, emit_nil]
  | .terminal ρ, _, h => absurd rfl (h.1 ρ)
  | .exiting l ρ, _, h => absurd rfl (h.2 l ρ)
  | .block lbl σp inner, pend, _ => by
    have ih := cconf_step inner
    by_cases hf : inner.NonFinal
    · rw [MConfig.step_block R π mode scope lbl σp inner hf, bind_map_left]
      simp only [cconf]
      rw [ih pend hf, bind_assoc]
      congr 1
      funext x
      cases x <;> simp [CfgStep.map, stepK, cconf, MConfig.plug]
    · cases inner with
      | terminal ρ' => simp [cconf, MConfig.step, stepK, emit_nil, closeBlock]
      | exiting l ρ' =>
        simp only [cconf, MConfig.step, stepK, emit_nil, pure_bind, closeBlock]
        split <;> rfl
      | _ => exact absurd ⟨nofun, nofun⟩ hf
  | .seq inner ss, pend, _ => by
    have ih := cconf_step inner
    by_cases hf : inner.NonFinal
    · rw [MConfig.step_seq R π mode scope inner ss hf, bind_map_left]
      simp only [cconf]
      rw [ih pend hf, bind_assoc]
      congr 1
      funext x
      cases x <;> simp [CfgStep.map, stepK, cconf, MConfig.plug]
    · cases inner with
      | terminal ρ' => simp [cconf, MConfig.step, stepK, emit_nil, Outcome.andThen]
      | exiting l ρ' => simp [cconf, MConfig.step, stepK, emit_nil, Outcome.andThen]
      | _ => exact absurd ⟨nofun, nofun⟩ hf

/-- One-step equation of the meaning of a CFG configuration that is not terminal. -/
private theorem ccfgConf_step : ∀ (c : MCFGConfig P R (CmdExt P)) (pend : List R.Event),
    (∀ ρ, c ≠ .terminal ρ) →
    ccfgConf R π mode chk D top scope c pend =
      MCFGConfig.step R π mode scope c >>= stepKCfg R π mode chk D top scope c pend
  | .atBlock g t ρ, pend, _ => by
    simp only [ccfgConf, ccfg]
    rw [iter.eq_1]
    simp only [MCFGConfig.step]
    cases g.blocks.lookup t with
    | none => rfl
    | some b =>
      simp only [cblock, stepKCfg, emit_nil, pure_bind, ccfgConf, bind_assoc]
      congr 1
      funext x
      congr 1
      funext y
      rcases y with ⟨t', ρ'', p''⟩ | r <;> rfl
  | .inBlock g t (c :: cs) tr ρ, pend, _ => by
    simp only [ccfgConf, ccmds, cmdMean_eq, MCFGConfig.step, bind_map_left, bind_assoc]
    congr 1
    funext x
    cases x <;> simp [CmdStep.toCfg, stepKCfg, ccfgConf, ccfg]
  | .inBlock g t [] (.condGoto e lt lf md) ρ, pend, _ => by
    simp only [ccfgConf, ccmds, ctransfer, MCFGConfig.step, bind_assoc, pure_bind, stepKCfg,
      emit_nil]
  | .inBlock g t [] (.nondetGoto lt lf md) ρ, pend, _ => by
    simp only [ccfgConf, ccmds, ctransfer, MCFGConfig.step, bind_assoc, pure_bind, stepKCfg,
      emit_nil]
  | .inBlock g t [] (.finish md) ρ, pend, _ => by
    simp [ccfgConf, ccmds, ctransfer, MCFGConfig.step, stepKCfg, emit_nil]
  | .terminal ρ, _, h => absurd rfl (h ρ)

end Step

/-! ## Machine ⇒ compositional -/

section MachineToComp
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (chk : R.Event → Bool)

/-- A command step that returns a call is the call command itself, at its own environment. -/
private theorem cmdStep_returns (scope : String) (c : CmdExt P) (ρ : REnv P R) :
    M.Returns (cmdStep R π mode scope c ρ) fun
      | .call n tyArgs args md ρ' => c = .call n tyArgs args md ∧ ρ' = ρ
      | .done _ _ => True := by
  rcases c with c | ⟨n, tyArgs, args, md⟩
  · exact M.Returns.bind fun _ => M.Returns.pure trivial
  · cases mode with
    | body =>
      simp only [cmdStep]
      split
      · split
        · exact M.Returns.bind fun _ => M.Returns.bind fun _ => M.Returns.pure trivial
        · exact M.Returns.pure ⟨rfl, rfl⟩
      · exact M.Returns.pure ⟨rfl, rfl⟩
    | contract =>
      simp only [cmdStep]
      split
      · exact M.Returns.stuck
      · exact M.Returns.bind fun _ => M.Returns.bind fun _ => M.Returns.pure trivial

/-- The call result of a structured step: the active command of the configuration. -/
@[expose] def CallOfActive (c : MConfig P R (CmdExt P)) : CfgStep P R (MConfig P R (CmdExt P)) →
    Prop
  | .call n tyArgs args md ρ => c.active = some (.call n tyArgs args md, ρ)
  | .next _ _ => True

/-- A structured step that returns a call comes from the active command. -/
private theorem MConfig.step_returns (scope : String) :
    ∀ c : MConfig P R (CmdExt P), M.Returns (MConfig.step R π mode scope c) (CallOfActive R c)
  | .stmt (.cmd c) ρ0 => by
    intro s r s' h
    simp only [MConfig.step, M.map_apply] at h
    rcases hc : cmdStep R π mode scope c ρ0 s with _ | ⟨_ | x, s1⟩ <;> rw [hc] at h <;> cases h
    have hx := cmdStep_returns R π mode scope c ρ0 s x s' hc
    rcases x with ⟨σ', evs⟩ | ⟨n, tyArgs, args, md, ρ'⟩
    · trivial
    · obtain ⟨rfl, rfl⟩ := hx
      rfl
  | .stmt (.block ..) _ => M.Returns.pure trivial
  | .stmt (.ite (.det _) ..) _ => M.Returns.bind fun _ => M.Returns.pure trivial
  | .stmt (.ite .nondet ..) _ => M.Returns.bind fun _ => M.Returns.pure trivial
  | .stmt (.loop (.det _) ..) _ => M.Returns.bind fun _ => M.Returns.pure trivial
  | .stmt (.loop .nondet ..) _ => M.Returns.bind fun _ => M.Returns.pure trivial
  | .stmt (.exit ..) _ => M.Returns.pure trivial
  | .stmts [] _ => M.Returns.pure trivial
  | .stmts (_ :: _) _ => M.Returns.pure trivial
  | .terminal _ => M.Returns.stuck
  | .exiting _ _ => M.Returns.stuck
  | .seq inner ss => by
    have ih := MConfig.step_returns scope inner
    by_cases hf : inner.NonFinal
    · rw [MConfig.step_seq R π mode scope inner ss hf]
      intro s r s' h
      rw [M.map_apply] at h
      rcases hc : MConfig.step R π mode scope inner s with _ | ⟨_ | x, s1⟩ <;> rw [hc] at h <;>
        cases h
      have hx := ih s x s' hc
      rcases x with _ | _
      · trivial
      · exact hx
    · cases inner with
      | terminal _ => exact M.Returns.pure trivial
      | exiting _ _ => exact M.Returns.pure trivial
      | _ => exact absurd ⟨nofun, nofun⟩ hf
  | .block lbl σp inner => by
    have ih := MConfig.step_returns scope inner
    by_cases hf : inner.NonFinal
    · rw [MConfig.step_block R π mode scope lbl σp inner hf]
      intro s r s' h
      rw [M.map_apply] at h
      rcases hc : MConfig.step R π mode scope inner s with _ | ⟨_ | x, s1⟩ <;> rw [hc] at h <;>
        cases h
      have hx := ih s x s' hc
      rcases x with _ | _
      · trivial
      · exact hx
    · cases inner with
      | terminal _ => exact M.Returns.pure trivial
      | exiting _ _ => exact M.Returns.pure trivial
      | _ => exact absurd ⟨nofun, nofun⟩ hf

/-- The call result of a CFG step: the active command of the configuration. -/
@[expose] def CallOfActiveCfg (c : MCFGConfig P R (CmdExt P)) :
    CfgStep P R (MCFGConfig P R (CmdExt P)) → Prop
  | .call n tyArgs args md ρ => (MAnyConfig.cfg c).active = some (.call n tyArgs args md, ρ)
  | .next _ _ => True

/-- A CFG step that returns a call comes from the active command. -/
private theorem MCFGConfig.step_returns (scope : String) :
    ∀ c : MCFGConfig P R (CmdExt P), M.Returns (MCFGConfig.step R π mode scope c)
      (CallOfActiveCfg R c)
  | .atBlock g t ρ => by
    simp only [MCFGConfig.step]
    split
    · exact M.Returns.pure trivial
    · exact M.Returns.stuck
  | .inBlock g t (c :: cs) tr ρ0 => by
    intro s r s' h
    simp only [MCFGConfig.step, M.map_apply] at h
    rcases hc : cmdStep R π mode scope c ρ0 s with _ | ⟨_ | x, s1⟩ <;> rw [hc] at h <;> cases h
    have hx := cmdStep_returns R π mode scope c ρ0 s x s' hc
    rcases x with ⟨σ', evs⟩ | ⟨n, tyArgs, args, md, ρ'⟩
    · trivial
    · obtain ⟨rfl, rfl⟩ := hx
      rfl
  | .inBlock _ _ [] (.condGoto ..) _ => M.Returns.bind fun _ => M.Returns.pure trivial
  | .inBlock _ _ [] (.nondetGoto ..) _ => M.Returns.bind fun _ => M.Returns.pure trivial
  | .inBlock _ _ [] (.finish _) _ => M.Returns.pure trivial
  | .terminal _ => M.Returns.stuck

/-- The results of a step of either kind: a next configuration of the same kind, or a call from
    the active command. -/
@[expose] def StepOK (c : MAnyConfig P R (CmdExt P)) :
    CfgStep P R (MAnyConfig P R (CmdExt P)) → Prop
  | .call n tyArgs args md ρ => c.active = some (.call n tyArgs args md, ρ)
  | .next c' _ => c.SameKind c'

/-- A step of either kind returns a configuration of the same kind or a call from the active
    command. -/
private theorem MAnyConfig.step_returns (scope : String) (c : MAnyConfig P R (CmdExt P)) :
    M.Returns (MAnyConfig.step R π mode scope c) (StepOK R c) := by
  intro s x s' h
  rcases c with c | c
  · simp only [MAnyConfig.step, M.map_apply] at h
    rcases hc : MConfig.step R π mode scope c s with _ | ⟨_ | y, s1⟩ <;> rw [hc] at h <;> cases h
    have hy := MConfig.step_returns R π mode scope c s y s' hc
    rcases y with _ | _
    · exact True.intro
    · exact hy
  · simp only [MAnyConfig.step, M.map_apply] at h
    rcases hc : MCFGConfig.step R π mode scope c s with _ | ⟨_ | y, s1⟩ <;> rw [hc] at h <;>
      cases h
    rcases y with _ | _
    · exact True.intro
    · exact MCFGConfig.step_returns R π mode scope c s _ s' hc

variable (D : CallMeaning R)

/-- The meaning of a configuration of either kind, a CFG configuration ending normally. -/
@[expose] def cany (top : Bool) (scope : String) :
    MAnyConfig P R (CmdExt P) → List R.Event → MachM R (Outcome P R × List R.Event)
  | .stmt c, pend => cconf R π mode chk D top scope c pend
  | .cfg c, pend => (fun r => (.normal r.1, r.2)) <$> ccfgConf R π mode chk D top scope c pend

/-- The compositional meaning of a machine state with the frames `frames`, the scope `scope`, the
    active configuration `cur` and the pending events `pend` of the innermost frame: the meaning of
    `cur` at that level, then for each frame the return to its caller, as `Machine.pop`. -/
@[expose] def CM : List (Frame P R Hdr) → String → MAnyConfig P R (CmdExt P) → List R.Event →
    MachM R (Outcome P R)
  | [], scope, cur, pend => (·.1) <$> cany R π mode chk D true scope cur pend
  | fr :: rest, scope, cur, pend => do
    let r ← cany R π mode chk D false scope cur pend
    match r.1 with
    | .exiting _ _ => M.stuck
    | .normal ρ' => do
      let (c, ρc) ← M.ofOption fr.caller.active
      let σ' ← callExit R ρc.factory ρc.store fr.proc fr.callArgs (endStore fr cur ρ')
      let evs := r.2 ++ postEvents R ρc.factory (endStore fr cur ρ') (callMd c) fr.proc
      let p ← match rest with
        | [] => do commit R chk evs; pure []
        | fr2 :: _ => pure (fr2.pending ++ evs)
      CM rest fr.callerScope (fr.caller.plug { ρc with store := σ' }) p

/-- The compositional meaning of a machine state. -/
@[expose] def CMm (m : Machine P R Hdr) : MachM R (Outcome P R) :=
  CM R π mode chk D m.frames m.scope m.cur (headPend m.frames)

/-- The continuation of `CM` after the meaning of the active configuration. -/
@[expose] def finK : List (Frame P R Hdr) → MAnyConfig P R (CmdExt P) → Outcome P R × List R.Event →
    MachM R (Outcome P R)
  | [], _, r => pure r.1
  | fr :: rest, cur, r =>
    match r.1 with
    | .exiting _ _ => M.stuck
    | .normal ρ' => do
      let (c, ρc) ← M.ofOption fr.caller.active
      let σ' ← callExit R ρc.factory ρc.store fr.proc fr.callArgs (endStore fr cur ρ')
      let evs := r.2 ++ postEvents R ρc.factory (endStore fr cur ρ') (callMd c) fr.proc
      let p ← match rest with
        | [] => do commit R chk evs; pure []
        | fr2 :: _ => pure (fr2.pending ++ evs)
      CM R π mode chk D rest fr.callerScope (fr.caller.plug { ρc with store := σ' }) p

/-- `CM` is the meaning of the active configuration followed by `finK`. -/
theorem CM_eq (frames : List (Frame P R Hdr)) (scope : String) (cur : MAnyConfig P R (CmdExt P))
    (pend : List R.Event) :
    CM R π mode chk D frames scope cur pend =
      cany R π mode chk D frames.isEmpty scope cur pend >>= finK R π mode chk D frames cur := by
  cases frames
  · simp only [CM, map_eq_pure_bind]
    rfl
  · rfl

/-- `finK` depends on the active configuration only through its kind. -/
private theorem finK_sameKind {frames : List (Frame P R Hdr)} {c c' : MAnyConfig P R (CmdExt P)}
    (h : c.SameKind c') : finK R π mode chk D frames c = finK R π mode chk D frames c' := by
  rcases frames with _ | ⟨fr, rest⟩
  · rfl
  · rcases c with _ | _ <;> rcases c' with _ | _ <;> first | rfl | exact absurd h id

/-- Delivering events at the level of `frames`, then continuing with `CM`, is the delivery of
    `Machine.pop`. -/
private theorem emit_CM (frames : List (Frame P R Hdr)) (scope : String)
    (cur : MAnyConfig P R (CmdExt P))
    (evs : List R.Event) :
    (emit R chk frames.isEmpty evs (headPend frames) >>= fun p =>
      cany R π mode chk D frames.isEmpty scope cur p >>= finK R π mode chk D frames cur) =
      match frames with
      | [] => do commit R chk evs; CM R π mode chk D [] scope cur []
      | fr :: rest => CM R π mode chk D (fr :: rest) scope cur (fr.pending ++ evs) := by
  cases frames
  · simp only [emit, List.isEmpty, ↓reduceIte, headPend, bind_assoc, pure_bind, CM_eq]
  · simp only [emit, List.isEmpty, Bool.false_eq_true, ↓reduceIte, headPend, pure_bind, CM_eq]

/-- `CM` does not read the pending events stored in the innermost frame. -/
private theorem CM_pend (fr : Frame P R Hdr) (x : List R.Event) (rest : List (Frame P R Hdr)) :
    CM R π mode chk D ({ fr with pending := x } :: rest) = CM R π mode chk D (fr :: rest) := rfl

/-- The meaning of a configuration of either kind after one machine step from `c`. -/
@[expose] def stepKAny (top : Bool) (scope : String) (c : MAnyConfig P R (CmdExt P))
    (pend : List R.Event) :
    CfgStep P R (MAnyConfig P R (CmdExt P)) → MachM R (Outcome P R × List R.Event)
  | .next c' evs => do
    let p' ← emit R chk top evs pend
    cany R π mode chk D top scope c' p'
  | .call n tyArgs args md ρ => do
    let r ← D (n, tyArgs) args md ρ
    let p' ← emit R chk top r.2 pend
    cany R π mode chk D top scope (c.plug { ρ with store := r.1 }) p'

/-- One-step equation of the meaning of an unfinished configuration of either kind. -/
theorem cany_step (top : Bool) (scope : String) (c : MAnyConfig P R (CmdExt P))
    (pend : List R.Event) (h : c.NonFinal) :
    cany R π mode chk D top scope c pend =
      MAnyConfig.step R π mode scope c >>= stepKAny R π mode chk D top scope c pend := by
  rcases c with c | c
  · simp only [cany, MAnyConfig.step, bind_map_left]
    rw [cconf_step R π mode chk D top scope c pend h]
    congr 1
    funext x
    cases x <;> rfl
  · simp only [cany, MAnyConfig.step, bind_map_left]
    rw [ccfgConf_step R π mode chk D top scope c pend h, map_bind]
    congr 1
    funext x
    rcases x with _ | ⟨n, tyArgs, args, md, ρ⟩
    · simp only [stepKCfg, map_bind]
      rfl
    · simp only [stepKCfg, stepKAny, cany, map_bind]
      congr 1
      funext r
      congr 1
      funext p'
      rcases c with _ | ⟨g, t, _ | ⟨c, cs⟩, tr, ρ0⟩ | _ <;> rfl

/-- The compositional meaning of a machine state satisfies the machine's one-step equation. -/
theorem CM_step (m : Machine P R Hdr) :
    CMm R π mode chk (callMeaning R π mode chk) m =
      Machine.step R π mode chk m >>= fun
        | .inl m' => CMm R π mode chk (callMeaning R π mode chk) m'
        | .inr o => pure o := by
  obtain ⟨frames, scope, cur⟩ := m
  by_cases hf : cur.NonFinal
  · rw [Machine.step_nonFinal R π mode chk _ hf, Machine.advance, bind_assoc]
    simp only [CMm]
    rw [CM_eq, cany_step R π mode chk _ _ _ _ _ hf, bind_assoc]
    apply M.bind_congr_on
    intro s x s' hx
    have hok := MAnyConfig.step_returns R π mode scope cur s x s' hx
    rcases x with ⟨c', evs⟩ | ⟨n, tyArgs, args, md, ρ⟩
    · simp only [stepKAny, Machine.afterStep, bind_assoc, bind_map_left]
      rw [finK_sameKind R π mode chk _ hok]
      rcases frames with _ | ⟨fr, rest⟩
      · simp only [emit, deliver, CM_eq, headPend, bind_assoc, pure_bind, List.isEmpty,
          ↓reduceIte]
      · simp only [emit, deliver, CM_eq, headPend, pure_bind, List.isEmpty, Bool.false_eq_true,
          ↓reduceIte]
        rfl
    · simp only [stepKAny, Machine.afterStep, Machine.push]
      rw [callMeaning.eq_1]
      simp only [callStep]
      rcases hp : Calls.typeInstantiatedCallee π n tyArgs with _ | p
      · rfl
      · simp only [bind_assoc, pure_bind]
        refine congrFun (congrArg _ (funext fun σAO => ?_)) s'
        simp only [headPend]
        rw [CM_eq]
        have hact : cur.active = some (.call n tyArgs args md, ρ) := hok
        have hfin : ∀ σ' : RStore P R, finK R π mode chk (callMeaning R π mode chk) frames cur =
            finK R π mode chk (callMeaning R π mode chk) frames
              (cur.plug { store := σ', factory := ρ.factory }) := fun σ' =>
          finK_sameKind R π mode chk _ (MAnyConfig.sameKind_plug cur _)
        cases hb : p.body with
        | cfg g =>
          rw [cbody.eq_2]
          simp only [bodyStart, List.isEmpty]
          rw [cany.eq_2, ccfgConf.eq_1, bind_assoc, bind_map_left]
          congr 1
          funext r
          simp only [finK, hact, M.ofOption, pure_bind, endStore]
          congr 1
          funext σ'
          rw [hfin σ']
          rcases frames with _ | ⟨fr2, rest⟩
          · exact emit_CM R π mode chk (callMeaning R π mode chk) [] scope _ _
          · exact emit_CM R π mode chk (callMeaning R π mode chk) (fr2 :: rest) scope _ _
        | _ =>
          first | rw [cbody.eq_1] | rw [cbody.eq_3]
          simp only [bodyStart, List.isEmpty]
          rw [cany.eq_1, cconf.eq_1, bind_assoc]
          congr 1
          funext r
          rcases r with ⟨ρ' | ⟨l, ρ'⟩, pend'⟩
          · simp only [finK, hact, M.ofOption, pure_bind, endStore]
            congr 1
            funext σ'
            rw [hfin σ']
            rcases frames with _ | ⟨fr2, rest⟩
            · exact emit_CM R π mode chk (callMeaning R π mode chk) [] scope _ _
            · exact emit_CM R π mode chk (callMeaning R π mode chk) (fr2 :: rest) scope _ _
          · rfl
  · rcases cur with ⟨_ | _ | ρ' | ⟨l, ρ'⟩ | _ | _⟩ | ⟨_ | _ | ρ'⟩
    · exact absurd ⟨nofun, nofun⟩ hf
    · exact absurd ⟨nofun, nofun⟩ hf
    · rcases frames with _ | ⟨fr, rest⟩
      · rfl
      · simp only [CMm, CM_eq, headPend, List.isEmpty, cany, cconf, pure_bind, finK, Machine.step,
          Machine.pop, bind_assoc, endStore]
        congr 1
        funext x
        congr 1
        funext σ'
        rcases rest with _ | ⟨fr2, rest2⟩
        · simp [deliver]
        · simp only [deliver, map_pure, pure_bind]
          rfl
    · rcases frames with _ | ⟨fr, rest⟩
      · rfl
      · rfl
    · exact absurd ⟨nofun, nofun⟩ hf
    · exact absurd ⟨nofun, nofun⟩ hf
    · exact absurd (fun _ => nofun) hf
    · exact absurd (fun _ => nofun) hf
    · rcases frames with _ | ⟨fr, rest⟩
      · rfl
      · simp only [CMm, CM_eq, headPend, List.isEmpty, cany, ccfgConf, map_pure, pure_bind, finK,
          Machine.step, Machine.pop, bind_assoc, endStore]
        congr 1
        funext x
        congr 1
        funext σ'
        rcases rest with _ | ⟨fr2, rest2⟩
        · simp [deliver]
        · simp only [deliver, map_pure, pure_bind]
          rfl

/-- Every finished fuelled machine run is a finished run of the compositional meaning of its
    start state. -/
theorem CMm_of_iterFuel : ∀ (n : Nat) (m : Machine P R Hdr) (s : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R) × MState P R),
    iterFuel (Machine.step R π mode chk) n m s = some r →
      CMm R π mode chk (callMeaning R π mode chk) m s = some r
  | 0, _, _, _, h => by cases h
  | n + 1, m, s, r, h => by
    rw [iterFuel_succ] at h
    rw [CM_step, M.bind_apply]
    rcases hs : Machine.step R π mode chk m s with _ | ⟨_ | (m' | o), s'⟩ <;> rw [hs] at h
    · exact h
    · exact h
    · exact CMm_of_iterFuel n m' s' r h
    · exact h

/-- The compositional meaning of a top-level machine state is `cdenote`. -/
private theorem CMm_top (scope : String) (c : MAnyConfig P R (CmdExt P)) :
    CMm R π mode chk (callMeaning R π mode chk) ⟨[], scope, c⟩ = cdenote R π mode chk scope c := by
  rcases c with c | c
  · rfl
  · simp only [CMm, CM, headPend, cany, cdenote, Functor.map_map]

/-- **machine ⇒ compositional.** Every finished run of `denote` is a finished run of
    `cdenote`, with the same result and final state. -/
theorem cdenote_of_denote (scope : String) (c : MAnyConfig P R (CmdExt P)) (s : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R) × MState P R)
    (h : denote R π mode chk scope c s = some r) : cdenote R π mode chk scope c s = some r := by
  obtain ⟨n, hn⟩ := (denote_eq_some_iff R π mode chk scope c s r).1 h
  rw [← CMm_top]
  exact CMm_of_iterFuel R π mode chk n _ s r hn

end MachineToComp

/-! ## Compositional ⇒ machine -/

section CompToMachine
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (chk : R.Event → Bool)

/-- The machine run from a state. -/
abbrev mrun (m : Machine P R Hdr) : MachM R (Outcome P R) := iter (Machine.step R π mode chk) m

/-- The machine run after a step result. -/
@[expose] def iterK : Machine P R Hdr ⊕ Outcome P R → MachM R (Outcome P R)
  | .inl m' => mrun R π mode chk m'
  | .inr o => pure o

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Delivering events at the level of the frames `F` with pending events `pend` is `emit`. -/
private theorem deliver_setPend (F : List (Frame P R Hdr)) (pend evs : List R.Event) (sc : String)
    (cur : MAnyConfig P R (CmdExt P)) :
    deliver R chk evs ⟨setPend F pend, sc, cur⟩ =
      emit R chk F.isEmpty evs pend >>= fun p => pure ⟨setPend F p, sc, cur⟩ := by
  cases F
  · simp [deliver, setPend, emit]
  · rfl

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Delivering no events leaves the machine state unchanged. -/
theorem deliver_nil (m : Machine P R Hdr) : deliver R chk [] m = pure m := by
  obtain ⟨_ | ⟨fr, rest⟩, sc, cur⟩ := m
  · simp [deliver, commit]
  · simp [deliver]

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- `CfgStep.map` composes. -/
private theorem CfgStep.map_map {C D E : Type v} (f : C → D) (g : D → E) (x : CfgStep P R C) :
    CfgStep.map R g (CfgStep.map R f x) = CfgStep.map R (g ∘ f) x := by
  cases x <;> rfl

/-- A step in a context steps the plugged configuration. -/
private theorem Ctx.step_fill (sc : String) :
    ∀ (K : Ctx P R) (c : MConfig P R (CmdExt P)), c.NonFinal →
    MConfig.step R π mode sc (K.fill c) = CfgStep.map R K.fill <$> MConfig.step R π mode sc c
  | .hole, c, _ => by
    simp only [Ctx.fill]
    conv => lhs; rw [← id_map (MConfig.step R π mode sc c)]
    congr 1
    funext x
    cases x <;> rfl
  | .seq k ss, c, h => by
    simp only [Ctx.fill]
    rw [k.step_fill sc (.seq c ss) ⟨nofun, nofun⟩, MConfig.step_seq R π mode sc c ss h,
      Functor.map_map]
    congr 1
    funext x
    exact CfgStep.map_map R _ _ x
  | .block lbl σp k, c, h => by
    simp only [Ctx.fill]
    rw [k.step_fill sc (.block lbl σp c) ⟨nofun, nofun⟩, MConfig.step_block R π mode sc lbl σp c h,
      Functor.map_map]
    congr 1
    funext x
    exact CfgStep.map_map R _ _ x

/-- A block whose inner configuration has finished closes it. -/
private theorem MConfig.step_block_close (sc : String) (lbl : Option String) (σp : RStore P R)
    (o : Outcome P R) :
    MConfig.step R π mode sc (.block lbl σp o.toConfig) =
      Pure.pure (.next (closeBlock lbl σp o).toConfig []) := by
  rcases o with ρ' | ⟨l, ρ'⟩
  · rfl
  · simp only [closeBlock, Outcome.toConfig, MConfig.step]
    split <;> rfl

/-- A sequence whose first configuration has finished continues with the rest or passes the exit
    through. -/
private theorem MConfig.step_seq_close (sc : String) (o : Outcome P R)
    (ss : List (Stmt P (CmdExt P))) :
    MConfig.step R π mode sc (.seq o.toConfig ss) = Pure.pure (.next (match o with
      | .normal ρ' => .stmts ss ρ'
      | .exiting l ρ' => .exiting l ρ') []) := by
  rcases o with ρ' | ⟨l, ρ'⟩ <;> rfl

/-- The structured step of a command in a context is the command's step. -/
private theorem step_cmd_ctx (sc : String) (K : Ctx P R) (c : CmdExt P) (ρ : REnv P R) :
    MAnyConfig.step R π mode sc (.stmt (K.fill (.stmt (.cmd c) ρ))) =
      CmdStep.toCfg R ρ (fun ρ' => .stmt (K.fill (.terminal ρ'))) <$>
        cmdStep R π mode sc c ρ := by
  simp only [MAnyConfig.step, Ctx.step_fill R π mode sc K _ (MConfig.nonFinal_stmt _ ρ),
    MConfig.step, Functor.map_map]
  congr 1
  funext x
  cases x <;> rfl

/-- The structured step of a conditional reads its guard. -/
private theorem step_ite (sc : String) (g : ExprOrNondet P) (tss ess : List (Stmt P (CmdExt P)))
    (md : MetaData P) (ρ : REnv P R) :
    MConfig.step R π mode sc (.stmt (.ite g tss ess md) ρ) =
      guardVal R (.stmt sc (.ite g tss ess md)) ρ g >>= fun b =>
        Pure.pure (.next (.block none ρ.store (.stmts (if b.down then tss else ess) ρ)) []) := by
  cases g <;> rfl

/-- The structured step of a loop reads its guard. -/
private theorem step_loop (sc : String) (g : ExprOrNondet P) (m : Option P.Expr)
    (inv : List (String × P.Expr)) (body : List (Stmt P (CmdExt P))) (md : MetaData P)
    (ρ : REnv P R) :
    MConfig.step R π mode sc (.stmt (.loop g m inv body md) ρ) =
      guardVal R (.stmt sc (.loop g m inv body md)) ρ g >>= fun b =>
        Pure.pure (.next (if b.down then .seq (.block none ρ.store (.stmts body ρ))
          [.loop g m inv body md] else .terminal ρ) []) := by
  cases g <;> rfl

/-- The CFG step of a command is the command's step. -/
private theorem step_cmd_cfg (sc : String) (g : DetCFG P (CmdExt P)) (t : String) (c : CmdExt P)
    (cs : List (CmdExt P)) (tr : TransferCmd String P) (ρ : REnv P R) :
    MAnyConfig.step R π mode sc (.cfg (.inBlock g t (c :: cs) tr ρ)) =
      CmdStep.toCfg R ρ (fun ρ' => .cfg (.inBlock g t cs tr ρ')) <$> cmdStep R π mode sc c ρ := by
  simp only [MAnyConfig.step, MCFGConfig.step, Functor.map_map]
  congr 1
  funext x
  cases x <;> rfl

section Runner


variable {γ : Type v} (Kr : Machine P R Hdr → MachM R γ) (fin : Outcome P R → γ)

/-- The runner after a step result. -/
@[expose] def iterKr : Machine P R Hdr ⊕ Outcome P R → MachM R γ
  | .inl m' => Kr m'
  | .inr o => pure (fin o)

/-- `Kr` satisfies the one-step equation of the machine from every state below the frames `F`,
    with every pending event list of the innermost frame. -/
@[expose] def KRuns (F : List (Frame P R Hdr)) : Prop :=
  ∀ p sc cur, Kr ⟨setPend F p, sc, cur⟩ =
    Machine.step R π mode chk ⟨setPend F p, sc, cur⟩ >>= iterKr R Kr fin

/-- The machine run is a runner below every stack of frames. -/
theorem kruns_mrun (F : List (Frame P R Hdr)) :
    KRuns R π mode chk (mrun R π mode chk) id F := by
  intro p sc cur
  rw [mrun, iter.eq_1]
  congr 1
  funext x
  cases x <;> rfl

/-- `iterK` is the runner `mrun` after a step result. -/
private theorem iterK_eq : iterK R π mode chk = iterKr R (mrun R π mode chk) id := by
  funext x
  cases x <;> rfl

variable {Kr fin}

/-- The runner from an unfinished active configuration, after one step of it. -/
private theorem runK_nonFinal {F : List (Frame P R Hdr)} (hK : KRuns R π mode chk Kr fin F)
    (p : List R.Event) (sc : String) (cur : MAnyConfig P R (CmdExt P)) (h : cur.NonFinal) :
    Kr ⟨setPend F p, sc, cur⟩ = MAnyConfig.step R π mode sc cur >>= fun
      | .next c' evs => deliver R chk evs ⟨setPend F p, sc, c'⟩ >>= Kr
      | .call n tyArgs args md ρ =>
        Machine.push R π ⟨setPend F p, sc, cur⟩ n tyArgs args md ρ >>= iterKr R Kr fin := by
  rw [hK, Machine.step_nonFinal R π mode chk _ h, Machine.advance, bind_assoc]
  congr 1
  funext x
  rcases x with _ | _
  · simp only [Machine.afterStep, bind_map_left]
    rfl
  · rfl

/-- The runner from an unfinished configuration whose step only reads `g` and emits no events. -/
private theorem runK_admin {δ : Type v} {F : List (Frame P R Hdr)} (hK : KRuns R π mode chk Kr fin F)
    (p : List R.Event) (sc : String) (cur : MAnyConfig P R (CmdExt P)) (h : cur.NonFinal)
    (g : MachM R δ) (k : δ → MAnyConfig P R (CmdExt P))
    (hs : MAnyConfig.step R π mode sc cur = g >>= fun b => pure (.next (k b) [])) :
    Kr ⟨setPend F p, sc, cur⟩ = g >>= fun b => Kr ⟨setPend F p, sc, k b⟩ := by
  rw [runK_nonFinal R π mode chk hK p sc cur h, hs, bind_assoc]
  simp only [pure_bind, deliver_nil]

/-- The runner from a structured configuration in a context whose step only reads `g` and emits
    no events. -/
private theorem runK_admin_ctx {δ : Type v} {F : List (Frame P R Hdr)} (hK : KRuns R π mode chk Kr fin F)
    (p : List R.Event) (sc : String) (K : Ctx P R) (c : MConfig P R (CmdExt P)) (h : c.NonFinal)
    (g : MachM R δ) (k : δ → MConfig P R (CmdExt P))
    (hs : MConfig.step R π mode sc c = g >>= fun b => pure (.next (k b) [])) :
    Kr ⟨setPend F p, sc, .stmt (K.fill c)⟩ =
      g >>= fun b => Kr ⟨setPend F p, sc, .stmt (K.fill (k b))⟩ := by
  refine runK_admin R π mode chk hK p sc (.stmt (K.fill c)) (K.fill_nonFinal h) g
    (fun b => .stmt (K.fill (k b))) ?_
  simp only [MAnyConfig.step, Ctx.step_fill R π mode sc K c h, hs, map_bind, map_pure]
  rfl

/-- `runK_admin_ctx` for a step that reads nothing. -/
private theorem runK_admin_ctx' {F : List (Frame P R Hdr)} (hK : KRuns R π mode chk Kr fin F)
    (p : List R.Event) (sc : String) (K : Ctx P R) (c c' : MConfig P R (CmdExt P)) (h : c.NonFinal)
    (hs : MConfig.step R π mode sc c = pure (.next c' [])) :
    Kr ⟨setPend F p, sc, .stmt (K.fill c)⟩ = Kr ⟨setPend F p, sc, .stmt (K.fill c')⟩ := by
  rw [runK_admin_ctx R π mode chk hK p sc K c h (pure PUnit.unit) (fun _ => c') (by rw [hs]; rfl)]
  rfl

variable (Kr)

/-- The result `lhs` reproduces the compositional result `r` at the level of the frames `F`: a
    normal result `(a, p')` with final state `s1` is the runner from the configuration `G a` with
    pending events `p'` at `s1`, and an exception is the same exception. -/
@[expose] def ReachesK {α : Type v}
    (lhs : Option (Except (Exit PEmpty.{v + 1} R.Event) γ × MState P R))
    (F : List (Frame P R Hdr)) (sc : String) (G : α → MAnyConfig P R (CmdExt P)) :
    Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R → Prop
  | (.ok (a, p'), s1) => lhs = Kr ⟨setPend F p', sc, G a⟩ s1
  | (.error e, s1) => lhs = some (.error e, s1)

/-- `ReachesK` for the runner from `cur` with pending events `pend` at `s0`. -/
abbrev LandsAtK {α : Type v} (F : List (Frame P R Hdr)) (sc : String)
    (cur : MAnyConfig P R (CmdExt P)) (pend : List R.Event) (s0 : MState P R)
    (G : α → MAnyConfig P R (CmdExt P)) :
    Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R → Prop :=
  ReachesK R Kr (Kr ⟨setPend F pend, sc, cur⟩ s0) F sc G

/-- The result `lhs` reproduces the result `r` of a call from the machine state `m` at the
    environment `ρ`: a normal result is the delivery of the call's events to the caller, completed
    by the call's final store, followed by the runner, and an exception is the same exception. -/
@[expose] def CallReachesK (lhs : Option (Except (Exit PEmpty.{v + 1} R.Event) γ × MState P R))
    (m : Machine P R Hdr) (ρ : REnv P R) :
    Except (Exit PEmpty.{v + 1} R.Event) (RStore P R × List R.Event) × MState P R → Prop
  | (.ok (σ', evs), s1) => lhs =
      (deliver R chk evs ⟨m.frames, m.scope, m.cur.plug { ρ with store := σ' }⟩ >>= Kr) s1
  | (.error e, s1) => lhs = some (.error e, s1)

variable (fin)

/-- The runner reproduces the procedure environment's result `r` of a call from the machine state
    `m`, through the push of the callee's frame. -/
abbrev CallLandsK (m : Machine P R Hdr) (n : String) (tyArgs : Option (List P.Ty))
    (args : List (CallArg P)) (md : MetaData P) (ρ : REnv P R) (s : MState P R) :
    Except (Exit PEmpty.{v + 1} R.Event) (RStore P R × List R.Event) × MState P R → Prop :=
  CallReachesK R chk Kr ((Machine.push R π m n tyArgs args md ρ >>= iterKr R Kr fin) s) m ρ

/-- Every finished result of the procedure environment `D` is reproduced by the runner, from every
    machine state whose active command is the call. -/
@[expose] def CallOKK (D : CallMeaning R) : Prop :=
  ∀ key args md ρ s r, D key args md ρ s = some r → ∀ m : Machine P R Hdr,
    m.cur.active = some (.call key.1 key.2 args md, ρ) →
    CallLandsK R π chk Kr fin m key.1 key.2 args md ρ s r

variable {Kr fin}

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- `ReachesK` is invariant under equal results. -/
private theorem ReachesK.of_eq {α : Type v} {lhs lhs' : Option _} {F : List (Frame P R Hdr)} {sc : String}
    {G : α → MAnyConfig P R (CmdExt P)}
    {r : Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R}
    (he : lhs = lhs') (h : ReachesK R Kr lhs' F sc G r) : ReachesK R Kr lhs F sc G r :=
  he ▸ h

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- A finished `bind` lands where its continuation lands, when its first computation lands at the
    configurations the continuation starts from. -/
private theorem LandsAtK.bind {α β : Type v} {F : List (Frame P R Hdr)} {sc : String}
    {cur : MAnyConfig P R (CmdExt P)} {pend : List R.Event} {s0 : MState P R}
    {x : MachM R (α × List R.Event)} {k : α × List R.Event → MachM R (β × List R.Event)}
    {G1 : α → MAnyConfig P R (CmdExt P)} {G : β → MAnyConfig P R (CmdExt P)}
    {r : Except (Exit PEmpty.{v + 1} R.Event) (β × List R.Event) × MState P R}
    (h : (x >>= k) s0 = some r)
    (hx : ∀ r1, x s0 = some r1 → LandsAtK R Kr F sc cur pend s0 G1 r1)
    (hk : ∀ a p' s1 r, k (a, p') s1 = some r → LandsAtK R Kr F sc (G1 a) p' s1 G r) :
    LandsAtK R Kr F sc cur pend s0 G r := by
  rcases M.bind_eq_some h with ⟨e, s1, he, rfl⟩ | ⟨⟨a, p'⟩, s1, he, hk'⟩
  · exact hx _ he
  · exact ReachesK.of_eq R (hx _ he) (hk a p' s1 r hk')

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- A finished computation that reads `g` lands where its continuation lands, when the runner
    reads `g` the same way. -/
private theorem LandsAtK.guard {δ β : Type v} {F : List (Frame P R Hdr)} {sc : String}
    {cur : MAnyConfig P R (CmdExt P)} {pend : List R.Event} {s0 : MState P R} {g : MachM R δ}
    {y : δ → MachM R (β × List R.Event)} {k : δ → MAnyConfig P R (CmdExt P)}
    {G : β → MAnyConfig P R (CmdExt P)}
    {r : Except (Exit PEmpty.{v + 1} R.Event) (β × List R.Event) × MState P R}
    (h : (g >>= y) s0 = some r)
    (hm : Kr ⟨setPend F pend, sc, cur⟩ = g >>= fun b => Kr ⟨setPend F pend, sc, k b⟩)
    (hy : ∀ b s1 r, y b s1 = some r → LandsAtK R Kr F sc (k b) pend s1 G r) :
    LandsAtK R Kr F sc cur pend s0 G r := by
  rcases M.bind_eq_some h with ⟨e, s1, he, rfl⟩ | ⟨b, s1, he, hy'⟩
  · show _ = _
    rw [hm, M.bind_apply, he]
  · refine ReachesK.of_eq R ?_ (hy b s1 r hy')
    rw [hm, M.bind_apply, he]

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- A `pure` result lands at its own configuration. -/
private theorem LandsAtK.pure {α : Type v} {F : List (Frame P R Hdr)} {sc : String}
    {cur : MAnyConfig P R (CmdExt P)} {pend : List R.Event} {s0 : MState P R} {a : α}
    {G : α → MAnyConfig P R (CmdExt P)}
    {r : Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R}
    (h : (Pure.pure (a, pend) : MachM R (α × List R.Event)) s0 = some r)
    (hm : Kr ⟨setPend F pend, sc, cur⟩ = Kr ⟨setPend F pend, sc, G a⟩) :
    LandsAtK R Kr F sc cur pend s0 G r := by
  cases h
  exact congrFun hm s0

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Delivering events and returning `a` lands at `G a`, from the runner after the delivery of the
    same events at `G a`. -/
private theorem reachesK_emit {α : Type v} (F : List (Frame P R Hdr)) (sc : String)
    (evs pend : List R.Event) (a : α) (G : α → MAnyConfig P R (CmdExt P)) (s1 : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R)
    (h : (emit R chk F.isEmpty evs pend >>= fun p => Pure.pure (a, p)) s1 = some r) :
    ReachesK R Kr ((deliver R chk evs ⟨setPend F pend, sc, G a⟩ >>= Kr) s1) F sc G r := by
  rw [deliver_setPend, bind_assoc]
  simp only [pure_bind]
  rcases M.bind_eq_some h with ⟨e, s2, he, rfl⟩ | ⟨p, s2, he, hp⟩
  · show _ = _
    rw [M.bind_apply, he]
  · cases hp
    show _ = _
    rw [M.bind_apply, he]

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- `CallReachesK` is invariant under equal results. -/
private theorem CallReachesK.of_eq {lhs lhs' : Option _} {m : Machine P R Hdr} {ρ : REnv P R}
    {r : Except (Exit PEmpty.{v + 1} R.Event) (RStore P R × List R.Event) × MState P R}
    (he : lhs = lhs') (h : CallReachesK R chk Kr lhs' m ρ r) : CallReachesK R chk Kr lhs m ρ r :=
  he ▸ h

variable (D : CallMeaning R)

/-- The runner reproduces a finished command meaning, from a configuration whose step is the
    command's step and whose completion is `G`. -/
private theorem landsK_cmd (hD : CallOKK R π chk Kr fin D) {F : List (Frame P R Hdr)}
    (hK : KRuns R π mode chk Kr fin F) (sc : String)
    (cur : MAnyConfig P R (CmdExt P)) (c : CmdExt P) (ρ : REnv P R)
    (G : REnv P R → MAnyConfig P R (CmdExt P)) (hnf : cur.NonFinal)
    (hact : cur.active = some (c, ρ))
    (hstep : MAnyConfig.step R π mode sc cur = CmdStep.toCfg R ρ G <$> cmdStep R π mode sc c ρ)
    (hplug : ∀ ρ', cur.plug ρ' = G ρ') (pend : List R.Event) (s0 : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (REnv P R × List R.Event) × MState P R)
    (h : cmdMean R π mode chk D F.isEmpty sc c ρ pend s0 = some r) :
    LandsAtK R Kr F sc cur pend s0 G r := by
  rw [cmdMean_eq] at h
  have hm := runK_nonFinal R π mode chk hK pend sc cur hnf
  rw [hstep, bind_map_left] at hm
  show ReachesK R Kr (Kr ⟨setPend F pend, sc, cur⟩ s0) F sc G r
  rw [hm, M.bind_apply]
  rcases M.bind_eq_some h with ⟨e, s1, he, rfl⟩ | ⟨x, s1, he, hk⟩
  · rw [he]
    rfl
  · rw [he]
    have hx := cmdStep_returns R π mode sc c ρ s0 x s1 he
    rcases x with ⟨σ', evs⟩ | ⟨n, tyArgs, args, md, ρ'⟩
    · exact reachesK_emit R chk F sc evs pend _ G s1 r hk
    · obtain ⟨rfl, rfl⟩ := hx
      rcases M.bind_eq_some hk with ⟨e, s2, he2, rfl⟩ | ⟨⟨σ', evs⟩, s2, he2, hk2⟩
      · exact hD (n, tyArgs) args md ρ' s1 _ he2 ⟨setPend F pend, sc, cur⟩ hact
      · have hc := hD (n, tyArgs) args md ρ' s1 _ he2 ⟨setPend F pend, sc, cur⟩ hact
        refine ReachesK.of_eq R hc ?_
        rw [hplug]
        exact reachesK_emit R chk F sc evs pend _ G s2 r hk2

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
    [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- The runner from a configuration is invariant under an administrative step. -/
private theorem LandsAtK.of_run {α : Type v} {F : List (Frame P R Hdr)} {sc : String}
    {cur cur' : MAnyConfig P R (CmdExt P)} {pend : List R.Event} {s0 : MState P R}
    {G : α → MAnyConfig P R (CmdExt P)}
    {r : Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R}
    (hm : Kr ⟨setPend F pend, sc, cur⟩ = Kr ⟨setPend F pend, sc, cur'⟩)
    (h : LandsAtK R Kr F sc cur' pend s0 G r) : LandsAtK R Kr F sc cur pend s0 G r :=
  ReachesK.of_eq R (congrFun hm s0) h

/-- An outcome in a sequence context lands where the rest of the sequence lands. -/
private theorem landsK_seq_close {F : List (Frame P R Hdr)} (hK : KRuns R π mode chk Kr fin F)
    (sc : String) (K : Ctx P R)
    (ss : List (Stmt P (CmdExt P))) (o : Outcome P R) (p' : List R.Event) (s1 : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R × List R.Event) × MState P R)
    (h : Outcome.andThen (fun ρ' p' => cstmts R π mode chk D F.isEmpty sc ss ρ' p') (o, p') s1 =
      some r)
    (hss : ∀ ρ' s1 r, cstmts R π mode chk D F.isEmpty sc ss ρ' p' s1 = some r →
      LandsAtK R Kr F sc (.stmt (K.fill (.stmts ss ρ'))) p' s1 (sTgt K) r) :
    LandsAtK R Kr F sc (.stmt ((Ctx.seq K ss).fill o.toConfig)) p' s1 (sTgt K) r := by
  refine LandsAtK.of_run R
    (runK_admin_ctx' R π mode chk hK p' sc K _ _ (MConfig.nonFinal_seq _ ss)
      (MConfig.step_seq_close R π mode sc o ss))
    ?_
  rcases o with ρ' | ⟨l, ρ'⟩
  · exact hss ρ' s1 r h
  · exact LandsAtK.pure R h rfl

/-- A sequence context with no further statements lands where its outcome lands. -/
private theorem LandsAtK.seq_nil {F : List (Frame P R Hdr)} (hK : KRuns R π mode chk Kr fin F)
    {sc : String} {K : Ctx P R}
    {cur : MAnyConfig P R (CmdExt P)} {pend : List R.Event} {s0 : MState P R}
    {r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R × List R.Event) × MState P R}
    (h : LandsAtK R Kr F sc cur pend s0 (sTgt (.seq K [])) r) :
    LandsAtK R Kr F sc cur pend s0 (sTgt K) r := by
  rcases r with ⟨_ | ⟨o, p'⟩, s1⟩
  · exact h
  · refine h.trans ?_
    show Kr ⟨_, sc, .stmt (K.fill (.seq o.toConfig []))⟩ s1 = _
    rw [runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_seq _ [])
      (MConfig.step_seq_close R π mode sc o [])]
    rcases o with ρ' | ⟨l, ρ'⟩
    · rw [runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_stmts [] ρ') rfl]
      rfl
    · rfl

mutual

/-- The runner reproduces every finished meaning of a statement, in every context, below frames
    where it is a runner. -/
theorem landsK_stmt (hD : CallOKK R π chk Kr fin D) {F : List (Frame P R Hdr)}
    (hK : KRuns R π mode chk Kr fin F) (sc : String) :
    ∀ (s : Stmt P (CmdExt P)) (K : Ctx P R) (ρ : REnv P R) (pend : List R.Event) (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R × List R.Event) × MState P R),
      cstmt R π mode chk D F.isEmpty sc s ρ pend s0 = some r →
      LandsAtK R Kr F sc (.stmt (K.fill (.stmt s ρ))) pend s0 (sTgt K) r
  | .cmd c, K, ρ, pend, s0, r, h =>
    LandsAtK.bind R h (G1 := fun ρ' => .stmt (K.fill (.terminal ρ')))
      (fun r1 h1 => landsK_cmd R π mode chk D hD hK sc (.stmt (K.fill (.stmt (.cmd c) ρ))) c ρ _
        (K.fill_nonFinal (MConfig.nonFinal_stmt _ ρ))
        ((Ctx.active_fill K _).trans rfl) (step_cmd_ctx R π mode sc K c ρ)
        (fun ρ' => congrArg MAnyConfig.stmt (Ctx.plug_fill K _ ρ')) pend s0 r1 h1)
      (fun _ _ _ _ h2 => LandsAtK.pure R h2 rfl)
  | .block l ss md, K, ρ, pend, s0, r, h =>
    LandsAtK.of_run R
      (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_stmt _ ρ) rfl) <|
    LandsAtK.bind R h (G1 := sTgt (.block (some l) ρ.store K))
      (fun r1 h1 => landsK_stmts hD hK sc ss (.block (some l) ρ.store K) ρ pend s0 r1 h1)
      (fun o _ _ _ h2 => LandsAtK.pure R h2
        (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_block _ _ _)
          (MConfig.step_block_close R π mode sc _ _ o)))
  | .ite g tss ess md, K, ρ, pend, s0, r, h =>
    LandsAtK.guard R h
      (runK_admin_ctx R π mode chk hK _ sc K _ (MConfig.nonFinal_stmt _ ρ) _ _
        (step_ite R π mode sc g tss ess md ρ))
      fun b s1 r1 h1 => by
        rcases b with ⟨_ | _⟩
        · exact LandsAtK.bind R h1 (G1 := sTgt (.block none ρ.store K))
            (fun r2 h2 => landsK_stmts hD hK sc ess (.block none ρ.store K) ρ pend s1 r2 h2)
            (fun o _ _ _ h3 => LandsAtK.pure R h3
              (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_block _ _ _)
                (MConfig.step_block_close R π mode sc _ _ o)))
        · exact LandsAtK.bind R h1 (G1 := sTgt (.block none ρ.store K))
            (fun r2 h2 => landsK_stmts hD hK sc tss (.block none ρ.store K) ρ pend s1 r2 h2)
            (fun o _ _ _ h3 => LandsAtK.pure R h3
              (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_block _ _ _)
                (MConfig.step_block_close R π mode sc _ _ o)))
  | .loop g m inv body md, K, ρ, pend, s0, r, h => by
    obtain ⟨n, hn⟩ := (iter_eq_some_iff _ _ s0 r).1 h
    clear h
    induction n generalizing K ρ pend s0 r with
    | zero => cases hn
    | succ n ih =>
      simp only [iterFuel, loopStep, bind_assoc] at hn
      refine LandsAtK.guard R hn (runK_admin_ctx R π mode chk hK _ sc K _
        (MConfig.nonFinal_stmt _ ρ) _ _ (step_loop R π mode sc g m inv body md ρ))
        fun b s1 r1 h1 => ?_
      rcases b with ⟨_ | _⟩
      · exact LandsAtK.pure R h1 rfl
      · simp only [↓reduceIte, bind_assoc] at h1
        refine LandsAtK.bind R h1
          (G1 := sTgt (.block none ρ.store (.seq K [.loop g m inv body md])))
          (fun r2 h2 => landsK_stmts hD hK sc body
            (.block none ρ.store (.seq K [.loop g m inv body md])) ρ pend s1 r2 h2)
          fun o p' s2 r3 h3 => ?_
        refine LandsAtK.of_run R (runK_admin_ctx' R π mode chk hK _ sc
          (.seq K [.loop g m inv body md]) _ _ (MConfig.nonFinal_block _ _ _)
          (MConfig.step_block_close R π mode sc _ _ o)) ?_
        rcases hcb : closeBlock none ρ.store o with ρ'' | ⟨l, ρ''⟩
        · simp only [hcb, pure_bind] at h3
          refine LandsAtK.of_run R (runK_admin_ctx' R π mode chk hK _ sc K _ _
            (MConfig.nonFinal_seq _ _) rfl) ?_
          refine LandsAtK.of_run R (runK_admin_ctx' R π mode chk hK _ sc K _ _
            (MConfig.nonFinal_stmts _ ρ'') rfl) ?_
          exact LandsAtK.seq_nil R π mode chk hK (ih (.seq K []) ρ'' p' s2 r3 h3)
        · simp only [hcb, pure_bind] at h3
          exact LandsAtK.pure R h3 (runK_admin_ctx' R π mode chk hK _ sc K _ _
            (MConfig.nonFinal_seq _ _) rfl)
  | .exit l md, K, ρ, pend, s0, r, h =>
    LandsAtK.pure R h
      (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_stmt _ ρ) rfl)
  termination_by structural s => s

/-- The runner reproduces every finished meaning of a statement list, in every context, below
    frames where it is a runner. -/
theorem landsK_stmts (hD : CallOKK R π chk Kr fin D) {F : List (Frame P R Hdr)}
    (hK : KRuns R π mode chk Kr fin F) (sc : String) :
    ∀ (ss : List (Stmt P (CmdExt P))) (K : Ctx P R) (ρ : REnv P R) (pend : List R.Event)
      (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R × List R.Event) × MState P R),
      cstmts R π mode chk D F.isEmpty sc ss ρ pend s0 = some r →
      LandsAtK R Kr F sc (.stmt (K.fill (.stmts ss ρ))) pend s0 (sTgt K) r
  | [], K, ρ, _, _, _, h =>
    LandsAtK.pure R h
      (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_stmts _ ρ) rfl)
  | s :: ss, K, ρ, pend, s0, _, h =>
    LandsAtK.of_run R
      (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_stmts _ ρ) rfl) <|
    LandsAtK.bind R h (G1 := sTgt (.seq K ss))
      (fun r1 h1 => landsK_stmt hD hK sc s (.seq K ss) ρ pend s0 r1 h1)
      (fun o p' s1 r2 h2 => landsK_seq_close R π mode chk D hK sc K ss o p' s1 r2 h2
        (fun ρ' s2 r3 h3 => landsK_stmts hD hK sc ss K ρ' p' s2 r3 h3))
  termination_by structural ss => ss

end

/-- The runner reproduces every finished meaning of a structured configuration, in every context,
    below frames where it is a runner. -/
private theorem landsK_conf (hD : CallOKK R π chk Kr fin D) {F : List (Frame P R Hdr)}
    (hK : KRuns R π mode chk Kr fin F) (sc : String) :
    ∀ (c : MConfig P R (CmdExt P)) (K : Ctx P R) (pend : List R.Event) (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R × List R.Event) × MState P R),
      cconf R π mode chk D F.isEmpty sc c pend s0 = some r →
      LandsAtK R Kr F sc (.stmt (K.fill c)) pend s0 (sTgt K) r
  | .stmt s ρ, K, pend, s0, r, h => landsK_stmt R π mode chk D hD hK sc s K ρ pend s0 r h
  | .stmts ss ρ, K, pend, s0, r, h => landsK_stmts R π mode chk D hD hK sc ss K ρ pend s0 r h
  | .terminal _, _, _, _, _, h => LandsAtK.pure R h rfl
  | .exiting _ _, _, _, _, _, h => LandsAtK.pure R h rfl
  | .block lbl σp c, K, pend, s0, _, h =>
    LandsAtK.bind R h (G1 := sTgt (.block lbl σp K))
      (fun r1 h1 => landsK_conf hD hK sc c (.block lbl σp K) pend s0 r1 h1)
      (fun o _ _ _ h2 => LandsAtK.pure R h2
        (runK_admin_ctx' R π mode chk hK _ sc K _ _ (MConfig.nonFinal_block _ _ _)
          (MConfig.step_block_close R π mode sc _ _ o)))
  | .seq c ss, K, pend, s0, _, h =>
    LandsAtK.bind R h (G1 := sTgt (.seq K ss))
      (fun r1 h1 => landsK_conf hD hK sc c (.seq K ss) pend s0 r1 h1)
      (fun o p' s1 r2 h2 => landsK_seq_close R π mode chk D hK sc K ss o p' s1 r2 h2
        (fun ρ' s2 r3 h3 => landsK_stmts R π mode chk D hD hK sc ss K ρ' p' s2 r3 h3))

/-- The runner reproduces every finished meaning of the remaining commands of a basic block. -/
private theorem landsK_cmds (hD : CallOKK R π chk Kr fin D) {F : List (Frame P R Hdr)}
    (hK : KRuns R π mode chk Kr fin F) (sc : String)
    (g : DetCFG P (CmdExt P)) (t : String) (tr : TransferCmd String P) :
    ∀ (cs : List (CmdExt P)) (ρ : REnv P R) (pend : List R.Event) (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (REnv P R × List R.Event) × MState P R),
      ccmds R π mode chk D F.isEmpty sc cs ρ pend s0 = some r →
      LandsAtK R Kr F sc (.cfg (.inBlock g t cs tr ρ)) pend s0
        (fun ρ' => .cfg (.inBlock g t [] tr ρ')) r
  | [], _, _, _, _, h => LandsAtK.pure R h rfl
  | c :: cs, ρ, pend, s0, _, h =>
    LandsAtK.bind R h (G1 := fun ρ' => .cfg (.inBlock g t cs tr ρ'))
      (fun r1 h1 => landsK_cmd R π mode chk D hD hK sc (.cfg (.inBlock g t (c :: cs) tr ρ)) c ρ _
        (fun _ => nofun) rfl (step_cmd_cfg R π mode sc g t c cs tr ρ) (fun _ => rfl) pend s0 r1 h1)
      (fun ρ' p' s1 r2 h2 => landsK_cmds hD hK sc g t tr cs ρ' p' s1 r2 h2)

/-- The runner reproduces a finished transfer followed by a continuation that it reproduces from
    the target block. -/
private theorem landsK_transfer {F : List (Frame P R Hdr)} (hK : KRuns R π mode chk Kr fin F) (sc : String)
    (g : DetCFG P (CmdExt P))
    (t : String) (tr : TransferCmd String P) (ρ : REnv P R) (pend : List R.Event)
    (k : (String × REnv P R × List R.Event) ⊕ (REnv P R × List R.Event) →
      MachM R (REnv P R × List R.Event))
    (hk1 : ∀ t' ρ' p' s r, k (.inl (t', ρ', p')) s = some r →
      LandsAtK R Kr F sc (.cfg (.atBlock g t' ρ')) p' s cTgt r)
    (hk2 : ∀ ρ' p' s r, k (.inr (ρ', p')) s = some r → r = (.ok (ρ', p'), s))
    (s0 : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (REnv P R × List R.Event) × MState P R)
    (h : (ctransfer R sc t tr ρ pend >>= k) s0 = some r) :
    LandsAtK R Kr F sc (.cfg (.inBlock g t [] tr ρ)) pend s0 cTgt r := by
  rcases tr with ⟨e | _, lt, lf, md⟩ | md
  · simp only [ctransfer, bind_assoc, pure_bind] at h
    refine LandsAtK.guard R h (runK_admin R π mode chk hK _ sc
      (.cfg (.inBlock g t [] (.condGoto e lt lf md) ρ)) (fun _ => nofun) _
      (fun b => .cfg (.atBlock g (if b.down then lt else lf) ρ))
      (by simp only [MAnyConfig.step, MCFGConfig.step, map_bind, map_pure]; rfl)) ?_
    exact fun b s1 r1 h1 => hk1 _ ρ pend s1 r1 h1
  · simp only [ctransfer, bind_assoc, pure_bind] at h
    refine LandsAtK.guard R h (runK_admin R π mode chk hK _ sc
      (.cfg (.inBlock g t [] (.nondetGoto lt lf md) ρ)) (fun _ => nofun) _
      (fun b => .cfg (.atBlock g (if b.down then lt else lf) ρ))
      (by simp only [MAnyConfig.step, MCFGConfig.step, map_bind, map_pure]; rfl)) ?_
    exact fun b s1 r1 h1 => hk1 _ ρ pend s1 r1 h1
  · simp only [ctransfer, pure_bind] at h
    have he := hk2 ρ pend s0 r h
    subst he
    exact congrFun (runK_admin R π mode chk hK _ sc (.cfg (.inBlock g t [] (.finish md) ρ))
      (fun _ => nofun) (Pure.pure PUnit.unit)
      (fun _ => .cfg (.terminal ρ)) rfl) s0

/-- The runner reproduces every finished fuelled iteration of the meaning of a CFG. -/
private theorem landsK_ccfg (hD : CallOKK R π chk Kr fin D) {F : List (Frame P R Hdr)}
    (hK : KRuns R π mode chk Kr fin F) (sc : String) (g : DetCFG P (CmdExt P)) :
    ∀ (n : Nat) (t : String) (ρ : REnv P R) (pend : List R.Event) (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (REnv P R × List R.Event) × MState P R),
      iterFuel (fun x => match g.blocks.lookup x.1 with
        | some b => cblock R π mode chk D F.isEmpty sc x.1 b x.2.1 x.2.2
        | none => M.stuck) n (t, ρ, pend) s0 = some r →
      LandsAtK R Kr F sc (.cfg (.atBlock g t ρ)) pend s0 cTgt r
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, t, ρ, pend, s0, r, h => by
    simp only [iterFuel] at h
    have hm := runK_nonFinal R π mode chk hK pend sc (.cfg (.atBlock g t ρ)) (fun _ => nofun)
    rcases hl : g.blocks.lookup t with _ | b
    · simp only [hl] at h
      cases h
      show _ = _
      rw [hm]
      simp only [MAnyConfig.step, MCFGConfig.step, hl]
      rfl
    · simp only [hl, cblock, bind_assoc] at h
      refine LandsAtK.of_run R (runK_admin R π mode chk hK _ sc (.cfg (.atBlock g t ρ))
        (fun _ => nofun) (Pure.pure PUnit.unit) (fun _ => .cfg (.inBlock g t b.cmds b.transfer ρ))
        (by simp only [MAnyConfig.step, MCFGConfig.step, hl]; rfl)) ?_
      refine LandsAtK.bind R h (G1 := fun ρ' => .cfg (.inBlock g t [] b.transfer ρ'))
        (fun r1 h1 => landsK_cmds R π mode chk D hD hK sc g t b.transfer b.cmds ρ pend s0 r1 h1)
        (fun ρ' p' s1 r2 h2 => landsK_transfer R π mode chk hK sc g t b.transfer ρ' p' _
          (fun t' ρ'' p'' s r h3 => landsK_ccfg hD hK sc g n t' ρ'' p'' s r h3)
          (fun _ _ _ _ h3 => by cases h3; rfl) s1 r2 h2)

/-- The runner reproduces every finished meaning of a CFG configuration. -/
theorem landsK_cfgConf (hD : CallOKK R π chk Kr fin D) {F : List (Frame P R Hdr)}
    (hK : KRuns R π mode chk Kr fin F) (sc : String) :
    ∀ (c : MCFGConfig P R (CmdExt P)) (pend : List R.Event) (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (REnv P R × List R.Event) × MState P R),
      ccfgConf R π mode chk D F.isEmpty sc c pend s0 = some r →
      LandsAtK R Kr F sc (.cfg c) pend s0 cTgt r
  | .atBlock g t ρ, pend, s0, r, h => by
    obtain ⟨n, hn⟩ := (iter_eq_some_iff _ _ s0 r).1 h
    exact landsK_ccfg R π mode chk D hD hK sc g n t ρ pend s0 r hn
  | .inBlock g t cs tr ρ, pend, s0, r, h =>
    LandsAtK.bind R h (G1 := fun ρ' => .cfg (.inBlock g t [] tr ρ'))
      (fun r1 h1 => landsK_cmds R π mode chk D hD hK sc g t tr cs ρ pend s0 r1 h1)
      (fun ρ' p' s1 r2 h2 => landsK_transfer R π mode chk hK sc g t tr ρ' p' _
        (fun t' ρ'' p'' s r h3 => by
          obtain ⟨n, hn⟩ := (iter_eq_some_iff _ _ s r).1 h3
          exact landsK_ccfg R π mode chk D hD hK sc g n t' ρ'' p'' s r hn)
        (fun _ _ _ _ h3 => by cases h3; rfl) s1 r2 h2)
  | .terminal _, _, _, _, h => LandsAtK.pure R h rfl

/-- A callee's frame returns to its caller as the procedure environment's call meaning does,
    when the active command of the caller is the call. -/
private theorem landsK_pop (m : Machine P R Hdr) (n : String) (tyArgs : Option (List P.Ty))
    (args : List (CallArg P)) (md : MetaData P) (ρ : REnv P R)
    (hact : m.cur.active = some (.call n tyArgs args md, ρ))
    (p : Procedure P (CmdExt P) Hdr)
    (σAO : RStore P R) (p' : List R.Event) (σEnd : RStore P R) (cur : MAnyConfig P R (CmdExt P))
    (hK : KRuns R π mode chk Kr fin (⟨m.cur, m.scope, p, args, σAO, p'⟩ :: m.frames))
    (hstep : Machine.step R π mode chk ⟨⟨m.cur, m.scope, p, args, σAO, p'⟩ :: m.frames, n, cur⟩ =
      Machine.pop R chk ⟨m.cur, m.scope, p, args, σAO, p'⟩ m.frames σEnd)
    (s2 : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (RStore P R × List R.Event) × MState P R)
    (h : (callExit R ρ.factory ρ.store p args σEnd >>= fun σ' =>
      Pure.pure (σ', p' ++ postEvents R ρ.factory σEnd md p)) s2 = some r) :
    CallReachesK R chk Kr
      (Kr ⟨⟨m.cur, m.scope, p, args, σAO, p'⟩ :: m.frames, n, cur⟩ s2) m ρ r := by
  have hm : Kr ⟨⟨m.cur, m.scope, p, args, σAO, p'⟩ :: m.frames, n, cur⟩ =
      callExit R ρ.factory ρ.store p args σEnd >>= fun σ' =>
        deliver R chk (p' ++ postEvents R ρ.factory σEnd md p)
          ⟨m.frames, m.scope, m.cur.plug { ρ with store := σ' }⟩ >>= Kr := by
    refine (hK p' n cur).trans ?_
    rw [show setPend (⟨m.cur, m.scope, p, args, σAO, p'⟩ :: m.frames) p' =
      ⟨m.cur, m.scope, p, args, σAO, p'⟩ :: m.frames from rfl, hstep]
    simp only [Machine.pop, hact, M.ofOption, pure_bind, bind_assoc, bind_map_left]
    rfl
  rcases M.bind_eq_some h with ⟨e, s3, he, rfl⟩ | ⟨σ', s3, he, hk⟩
  · show _ = _
    rw [hm, M.bind_apply, he]
  · cases hk
    show _ = _
    rw [hm, M.bind_apply, he]

/-- A runner below every non-empty stack of frames reproduces every finished result of the
    procedures' meaning. -/
theorem callOKK_callMeaning (hK : ∀ fr F, KRuns R π mode chk Kr fin (fr :: F)) :
    CallOKK R π chk Kr fin (callMeaning R π mode chk) := by
  refine callMeaning.fixpoint_induct R π mode chk (CallOKK R π chk Kr fin) ?_ ?_
  · apply Lean.Order.admissible_pi_apply (P := fun (key : String × Option (List P.Ty))
      (Dn : List (CallArg P) → MetaData P → REnv P R → MachM R (RStore P R × List R.Event)) =>
      ∀ args md ρ s r,
        Dn args md ρ s = some r → ∀ m : Machine P R Hdr,
          m.cur.active = some (.call key.1 key.2 args md, ρ) →
          CallLandsK R π chk Kr fin m key.1 key.2 args md ρ s r)
    intro key
    apply Lean.Order.admissible_pi_apply (P := fun args (Da : MetaData P → REnv P R →
      MachM R (RStore P R × List R.Event)) => ∀ md ρ s r,
        Da md ρ s = some r → ∀ m : Machine P R Hdr,
          m.cur.active = some (.call key.1 key.2 args md, ρ) →
          CallLandsK R π chk Kr fin m key.1 key.2 args md ρ s r)
    intro args
    apply Lean.Order.admissible_pi_apply (P := fun md (Dm : REnv P R →
      MachM R (RStore P R × List R.Event)) => ∀ ρ s r,
        Dm ρ s = some r → ∀ m : Machine P R Hdr,
          m.cur.active = some (.call key.1 key.2 args md, ρ) →
          CallLandsK R π chk Kr fin m key.1 key.2 args md ρ s r)
    intro md
    apply Lean.Order.admissible_pi_apply (P := fun ρ (Dr : MachM R (RStore P R × List R.Event)) =>
      ∀ s r, Dr s = some r → ∀ m : Machine P R Hdr,
        m.cur.active = some (.call key.1 key.2 args md, ρ) →
        CallLandsK R π chk Kr fin m key.1 key.2 args md ρ s r)
    intro ρ
    apply Lean.Order.admissible_pi_apply (P := fun s (o : Option (Except (Exit PEmpty.{v + 1}
      R.Event) (RStore P R × List R.Event) × MState P R)) =>
      ∀ r, o = some r → ∀ m : Machine P R Hdr, m.cur.active = some (.call key.1 key.2 args md, ρ) →
          CallLandsK R π chk Kr fin m key.1 key.2 args md ρ s r)
    intro s
    apply Lean.Order.admissible_pi
    intro r
    exact Lean.Order.Option.admissible_eq_some _ _
  · intro D hD ⟨n, tyArgs⟩ args md ρ s r h m hact
    rcases hp : Calls.typeInstantiatedCallee π n tyArgs with _ | p
    · simp only [callStep, hp] at h
      cases h
      show _ = _
      simp only [Machine.push, hp]
      rfl
    · simp only [callStep, hp] at h
      have hpush : (Machine.push R π m n tyArgs args md ρ >>= iterKr R Kr fin) =
          callEntry R ρ.factory ρ.store p args >>= fun σAO =>
            Kr ⟨⟨m.cur, m.scope, p, args, σAO, preEvents R ρ.factory σAO md p⟩ ::
              m.frames, n, bodyStart R p.body ⟨σAO, ρ.factory⟩⟩ := by
        simp only [Machine.push, hp, bind_assoc, pure_bind]
        rfl
      rcases M.bind_eq_some h with ⟨e, s1, he, rfl⟩ | ⟨σAO, s1, he, h1⟩
      · show _ = _
        rw [hpush, M.bind_apply, he]
      · have hl : (Machine.push R π m n tyArgs args md ρ >>= iterKr R Kr fin) s =
            Kr ⟨⟨m.cur, m.scope, p, args, σAO, preEvents R ρ.factory σAO md p⟩ ::
              m.frames, n, bodyStart R p.body ⟨σAO, ρ.factory⟩⟩ s1 := by
          rw [hpush, M.bind_apply, he]
        show CallReachesK R chk Kr _ m ρ r
        rw [hl]
        have hKF := hK ⟨m.cur, m.scope, p, args, σAO, preEvents R ρ.factory σAO md p⟩ m.frames
        cases hb : p.body with
        | cfg g =>
          rw [hb] at h1
          simp only [cbody, bind_assoc] at h1
          rcases M.bind_eq_some h1 with ⟨e, s2, he2, rfl⟩ | ⟨⟨ρ', p'⟩, s2, he2, h2⟩
          · show _ = _
            exact landsK_cfgConf R π mode chk D hD hKF n (.atBlock g g.entry _) _ s1 _ he2
          · refine CallReachesK.of_eq R chk (landsK_cfgConf R π mode chk D hD hKF n
              (.atBlock g g.entry _) _ s1 _ he2) ?_
            simp only [pure_bind] at h2
            exact landsK_pop R π mode chk m n tyArgs args md ρ hact p σAO p' _ _ (hK _ _) rfl s2 r
              h2
        | _ =>
          rw [hb] at h1
          simp only [cbody, bind_assoc] at h1
          rcases M.bind_eq_some h1 with ⟨e, s2, he2, rfl⟩ | ⟨⟨o, p'⟩, s2, he2, h2⟩
          · show _ = _
            exact landsK_stmt R π mode chk D hD hKF n _ .hole _ _ s1 _ he2
          · refine CallReachesK.of_eq R chk (landsK_stmt R π mode chk D hD hKF n _ .hole
              _ _ s1 _ he2) ?_
            rcases o with ρ' | ⟨l, ρ'⟩
            · simp only [pure_bind] at h2
              exact landsK_pop R π mode chk m n tyArgs args md ρ hact p σAO p' ρ'.store _
                (hK _ _) rfl s2 r h2
            · cases h2
              show _ = _
              exact (congrFun (hK ⟨m.cur, m.scope, p, args, σAO, p'⟩ m.frames p' n _) s2).trans rfl
end Runner

/-- The machine run from an unfinished active configuration, after one step of it. -/
theorem mrun_nonFinal (F : List (Frame P R Hdr)) (sc : String) (cur : MAnyConfig P R (CmdExt P))
    (h : cur.NonFinal) :
    mrun R π mode chk ⟨F, sc, cur⟩ = MAnyConfig.step R π mode sc cur >>= fun
      | .next c' evs => deliver R chk evs ⟨F, sc, c'⟩ >>= mrun R π mode chk
      | .call n tyArgs args md ρ =>
        Machine.push R π ⟨F, sc, cur⟩ n tyArgs args md ρ >>= iterK R π mode chk := by
  have h' := runK_nonFinal R π mode chk (kruns_mrun R π mode chk F) (headPend F) sc cur h
  rw [iterK_eq]
  cases F <;> exact h'

/-- The machine result `lhs` reproduces the compositional result `r` at the level of the frames
    `F`: a normal result `(a, p')` with final state `s1` is the machine run from the configuration
    `G a` with pending events `p'` at `s1`, and an exception is the same exception. -/
@[expose] def Reaches {α : Type v}
    (lhs : Option (Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R) × MState P R))
    (F : List (Frame P R Hdr)) (sc : String) (G : α → MAnyConfig P R (CmdExt P)) :
    Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R → Prop
  | (.ok (a, p'), s1) => lhs = mrun R π mode chk ⟨setPend F p', sc, G a⟩ s1
  | (.error e, s1) => lhs = some (.error e, s1)

/-- `Reaches` for the machine run from `cur` with pending events `pend` at `s0`. -/
abbrev LandsAt {α : Type v} (F : List (Frame P R Hdr)) (sc : String)
    (cur : MAnyConfig P R (CmdExt P)) (pend : List R.Event) (s0 : MState P R)
    (G : α → MAnyConfig P R (CmdExt P)) :
    Except (Exit PEmpty.{v + 1} R.Event) (α × List R.Event) × MState P R → Prop :=
  Reaches R π mode chk (mrun R π mode chk ⟨setPend F pend, sc, cur⟩ s0) F sc G

variable (D : CallMeaning R)

/-- The machine result `lhs` reproduces the result `r` of a call from the machine state `m` at the
    environment `ρ`: a normal result is the delivery of the call's events to the caller, completed
    by the call's final store, and an exception is the same exception. -/
@[expose] def CallReaches
    (lhs : Option (Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R) × MState P R))
    (m : Machine P R Hdr) (ρ : REnv P R) :
    Except (Exit PEmpty.{v + 1} R.Event) (RStore P R × List R.Event) × MState P R → Prop
  | (.ok (σ', evs), s1) => lhs =
      (deliver R chk evs ⟨m.frames, m.scope, m.cur.plug { ρ with store := σ' }⟩ >>=
        mrun R π mode chk) s1
  | (.error e, s1) => lhs = some (.error e, s1)

/-- The machine reproduces the procedure environment's result `r` of a call from the machine state
    `m`, through the push of the callee's frame. -/
abbrev CallLands (m : Machine P R Hdr) (n : String) (tyArgs : Option (List P.Ty))
    (args : List (CallArg P)) (md : MetaData P) (ρ : REnv P R) (s : MState P R) :
    Except (Exit PEmpty.{v + 1} R.Event) (RStore P R × List R.Event) × MState P R → Prop :=
  CallReaches R π mode chk ((Machine.push R π m n tyArgs args md ρ >>= iterK R π mode chk) s) m ρ

/-- Every finished result of the procedure environment is reproduced by the machine, from every
    machine state whose active command is the call. -/
@[expose] def CallOK : Prop :=
  ∀ key args md ρ s r, D key args md ρ s = some r → ∀ m : Machine P R Hdr,
    m.cur.active = some (.call key.1 key.2 args md, ρ) →
    CallLands R π mode chk m key.1 key.2 args md ρ s r

/-- `CallOK` is `CallOKK` for the machine run. -/
private theorem callOKK_of_callOK (hD : CallOK R π mode chk D) :
    CallOKK R π chk (mrun R π mode chk) id D := by
  intro key args md ρ s r h m hm
  have := hD key args md ρ s r h m hm
  simp only [CallLands, iterK_eq] at this
  exact this

/-- The machine reproduces every finished meaning of a structured configuration, in every
    context and below every stack of frames. -/
theorem lands_conf (hD : CallOK R π mode chk D) (F : List (Frame P R Hdr)) (sc : String) :
    ∀ (c : MConfig P R (CmdExt P)) (K : Ctx P R) (pend : List R.Event) (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R × List R.Event) × MState P R),
      cconf R π mode chk D F.isEmpty sc c pend s0 = some r →
      LandsAt R π mode chk F sc (.stmt (K.fill c)) pend s0 (sTgt K) r :=
  landsK_conf R π mode chk D (callOKK_of_callOK R π mode chk D hD)
    (kruns_mrun R π mode chk F) sc

/-- The machine reproduces every finished meaning of a CFG configuration. -/
theorem lands_cfgConf (hD : CallOK R π mode chk D) (F : List (Frame P R Hdr)) (sc : String) :
    ∀ (c : MCFGConfig P R (CmdExt P)) (pend : List R.Event) (s0 : MState P R)
      (r : Except (Exit PEmpty.{v + 1} R.Event) (REnv P R × List R.Event) × MState P R),
      ccfgConf R π mode chk D F.isEmpty sc c pend s0 = some r →
      LandsAt R π mode chk F sc (.cfg c) pend s0 cTgt r :=
  landsK_cfgConf R π mode chk D (callOKK_of_callOK R π mode chk D hD)
    (kruns_mrun R π mode chk F) sc

/-- The machine reproduces every finished result of the procedures' meaning. -/
theorem callOK_callMeaning : CallOK R π mode chk (callMeaning R π mode chk) := by
  intro key args md ρ s r h m hm
  have hc := callOKK_callMeaning R π mode chk (fun fr F => kruns_mrun R π mode chk (fr :: F))
    key args md ρ s r h m hm
  simp only [CallLandsK, CallLands] at hc ⊢
  rw [iterK_eq]
  exact hc

/-- **compositional ⇒ machine.** Every finished run of `cdenote` is a finished run of `denote`,
    with the same result and final state. -/
theorem denote_of_cdenote (scope : String) (c : MAnyConfig P R (CmdExt P)) (s : MState P R)
    (r : Except (Exit PEmpty.{v + 1} R.Event) (Outcome P R) × MState P R)
    (h : cdenote R π mode chk scope c s = some r) : denote R π mode chk scope c s = some r := by
  have hD := callOK_callMeaning R π mode chk
  rcases c with c | c
  · simp only [cdenote, M.map_apply] at h
    rcases hc : cconf R π mode chk (callMeaning R π mode chk) true scope c [] s with
      _ | ⟨_ | ⟨o, p'⟩, s1⟩ <;> rw [hc] at h <;> cases h
    · exact lands_conf R π mode chk _ hD [] scope c .hole [] s _ hc
    · refine (lands_conf R π mode chk _ hD [] scope c .hole [] s _ hc).trans ?_
      rw [mrun, iter_unfold]
      rcases o with ρ' | ⟨l, ρ'⟩ <;> rfl
  · simp only [cdenote, M.map_apply] at h
    rcases hc : ccfgConf R π mode chk (callMeaning R π mode chk) true scope c [] s with
      _ | ⟨_ | ⟨ρ', p'⟩, s1⟩ <;> rw [hc] at h <;> cases h
    · exact lands_cfgConf R π mode chk _ hD [] scope c [] s _ hc
    · refine (lands_cfgConf R π mode chk _ hD [] scope c [] s _ hc).trans ?_
      rw [mrun, iter_unfold]
      rfl

end CompToMachine

/-! ## The equivalence -/

/-- **Equivalence with the machine.** For every runtime, procedure table, call mode, check reading,
    scope and configuration, the compositional semantics equals the machine's denotation as a
    function of the monad state: the same finished results with the same final states, and
    divergence (`none`) in the same states. -/
theorem cdenote_eq_denote (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (chk : R.Event → Bool) (scope : String) (c : MAnyConfig P R (CmdExt P)) :
    cdenote R π mode chk scope c = denote R π mode chk scope c := by
  funext s
  cases hd : denote R π mode chk scope c s with
  | some r => exact cdenote_of_denote R π mode chk scope c s r hd
  | none =>
    cases hc : cdenote R π mode chk scope c s with
    | none => rfl
    | some r => exact absurd (hd.symm.trans (denote_of_cdenote R π mode chk scope c s r hc)) nofun

end -- public section

end Imperative.Monadic
