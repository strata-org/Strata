/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LangDef
public import Strata.Transform.Specification
public import Strata.Languages.Cortex.SemanticsProps
import all Strata.Languages.Cortex.Module
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.Util.ListUtilsProps

/-! # Properties of the Cortex event-trace language

## Key theorems

- `cortex_traceStar_iff_cfg`: the bridge to Imperative's CFG relation. On an entry without
  postconditions whose frame's body has no handlers and only base commands, a Cortex run to
  `done` is exactly a run of `StepCFGE` with `EvalCmdE` on the erased CFG, with the same
  events.
-/

namespace Cortex.Sem

open Imperative Lambda Strata.Logic Imperative.Specification.Transform

public section

/-! ## Bridge to Imperative's CFG relation -/

/-- With no checks of a normal return, the commands the relation runs for a block of base
commands are its commands with their constraint checks. -/
private theorem blockCmds_liftBlock {Γ : UnorderedProgram} {fr : Fr} (hx : fr.exits = [])
    (b : DetBlock Label (Cmd Core.Expression) Core.Expression) :
    fr.blockCmds Γ (liftBlock b) = (b.cmds.flatMap (checkedBaseCmd Γ fr.vars)).map .cmd := by
  simp only [Fr.blockCmds, liftBlock, hx, List.map_nil, List.flatMap_map, List.map_flatMap,
    checkedCmd]
  cases b.transfer <;> simp

/-- A base command's step whose writes are safe in the heap `h`: the step of `EvalCmdE`, where
every value the command binds differently is `Null` or allocated in `h` (`SafeRef`), or is an
object (`WriteSafe`). This is the base-command step the
relation takes in a state whose heap is `h`. -/
@[expose] def SafeEvalCmdE (h : SemValue) : EvalCmdParamE Core.Expression (Cmd Core.Expression)
    (Event Core.Expression) :=
  fun f σ c σ' evs => EvalCmdE Core.Expression f σ c σ' evs ∧
    (∀ x v, σ' x = some v → σ x ≠ some v → WriteSafe f h v)

/-- No command the relation runs for a block of the CFG `g`, a base command or a constraint
check of it (`checkedBaseCmd`), reads `$heap` (`Cmd.readsHeap`): `g` initializes or havocs no
variable of a class or array type, whose constraint has an allocation conjunct. -/
@[expose] def NoHeapChecks (Γ : UnorderedProgram)
    (g : DetCFG Core.Expression (Cmd Core.Expression)) : Prop :=
  ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds.flatMap
    (checkedBaseCmd Γ (constrainedVars Γ [] (some ⟨liftCFG g, [], false, []⟩))),
    c.readsHeap = false

/-- The configurations of a Cortex run of the CFG of the frame `fr` over `liftCFG g`, with the
heap `h`, and of the CFG run over `eraseCFG Γ g` that correspond: the same label, commands and
environment, a normal return corresponding to the CFG's end. -/
private inductive BridgeRel (Γ : UnorderedProgram)
    (g : DetCFG Core.Expression (Cmd Core.Expression))
    (fr : Fr) (h : SemValue) :
    CConfig → CFGConfig String (Cmd Core.Expression) Core.Expression → Prop where
  | atBlock (t : Label) (ρ : Imperative.Env Core.Expression) :
      BridgeRel Γ g fr h (.atBlock (fr.cfg Γ) t ⟨ρ, h, none⟩) (.atBlock (eraseCFG Γ g) t ρ)
  | inBlock (t : Label) (cs : List (Cmd Core.Expression))
      (tr : DetTransferCmd Label Core.Expression) (ρ : Imperative.Env Core.Expression)
      (hcs : ∀ c ∈ cs, c.readsHeap = false) :
      BridgeRel Γ g fr h (.inBlock (fr.cfg Γ) t (cs.map .cmd) tr ⟨ρ, h, none⟩)
        (.inBlock (eraseCFG Γ g) t (cs.map (eraseCmd Γ)) (mapTransfer (eraseExpr Γ) tr) ρ)
  | returned (ρ : Imperative.Env Core.Expression) :
      BridgeRel Γ g fr h (.returned ⟨ρ, h, none⟩) (.terminal ρ)

/-- A Cortex run to a normal return over `liftCFG g`, of a CFG whose constraint checks do not
read the heap (`NoHeapChecks`: `g` initializes or havocs no variable of a class or array type,
so no check reads `$heap`), has a corresponding CFG run to the end with the same trace. -/
private theorem bridge_fwd {Γ g fr h} (hu : NoHeapChecks Γ g) (hb : fr.body.cfg = liftCFG g)
    (hv : fr.vars = constrainedVars Γ [] (some ⟨liftCFG g, [], false, []⟩)) (hx : fr.exits = [])
    {c ε c'} (hrun : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c ε c') :
    ∀ {d s}, c' = .returned s → BridgeRel Γ g fr h c d →
      StepCFGStarE Core.Expression (SafeEvalCmdE h) d ε (.terminal s.env) := by
  induction hrun with
  | refl =>
    rintro d s rfl hr
    cases hr
    exact .refl _
  | step _ _ _ _ _ hs _ ih =>
    intro d s hc hr
    cases hr with
    | atBlock t ρ =>
      obtain ⟨hs⟩ := hs
      cases hs with
      | fetch hl =>
        obtain ⟨blk, hblk, rfl⟩ := lookup_frCfg.1 hl
        rw [hb] at hblk
        obtain ⟨b, hb', rfl⟩ :=
          Option.map_eq_some_iff.1
            ((List.lookup_map_snd_map (fun _ => liftBlock) t _).symm.trans hblk)
        simp only [BlockLike.commands, BlockLike.transfer, blockCmds_liftBlock hx, hv] at ih
        have hl' := (List.lookup_map_snd_map
          (fun _ => eraseBlock Γ (constrainedVars Γ [] (some ⟨liftCFG g, [], false, []⟩)))
          t g.blocks).trans (congrArg _ hb')
        exact .step _ _ _ _ _ (.fetch hl')
          (ih hc (.inBlock t _ b.transfer _ (hu _ (List.mem_of_lookup_eq_some hb'))))
    | inBlock t cs tr ρ hcs =>
      cases cs with
      | cons c cs =>
        cases hs with
        | base hs =>
          cases hs with
          | @step_cmd _ _ _ _ _ _ _ m' _ hev =>
            obtain ⟨σ₁, h₁⟩ := m'
            cases hev with
            | baseState hst hsafe =>
              obtain ⟨σ', hev, heq⟩ := evalCState_iff.1 hst
              cases heq
              exact .step _ _ _ _ _ (.step_cmd ⟨hev, hsafe⟩)
                (ih hc (.inBlock t cs tr _ fun c hc => hcs c (.tail _ hc)))
            | check hr _ => exact absurd (hcs _ (.head _)) (by simp [hr])
        | cmd_caught hev hx | cmd_uncaught_throws hev hx | cmd_uncaught_nothrows hev hx =>
          cases hev with
          | baseState hst =>
            obtain ⟨_, _, rfl⟩ := evalCState_iff.1 hst
            cases hx
          | check => cases hx
      | nil =>
        cases tr with
        | condGoto e lt lf md =>
          obtain ⟨hs⟩ := hs
          cases hs with
          | goto_true hv => exact .step _ _ _ _ _ (.goto_true hv) (ih hc (.atBlock lt _))
          | goto_false hv => exact .step _ _ _ _ _ (.goto_false hv) (ih hc (.atBlock lf _))
        | finish md =>
          obtain ⟨⟨⟩⟩ := hs
          exact .step _ _ _ _ _ .finish (ih hc (.returned _))
    | returned => exact absurd hs StepCortex.returned_no_step

/-- A CFG run to `.terminal ρ'` over `eraseCFG Γ g`, of a CFG whose constraint checks do not read
the heap (`NoHeapChecks`, as in `bridge_fwd`), has a corresponding Cortex run over `liftCFG g` to a
normal return in the environment `ρ'` with the same trace. -/
private theorem bridge_bwd {Γ g fr h} (hu : NoHeapChecks Γ g) (hb : fr.body.cfg = liftCFG g)
    (hv : fr.vars = constrainedVars Γ [] (some ⟨liftCFG g, [], false, []⟩)) (hx : fr.exits = [])
    {d τ d'} (hrun : StepCFGStarE Core.Expression (SafeEvalCmdE h) d τ d') :
    ∀ {c ρ'}, d' = .terminal ρ' → BridgeRel Γ g fr h c d →
      ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c τ (.returned ⟨ρ', h, none⟩) := by
  induction hrun with
  | refl =>
    rintro c ρ' rfl hr
    cases hr with
    | returned ρ => exact .refl _
  | step _ _ _ _ _ hs _ ih =>
    intro c ρ' hc hr
    cases hr with
    | atBlock t ρ =>
      cases hs with
      | @fetch _ _ f σ _ hl =>
        obtain ⟨b, hb', rfl⟩ :=
          Option.map_eq_some_iff.1
            ((List.lookup_map_snd_map (fun _ => eraseBlock Γ _) t _).symm.trans hl)
        have hl' : List.lookup t fr.body.cfg.blocks = some (liftBlock b) :=
          hb ▸ (List.lookup_map_snd_map (fun _ => liftBlock) t g.blocks).trans (congrArg _ hb')
        have hstep : StepCortex Γ (EvalIRCmd Γ) _ _ _ :=
          .base (.fetch (smallStep := cortexConfig) (f := f) (m := (σ, h))
            (lookup_frCfg (Γ := Γ) |>.2 ⟨_, hl', rfl⟩))
        simp only [BlockLike.commands, BlockLike.transfer, blockCmds_liftBlock hx, hv] at hstep
        exact .step _ _ _ _ _ hstep
          (ih hc (.inBlock t _ b.transfer _ (hu _ (List.mem_of_lookup_eq_some hb'))))
    | inBlock t cs tr ρ hcs =>
      cases cs with
      | cons c cs =>
        cases hs with
        | @step_cmd _ _ _ _ _ f σ σ' _ hev =>
          exact .step _ _ _ _ _ (.base (.step_cmd (smallStep := cortexConfig) (c := IRCmd.cmd c)
              (cs := cs.map IRCmd.cmd) (f := f) (m := (σ, h)) (m' := (σ', h))
              (EvalIRCmd.baseState (evalCState_iff.2 ⟨_, hev.1, rfl⟩) hev.2 (hcs _ (.head _)))))
              (ih hc (.inBlock t cs tr _ fun c hc => hcs c (.tail _ hc)))
      | nil =>
        cases tr with
        | condGoto e lt lf md =>
          cases hs with
          | @goto_true _ _ _ _ _ _ f σ hv =>
            exact .step _ _ _ _ _ (.base (.goto_true (c := e) (f := f) (m := (σ, h)) hv))
              (ih hc (.atBlock lt _))
          | @goto_false _ _ _ _ _ _ f σ hv =>
            exact .step _ _ _ _ _ (.base (.goto_false (c := e) (f := f) (m := (σ, h)) hv))
              (ih hc (.atBlock lf _))
        | finish md =>
          cases hs with
          | @finish _ _ _ f σ =>
            exact .step _ _ _ _ _ (StepCortex.base (.finish (f := f) (m := (σ, h))))
              (ih hc (.returned _))
    | returned => cases hs

/-- The bridge to Imperative's CFG relation: for an entry without postconditions whose frame's
body is a CFG `g` of base commands with no handlers, in which no command reads the heap
(`NoHeapChecks`: `g` initializes or havocs no variable of a class or array type, so no
constraint check reads `$heap`), a Cortex run from the entry to `done ρ'` emitting `τ` is exactly
a run of `StepCFGE` from the entry of the erased CFG to `.terminal ρ'` emitting `τ` whose command
steps are `SafeEvalCmdE` steps in the heap the run starts from: every value a command writes is
`Null`, allocated there, or an object. Base commands leave the heap unchanged, so that heap is the
one of the whole run. -/
theorem cortex_traceStar_iff_cfg {prog : Program} {g : DetCFG Core.Expression (Cmd Core.Expression)}
    {st : Entry} {ρ ρ' : Imperative.Env Core.Expression} {τ : Trace Core.Expression}
    (hb : st.frame.body = ⟨liftCFG g, [], false, []⟩) (he : st.ensures = [])
    (hu : NoHeapChecks prog.ctx g) :
    (EventLang.cortex prog).traceStar ((EventLang.cortex prog).stmtCfg st ρ) τ (.done ρ') ↔
      StepCFGStarE Core.Expression (SafeEvalCmdE (entryHeap ρ.factory ρ.store))
        (.atBlock (eraseCFG prog.ctx g) g.entry ρ) τ (.terminal ρ') := by
  have hcfg : st.frame.body.cfg = liftCFG g := by rw [hb]
  have hentry : st.frame.body.cfg.entry = g.entry := by rw [hcfg]; rfl
  have hv : (st.frame.toFr prog.ctx).vars =
      constrainedVars prog.ctx [] (some ⟨liftCFG g, [], false, []⟩) := by
    simp only [Frame.toFr, hb]
  have hens : ∀ σ₀ s, ensuresEvents prog.ctx st.ensures st.frame.inputs st.frame.outputs σ₀ s =
      [] := fun _ _ => by simp [ensuresEvents, postEvents, he]
  simp only [EventLang.cortex, EventLang.traceStar, StepProc.run_done_iff, hens,
    List.append_nil, Frame.entryCfg, hentry]
  constructor
  · rintro ⟨s, _, rfl, h, rfl⟩
    exact bridge_fwd (fr := st.frame.toFr _) hu hcfg hv rfl h rfl (.atBlock _ ρ)
  · exact fun h => ⟨_, _, rfl, bridge_bwd (fr := st.frame.toFr _) hu hcfg hv rfl h rfl
      (.atBlock _ ρ), rfl⟩

/-- The direction of the bridge a verification argument uses: a Cortex run from the entry
of an entry without postconditions whose frame's body is a CFG `g` of base commands with no
handlers, in which no command reads the heap (`NoHeapChecks`: no variable of a class or array
type is initialized or havocked, so no constraint check reads `$heap`), is a run of `StepCFGE`
with `EvalCmdE` over the erased CFG with the same trace. -/
theorem cortex_traceStar_cfg {prog : Program} {g : DetCFG Core.Expression (Cmd Core.Expression)}
    {st : Entry} {ρ ρ' : Imperative.Env Core.Expression} {τ : Trace Core.Expression}
    (hb : st.frame.body = ⟨liftCFG g, [], false, []⟩) (he : st.ensures = [])
    (hu : NoHeapChecks prog.ctx g)
    (h : (EventLang.cortex prog).traceStar ((EventLang.cortex prog).stmtCfg st ρ) τ
      (.done ρ')) :
    StepCFGStarE Core.Expression (EvalCmdE Core.Expression)
      (.atBlock (eraseCFG prog.ctx g) g.entry ρ) τ (.terminal ρ') :=
  ReflTransTrace.imp (fun _ _ _ => StepCFGE.imp fun _ _ _ _ _ h => h.1)
    ((cortex_traceStar_iff_cfg hb he hu).1 h)

end -- public section

end Cortex.Sem
