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

- `cortex_entryCfg_split`, `cortex_entryCfg_run`: a run from the start of an entry frame runs the
  entry checks of its procedure and then runs from the entry block of its body.
- `cortex_traceStar_iff_cfg`: the bridge to Imperative's CFG relation. On an entry without
  postconditions whose frame's body has no handlers and only base commands, and whose procedure
  has no parameters, a Cortex run to `done` is exactly a run of `StepCFGE` with `EvalCmdE` on the
  erased CFG, with the same events.
-/

namespace Cortex.Sem

open Imperative Lambda Strata.Logic Imperative.Specification.Transform

public section

/-! ## The start of a run

A run of an entry frame first runs the entry checks of its procedure, assumptions that keep
the state, and then jumps to the entry block of its body. -/

/-- Every entry check of a procedure is an assumption. -/
theorem entryChecks_assume {Γ : UnorderedProgram} {p : Procedure} {c : Cmd Core.Expression}
    (h : c ∈ entryChecks Γ p) : ∃ l e md, c = .assume l e md := by
  simp only [entryChecks, checkVar, checkOf, List.mem_flatMap] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  · split at h
    · cases h
    · exact ⟨_, _, _, List.mem_singleton.1 (by simpa using h)⟩
  · cases h

/-- The procedure an entry frame runs is the procedure of its name with the frame's body. -/
theorem Frame.procOf_some {Γ : UnorderedProgram} {st : Frame} {p : Procedure}
    (h : Γ.findProcedure? st.proc = some p) : st.procOf Γ = { p with body := some st.body } := by
  simp only [Frame.procOf, h]

/-- The procedure an entry frame runs is the procedure of its name when that has the frame's
body. -/
theorem Frame.procOf_eq {Γ : UnorderedProgram} {st : Frame} {p : Procedure}
    (h : Γ.findProcedure? st.proc = some p) (hb : p.body = some st.body) : st.procOf Γ = p := by
  rw [Frame.procOf_some h, ← hb]

/-- The inputs of the procedure an entry frame runs: those of the procedure of its name, and none
when the program has no procedure of that name. -/
theorem Frame.procOf_inputs (Γ : UnorderedProgram) (st : Frame) :
    (st.procOf Γ).inputs = ((Γ.findProcedure? st.proc).map (·.inputs)).getD [] := by
  unfold Frame.procOf
  split <;> simp_all

/-- A store that binds every input of the procedure an entry frame runs in `Γ` gives a store that
binds every input of the procedure a frame of the same name runs in `Γ'`, when each procedure of
that name in `Γ'` has the input names of one in `Γ`, and the second store binds every name the
first binds. -/
theorem Frame.inputsBound_of {Γ Γ' : UnorderedProgram} {st st' : Frame} {σ σ' : Store}
    (hp : st'.proc = st.proc)
    (hf : ∀ p', Γ'.findProcedure? st.proc = some p' →
      ∃ p, Γ.findProcedure? st.proc = some p ∧ p.inputs.map Prod.fst = p'.inputs.map Prod.fst)
    (hσ : ∀ x, (σ x).isSome → (σ' x).isSome)
    (h : ∀ xt ∈ (st.procOf Γ).inputs, (σ xt.1).isSome) :
    ∀ xt ∈ (st'.procOf Γ').inputs, (σ' xt.1).isSome := by
  intro xt hxt
  rw [Frame.procOf_inputs, hp] at hxt
  cases hq : Γ'.findProcedure? st.proc with
  | none => simp [hq] at hxt
  | some p' =>
    obtain ⟨p, hp', hi⟩ := hf p' hq
    simp only [hq, Option.map_some, Option.getD_some] at hxt
    obtain ⟨yt, hyt, hy⟩ : ∃ yt ∈ p.inputs, yt.1 = xt.1 :=
      List.mem_map.1 (hi ▸ List.mem_map_of_mem (f := Prod.fst) hxt)
    exact hσ _ (hy ▸ h yt (by rw [Frame.procOf_inputs, hp']; exact hyt))

/-- An assumption steps, keeping the state, with the event of its check in the store it reads
(`stateCheckEvents`); it is the only step of an assumption. -/
private theorem assume_step_iff {Γ : UnorderedProgram} {s s' : CState} {l : String} {e : Expr}
    {md : MD} {evs : Trace Core.Expression} :
    EvalIRCmd Γ s (.cmd (.assume l e md)) s' evs ↔
      s' = s ∧ evs = stateCheckEvents Γ [.assume l e md] s := by
  constructor
  · intro hev
    cases hev with
    | baseState hst _ hr =>
      obtain ⟨σ', hev, rfl⟩ := evalCState_iff.1 hst
      cases hev
      simp [stateCheckEvents, checkEvents, hr, eraseCmd, mapBaseCmd, Cmd.emittedEvents]
    | check hr hev =>
      cases hev
      simp [stateCheckEvents, checkEvents, hr, eraseCmd, mapBaseCmd, Cmd.emittedEvents]
  · rintro ⟨h₁, rfl⟩
    rw [h₁]
    cases hr : (Cmd.assume l e md).readsHeap
    · simpa [stateCheckEvents, checkEvents, hr, eraseCmd, mapBaseCmd, Cmd.emittedEvents] using
        EvalIRCmd.base (Γ := Γ) .eval_assume nofun hr
    · simpa [stateCheckEvents, checkEvents, hr, eraseCmd, mapBaseCmd, Cmd.emittedEvents] using
        EvalIRCmd.check (Γ := Γ) hr .eval_assume

/-- Assumptions at the head of a block run, in a state with no exception, keeping the state, and
emit the events of their checks. -/
theorem assumes_steps {Γ : UnorderedProgram} {cfg : CFG Label IBlock} {t : Label}
    {tr : TransferCmd Label Core.Expression} {s : CState} {rest : List IRCmd}
    (hs : s.exn = none) :
    ∀ cs : List (Cmd Core.Expression), (∀ c ∈ cs, ∃ l e md, c = .assume l e md) →
      ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) (.inBlock cfg t (cs.map .cmd ++ rest) tr s)
        (stateCheckEvents Γ cs s) (.inBlock cfg t rest tr s)
  | [], _ => .refl _
  | c :: cs, h => by
    obtain ⟨l, e, md, rfl⟩ := h c (.head _)
    exact .step _ _ _ _ _ (stepCmd (assume_step_iff.2 ⟨rfl, rfl⟩) rfl hs)
      (assumes_steps hs cs fun c hc => h c (.tail _ hc))

/-- A run from a block whose remaining commands are assumptions followed by a jump to `l`, in a
state with no exception, either stops among them, with the state kept and the events of the
assumptions it ran, or runs them all and then runs from the block `l` in the same state. -/
private theorem assumes_split {Γ : UnorderedProgram} {cfg : CFG Label IBlock} {t l : Label} {md : MD}
    {s : CState} (hs : s.exn = none) :
    ∀ cs : List (Cmd Core.Expression), (∀ c ∈ cs, ∃ l e md, c = .assume l e md) →
      ∀ {τ c}, ReflTransTrace (StepCortex Γ (EvalIRCmd Γ))
        (.inBlock cfg t (cs.map .cmd) (.jump l md) s) τ c →
      (∃ cs₁ cs₂, cs = cs₁ ++ cs₂ ∧ τ = stateCheckEvents Γ cs₁ s ∧
        c = .inBlock cfg t (cs₂.map .cmd) (.jump l md) s) ∨
      ∃ τ₂, τ = stateCheckEvents Γ cs s ++ τ₂ ∧
        ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) (.atBlock cfg l s) τ₂ c
  | cs, _, _, _, .refl _ => .inl ⟨[], cs, rfl, rfl, rfl⟩
  | [], _, _, _, .step _ _ _ _ _ hst hr => by
    refine .inr ⟨_, rfl, ?_⟩
    obtain ⟨⟨σ, f⟩, h, e⟩ := s
    dsimp only at hs
    subst hs
    obtain ⟨hst⟩ := hst
    cases hst with
    | goto_true => exact hr
    | goto_false => exact hr
  | c :: cs, h, _, _, .step _ _ _ _ _ hst hr => by
    obtain ⟨l', e, md', rfl⟩ := h c (.head _)
    have hev : ∀ {s' evs}, EvalIRCmd Γ s (.cmd (.assume l' e md')) s' evs →
        s' = s ∧ evs = stateCheckEvents Γ [.assume l' e md'] s := assume_step_iff.1
    obtain ⟨⟨σ, f⟩, hp, ex⟩ := s
    dsimp only at hs
    subst hs
    cases hst with
    | base hst =>
      cases hst with
      | @step_cmd _ _ _ _ _ _ _ m' _ hst =>
        obtain ⟨σ', h'⟩ := m'
        obtain ⟨he, rfl⟩ := hev hst
        cases he
        rcases assumes_split rfl cs (fun c hc => h c (.tail _ hc)) hr with
          ⟨cs₁, cs₂, rfl, rfl, rfl⟩ | ⟨τ₂, rfl, hr₂⟩
        · exact .inl ⟨_ :: cs₁, cs₂, rfl, rfl, rfl⟩
        · exact .inr ⟨τ₂, by simp [stateCheckEvents], hr₂⟩
    | cmd_caught hst hx | cmd_uncaught_throws hst hx | cmd_uncaught_nothrows hst hx =>
      cases (hev hst).1 ▸ hx

/-- A run from the start of an entry frame either stops among the entry checks of the frame's
procedure, with the start state and the events of the checks it ran, or runs them all and then
runs from the entry block of the frame's body in the start state. -/
theorem cortex_entryCfg_split {Γ : UnorderedProgram} {st : Frame}
    {ρ : Imperative.Env Core.Expression} {τ : Trace Core.Expression} {c : CConfig}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) (st.entryCfg Γ ρ) τ c) :
    (∃ cs₁ cs₂, entryChecks Γ (st.procOf Γ) = cs₁ ++ cs₂ ∧
      τ = stateCheckEvents Γ cs₁ ⟨ρ, entryHeap ρ.factory ρ.store, none⟩ ∧
      c = .inBlock ((st.toFr Γ).cfg Γ) st.body.cfg.entry (cs₂.map .cmd) (.jump st.body.cfg.entry)
        ⟨ρ, entryHeap ρ.factory ρ.store, none⟩) ∨
    ∃ τ₂, τ = stateCheckEvents Γ (entryChecks Γ (st.procOf Γ))
        ⟨ρ, entryHeap ρ.factory ρ.store, none⟩ ++ τ₂ ∧
      ReflTransTrace (StepCortex Γ (EvalIRCmd Γ))
        (.atBlock ((st.toFr Γ).cfg Γ) st.body.cfg.entry ⟨ρ, entryHeap ρ.factory ρ.store, none⟩) τ₂ c :=
  assumes_split rfl _ (fun _ => entryChecks_assume) h

/-- A run from the entry block of an entry frame, in the start state, extends to a run from the
start of the frame that first runs the entry checks of its procedure. -/
theorem cortex_entryCfg_run {Γ : UnorderedProgram} {st : Frame}
    {ρ : Imperative.Env Core.Expression} {τ : Trace Core.Expression} {c : CConfig}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ))
      (.atBlock ((st.toFr Γ).cfg Γ) st.body.cfg.entry ⟨ρ, entryHeap ρ.factory ρ.store, none⟩) τ c) :
    ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) (st.entryCfg Γ ρ)
      (stateCheckEvents Γ (entryChecks Γ (st.procOf Γ)) ⟨ρ, entryHeap ρ.factory ρ.store, none⟩ ++ τ)
      c := by
  have h₀ := assumes_steps (Γ := Γ) (rest := []) (s := ⟨ρ, entryHeap ρ.factory ρ.store, none⟩)
    (cfg := (st.toFr Γ).cfg Γ) (t := st.body.cfg.entry) (tr := .jump st.body.cfg.entry) rfl
    (entryChecks Γ (st.procOf Γ)) fun _ => entryChecks_assume
  rw [List.append_nil] at h₀
  refine .trans _ h₀ ?_
  exact .step _ [] _ τ _ (.base (StepCFGGeneric.goto_true (smallStep := cortexConfig)
    (EvalBranchCond := cortexGuard Γ) (EvalCommand := cortexCommand (EvalIRCmd Γ))
    (f := ρ.factory) (m := (ρ.store, entryHeap ρ.factory ρ.store))
    ((Core.coreEvaluator_WellFormedSemanticEvalVal ρ.factory).eval_tt ρ.store))) h

/-! ## Bridge to Imperative's CFG relation -/

/-- With no checks of a normal return, the commands the relation runs for a block of base
commands are its commands with their constraint checks. -/
private theorem blockCmds_liftBlock {Γ : UnorderedProgram} {fr : Fr} (hx : fr.exits = [])
    (b : BasicBlock Label (Cmd Core.Expression) Core.Expression) :
    fr.blockCmds Γ (liftBlock b) = (b.cmds.flatMap (checkedBaseCmd Γ fr.vars)).map .cmd := by
  simp only [Fr.blockCmds, liftBlock, hx, List.map_nil, List.flatMap_map, List.map_flatMap,
    checkedCmd]
  cases b.transfer <;> simp

/-- A base command's step whose writes are safe in the heap `h`: the step of `EvalCmdE`, where
every value the command binds differently is `Ref.null` or allocated in `h` (`SafeRef`), or is an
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
      (tr : TransferCmd Label Core.Expression) (ρ : Imperative.Env Core.Expression)
      (hcs : ∀ c ∈ cs, c.readsHeap = false) :
      BridgeRel Γ g fr h (.inBlock (fr.cfg Γ) t (cs.map .cmd) tr ⟨ρ, h, none⟩)
        (.inBlock (eraseCFG Γ g) t (cs.map (eraseCmd Γ)) (tr.mapGuard (eraseExpr Γ)) ρ)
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
        | nondetGoto lt lf md =>
          obtain ⟨hs⟩ := hs
          cases hs with
          | nondet_true => exact .step _ _ _ _ _ .nondet_true (ih hc (.atBlock lt _))
          | nondet_false => exact .step _ _ _ _ _ .nondet_false (ih hc (.atBlock lf _))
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
        | nondetGoto lt lf md =>
          cases hs with
          | @nondet_true _ _ _ _ _ f σ =>
            exact .step _ _ _ _ _ (.base (.nondet_true (f := f) (m := (σ, h))))
              (ih hc (.atBlock lt _))
          | @nondet_false _ _ _ _ _ f σ =>
            exact .step _ _ _ _ _ (.base (.nondet_false (f := f) (m := (σ, h))))
              (ih hc (.atBlock lf _))
        | finish md =>
          cases hs with
          | @finish _ _ _ f σ =>
            exact .step _ _ _ _ _ (StepCortex.base (.finish (f := f) (m := (σ, h))))
              (ih hc (.returned _))
    | returned => cases hs

/-- The bridge to Imperative's CFG relation: for an entry without postconditions whose frame's
body is a CFG `g` of base commands with no handlers, whose procedure has no parameters, and in
which no command reads the heap (`NoHeapChecks`: `g` initializes or havocs no variable of a class
or array type, so no constraint check reads `$heap`), a Cortex run from the entry to `done ρ'`
emitting `τ` is exactly a run of `StepCFGE` from the entry of the erased CFG to `.terminal ρ'`
emitting `τ` whose command steps are `SafeEvalCmdE` steps in the heap the run starts from: every
value a command writes is `Ref.null`, allocated there, or an object. Base commands leave the heap
unchanged, so that heap is the one of the whole run. -/
theorem cortex_traceStar_iff_cfg {prog : Program} {g : DetCFG Core.Expression (Cmd Core.Expression)}
    {st : Entry} {ρ ρ' : Imperative.Env Core.Expression} {τ : Trace Core.Expression}
    (hb : st.frame.body = ⟨liftCFG g, [], false, []⟩) (he : st.ensures = [])
    (hu : NoHeapChecks prog.ctx g)
    (hp : ∀ p, prog.ctx.findProcedure? st.frame.proc = some p → p.inputs = [] ∧ p.outputs = []) :
    (EventLang.cortex prog).traceStar ((EventLang.cortex prog).stmtCfg st ρ) τ (.done ρ') ↔
      StepCFGStarE Core.Expression (SafeEvalCmdE (entryHeap ρ.factory ρ.store))
        (.atBlock (eraseCFG prog.ctx g) g.entry ρ) τ (.terminal ρ') := by
  have hcfg : st.frame.body.cfg = liftCFG g := by rw [hb]
  have hentry : st.frame.body.cfg.entry = g.entry := by rw [hcfg]; rfl
  obtain ⟨hi, ho, hpb⟩ : (st.frame.procOf prog.ctx).inputs = [] ∧
      (st.frame.procOf prog.ctx).outputs = [] ∧
      (st.frame.procOf prog.ctx).body = some st.frame.body := by
    unfold Frame.procOf
    split
    next p hfp => exact ⟨(hp p hfp).1, (hp p hfp).2, rfl⟩
    next => exact ⟨rfl, rfl, rfl⟩
  have hc : entryChecks prog.ctx (st.frame.procOf prog.ctx) = [] := by simp [entryChecks, hi]
  have hv : (st.frame.toFr prog.ctx).vars =
      constrainedVars prog.ctx [] (some ⟨liftCFG g, [], false, []⟩) := by
    simp [Frame.toFr, procVars, hi, ho, hpb, hb]
  have hx : (st.frame.toFr prog.ctx).exits = [] := by simp [Frame.toFr, exitChecks, ho]
  have hens : ∀ σ₀ s, ensuresEvents prog.ctx st.ensures st.frame.inputs st.frame.outputs σ₀ s =
      [] := fun _ _ => by simp [ensuresEvents, postEvents, he]
  simp only [EventLang.cortex, EventLang.traceStar, StepProc.run_done_iff, hens,
    List.append_nil]
  constructor
  · rintro ⟨s, _, rfl, h, rfl⟩
    rcases cortex_entryCfg_split h with ⟨_, _, _, _, hc'⟩ | ⟨τ₂, rfl, h₂⟩
    · cases hc'
    rw [hc, stateCheckEvents, List.flatMap_nil, List.nil_append]
    rw [hentry] at h₂
    exact bridge_fwd (fr := st.frame.toFr _) hu hcfg hv hx h₂ rfl (.atBlock _ ρ)
  · intro h
    have hr := cortex_entryCfg_run (st := st.frame)
      (hentry ▸ bridge_bwd (fr := st.frame.toFr _) hu hcfg hv hx h rfl (.atBlock _ ρ))
    rw [hc, stateCheckEvents, List.flatMap_nil, List.nil_append] at hr
    exact ⟨_, _, rfl, hr, rfl⟩

/-- The direction of the bridge a verification argument uses: a Cortex run from the entry
of an entry without postconditions whose frame's body is a CFG `g` of base commands with no
handlers, whose procedure has no parameters, and in which no command reads the heap
(`NoHeapChecks`: no variable of a class or array type is initialized or havocked, so no
constraint check reads `$heap`), is a run of `StepCFGE` with `EvalCmdE` over the erased CFG with
the same trace. -/
theorem cortex_traceStar_cfg {prog : Program} {g : DetCFG Core.Expression (Cmd Core.Expression)}
    {st : Entry} {ρ ρ' : Imperative.Env Core.Expression} {τ : Trace Core.Expression}
    (hb : st.frame.body = ⟨liftCFG g, [], false, []⟩) (he : st.ensures = [])
    (hu : NoHeapChecks prog.ctx g)
    (hp : ∀ p, prog.ctx.findProcedure? st.frame.proc = some p → p.inputs = [] ∧ p.outputs = [])
    (h : (EventLang.cortex prog).traceStar ((EventLang.cortex prog).stmtCfg st ρ) τ
      (.done ρ')) :
    StepCFGStarE Core.Expression (EvalCmdE Core.Expression)
      (.atBlock (eraseCFG prog.ctx g) g.entry ρ) τ (.terminal ρ') :=
  ReflTransTrace.imp (fun _ _ _ => StepCFGE.imp fun _ _ _ _ _ h => h.1)
    ((cortex_traceStar_iff_cfg hb he hu hp).1 h)

end -- public section

end Cortex.Sem
