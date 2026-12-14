/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.InterpreterReplayWork
public import Strata.DL.Imperative.InterpreterObs
import all Strata.DL.Imperative.InterpreterReplayWork
import all Strata.DL.Imperative.InterpreterReplay
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCall
import all Strata.DL.Imperative.InterpreterCFG

/-! # Properties of `ReplayWM`

A metered run (`ReplayWM`) that does not run out of work is the `ReplayM` run of the same
program: `WorkBridge` relates the two runs, and holds of `Calls.runCallInterp`
(`workBridge_runCallInterp`).  A metered `genuine` verdict is then a `ReplayM` `genuine` verdict
with the same consumed oracle (`runReplayW_genuine`).

Key theorems: `workBridge_runCallInterp`, `runReplayW_genuine`, and the agreement of the counted
predicates with the uncounted ones (`Calls.assertFailureHaltW_agrees`,
`Calls.enforceInterruptW_agrees`, `Calls.PathFeasibleBW_agrees`,
`Calls.PathFeasibleBWIf_agrees`), the assumption at which the counted feasibility check fails
(`Calls.PathFeasibleBW_eq_failingAssumeW`, `Calls.PathFeasibleBWIfAt_agrees`), and the run of a
bind (`replayRunW_bind`).
Key definitions: `ReplayWCfg.HookAgrees`, `WorkBridge`. -/

namespace Imperative

public section

variable {P : PureExpr} [HasBool P] [DecidableEq P.Expr] [InterpLang P] [InterpLangCounted P]

/-- The counted stop hook of `c` decides as the stop hook of its replay configuration, wherever
    it stays within its budget. -/
@[expose] def ReplayWCfg.HookAgrees (c : ReplayWCfg P) : Prop :=
  ∀ ev w r w', c.hook ev w = some (r, w') → c.base.interruptOn ev = r

/-- The metered computation `xW` runs as the computation `xM`: under a configuration whose
    counted stop hook agrees with its stop hook (`ReplayWCfg.HookAgrees`), every run of `xW`
    from a replay state and a budget that does not end in `outOfWork` has the outcome and the
    final replay state of the run of `xM` from the same replay state. -/
@[expose] def WorkBridge {α : Type} (xW : ReplayWM P α) (xM : ReplayM P α) : Prop :=
  ∀ (c : ReplayWCfg P), c.HookAgrees → ∀ st w r st' w',
    replayRunW xW c st w = (r, st', w') → r ≠ .error .outOfWork →
      replayRun xM c.base st = (r, st')

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- A finished counted halt check over a list of events gives `List.any` of the halt predicate
    it counts. -/
theorem anyCounted_agrees {haltW : IEvent P → Nat → Option (Bool × Nat)}
    {haltOn : IEvent P → Bool} (hh : ∀ ev w b w', haltW ev w = some (b, w') → haltOn ev = b) :
    ∀ (evs : List (IEvent P)) (w : Nat) (b : Bool), anyCounted haltW evs w = some b →
      evs.any haltOn = b := by
  intro evs
  induction evs with
  | nil =>
    rintro _ _ ⟨⟩
    rfl
  | cons ev evs ih =>
    intro w b h
    simp only [anyCounted] at h
    split at h
    · cases h
    · cases h
      simp [hh _ _ _ _ ‹_›]
    · simp [hh _ _ _ _ ‹_›, ih _ _ h]

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- `anyCountedLeft` without the work left is `anyCounted`. -/
theorem anyCountedLeft_map (haltW : IEvent P → Nat → Option (Bool × Nat)) :
    ∀ (evs : List (IEvent P)) (w : Nat),
      (anyCountedLeft haltW evs w).map (·.1) = anyCounted haltW evs w
  | [], _ => rfl
  | ev :: evs, w => by
    simp only [anyCountedLeft, anyCounted]
    split <;> simp [anyCountedLeft_map haltW evs, *]

/-! ## Runs of `ReplayWM` -/

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- `replayRunW` of `x >>= g`: continue with `g` on success, stop with the error otherwise. -/
theorem replayRunW_bind {α β : Type} (x : ReplayWM P α) (g : α → ReplayWM P β)
    (c : ReplayWCfg P) (st : ReplayState P) (w : Nat) :
    replayRunW (x >>= g) c st w
      = (match replayRunW x c st w with
         | (.ok a, st', w') => replayRunW (g a) c st' w'
         | (.error e, st', w') => (.error e, st', w')) := by
  show StateT.run (ExceptT.run (ReaderT.run (x >>= g) c)) (st, w) = _
  simp only [ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind]
  split <;> rename_i hx
  all_goals
    rw [show (ReaderT.run x c).run.run (st, w) = _ from hx]
    rfl

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- `pure` with and without metering: a metered run that does not run out of work ends as the
    unmetered run does (`WorkBridge`). -/
private theorem workBridge_pure {α : Type} (a : α) :
    WorkBridge (pure a : ReplayWM P α) (pure a) := by
  intro c _ st w r st' w' h _
  cases h
  rfl

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- `throw` with and without metering: a metered run that does not run out of work ends as the
    unmetered run does (`WorkBridge`). -/
private theorem workBridge_throw {α : Type} (e : StopReason) :
    WorkBridge (throw e : ReplayWM P α) (throw e) := by
  intro c _ st w r st' w' h _
  cases h
  rfl

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- When the metered and unmetered forms of `x` and of every continuation agree (a metered run that
    does not run out of work ends as the unmetered run does, `WorkBridge`), so do their binds. -/
private theorem workBridge_bind {α β : Type} {x : ReplayWM P α} {xM : ReplayM P α}
    {g : α → ReplayWM P β} {gM : α → ReplayM P β} (hx : WorkBridge x xM)
    (hg : ∀ a, WorkBridge (g a) (gM a)) : WorkBridge (x >>= g) (xM >>= gM) := by
  intro c hc st w r st' w' h hne
  rw [replayRunW_bind] at h
  rw [replayRun_bind]
  rcases hx1 : replayRunW x c st w with ⟨_ | a, s1, w1⟩ <;> rw [hx1] at h
  · cases h
    rw [hx c hc _ _ _ _ _ hx1 fun he => hne (by cases he; rfl)]
  · rw [hx c hc _ _ _ _ _ hx1 nofun]
    exact hg a c hc _ _ _ _ _ h hne

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- A `throw` followed by any continuations, with and without metering: a metered run that does not
    run out of work ends as the unmetered run does (`WorkBridge`). -/
private theorem workBridge_throw_bind {α β : Type} (e : StopReason) (g : α → ReplayWM P β)
    (gM : α → ReplayM P β) : WorkBridge (throw e >>= g) (throw e >>= gM) := by
  intro c _ st w r st' w' h _
  cases h
  rfl

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- A `ReplayM` computation lifted to `ReplayWM` runs as itself. -/
private theorem workBridge_lift {α : Type} (x : ReplayM P α) :
    WorkBridge (ReplayWM.lift x) x := by
  intro c _ st w r st' w' h _
  simp only [replayRunW, ReplayWM.lift, ExceptT.run_mk, Prod.mk.injEq] at h
  rw [← h.1, ← h.2.1]
  rfl

omit [InterpLangCounted P] in
/-- `choose` with and without metering: a metered run that does not run out of work ends as the
    unmetered run does (`WorkBridge`). -/
private theorem workBridge_choose (factory : InterpLang.RFactory P) (store : RStore P)
    (ty : P.Ty) :
    WorkBridge (InterpEffects.choose (P := P) (m := ReplayWM P) factory store ty)
      (InterpEffects.choose (P := P) factory store ty) := workBridge_lift _

omit [InterpLangCounted P] in
/-- `branch` with and without metering, which throws in both: a metered run that does not run out of
    work ends as the unmetered run does (`WorkBridge`). -/
private theorem workBridge_branch (factory : InterpLang.RFactory P) (store : RStore P)
    (v : P.Expr) :
    WorkBridge (InterpEffects.branch (P := P) (m := ReplayWM P) factory store v)
      (InterpEffects.branch (P := P) (m := ReplayM P) factory store v) := workBridge_throw _

omit [InterpLangCounted P] in
/-- `emit` with and without metering: a metered run that does not run out of work ends as the
    unmetered run does (`WorkBridge`). -/
private theorem workBridge_emit (ev : IEvent P) :
    WorkBridge (InterpEffects.emit (P := P) (m := ReplayWM P) ev)
      (InterpEffects.emit (P := P) (m := ReplayM P) ev) := by
  intro c hc st w r st' w' h hne
  simp only [replayRunW, InterpEffects.emit, ExceptT.run_mk] at h
  split at h
  · cases h
    exact (hne rfl).elim
  · rename_i stop left hk
    simp only [InterpEffects.emit, replayRun_modify_bind, replayRun_read_bind, hc _ _ _ _ hk]
    split at h <;> cases h <;> rfl

omit [HasBool P] [DecidableEq P.Expr] in
/-- A step `tick x`: when a metered run that does not run out of work ends as the unmetered run does
    for `x` (`WorkBridge`), so does it for `tick x`. -/
private theorem workBridge_tick {α : Type} {x : ReplayWM P α} {xM : ReplayM P α}
    (hx : WorkBridge x xM) :
    WorkBridge (InterpMeter.tick (P := P) x)
      (InterpMeter.tick (P := P) (self := InterpMeter.unmetered) xM) := by
  intro c hc st w r st' w' h hne
  cases w with
  | zero =>
    cases h
    exact (hne rfl).elim
  | succ w => exact hx c hc _ _ _ _ _ h hne

omit [HasBool P] [DecidableEq P.Expr] in
/-- An evaluation `evalE … k`: when a metered run that does not run out of work ends as the
    unmetered run does for every continuation (`WorkBridge`), so does it for the evaluation. -/
private theorem workBridge_evalE {α : Type} (fuel : Nat) (factory : InterpLang.RFactory P)
    (store : RStore P) (e : P.Expr) {k : Option P.Expr → ReplayWM P α}
    {kM : Option P.Expr → ReplayM P α} (hk : ∀ r, WorkBridge (k r) (kM r)) :
    WorkBridge (InterpMeter.evalE (P := P) fuel factory store e k)
      (InterpMeter.evalE (P := P) fuel factory store e kM) := by
  intro c hc st w r st' w' h hne
  simp only [replayRunW, InterpMeter.evalE, ExceptT.run_mk] at h
  split at h
  · cases h
    exact (hne rfl).elim
  · rename_i r0 left he
    rw [InterpMeter.evalE_unmetered, InterpLangCounted.countedEval_agrees _ _ _ _ _ _ _ he]
    exact hk r0 c hc _ _ _ _ _ h hne

omit [HasBool P] [DecidableEq P.Expr] in
/-- An evaluation `evalListE … k`: when a metered run that does not run out of work ends as the
    unmetered run does for every continuation (`WorkBridge`), so does it for the evaluation. -/
private theorem workBridge_evalListE {α : Type} (fuel : Nat) (factory : InterpLang.RFactory P)
    (store : RStore P) (es : List P.Expr) {k : Option (List P.Expr) → ReplayWM P α}
    {kM : Option (List P.Expr) → ReplayM P α} (hk : ∀ r, WorkBridge (k r) (kM r)) :
    WorkBridge (Calls.evalListE fuel factory store es k)
      (Calls.evalListE fuel factory store es kM) := by
  induction es generalizing k kM with
  | nil => exact hk _
  | cons e es ih =>
    apply workBridge_evalE
    rintro (_ | v)
    · exact hk _
    · exact ih fun _ => hk _

omit [InterpLangCounted P] in
/-- A `forM` of `emit`s with and without metering: a metered run that does not run out of work ends
    as the unmetered run does (`WorkBridge`). -/
private theorem workBridge_forM_emit (evs : List (IEvent P)) :
    WorkBridge (evs.forM (InterpEffects.emit (P := P) (m := ReplayWM P)))
      (evs.forM (InterpEffects.emit (P := P) (m := ReplayM P))) := by
  induction evs with
  | nil => exact workBridge_pure _
  | cons ev evs ih => exact workBridge_bind (workBridge_emit ev) fun _ => ih

omit [InterpLangCounted P] in
/-- **A metered genuine verdict is a genuine verdict.** When `driverW` runs as `driverM`
    (`WorkBridge`), under a configuration whose counted stop hook agrees with its stop hook and a
    counted halt predicate that agrees with `haltOn`, a `genuine` verdict of the metered run from
    any budget is the `genuine` verdict of the `ReplayM` run, with the same consumed oracle. -/
theorem runReplayW_genuine {CmdT : Type} {driverW : ReplayWM P (IConfig P CmdT)}
    {driverM : ReplayM P (IConfig P CmdT)} (hb : WorkBridge driverW driverM)
    {c : ReplayWCfg P} (hc : c.HookAgrees) {haltW : IEvent P → Nat → Option (Bool × Nat)}
    {haltOn : IEvent P → Bool} (hh : ∀ ev w b w', haltW ev w = some (b, w') → haltOn ev = b)
    {work : Nat} {oracle used : List P.Expr}
    (h : runReplayW driverW c haltW work oracle = (.genuine, used)) :
    runReplay driverM c.base haltOn oracle = (.genuine, used) := by
  unfold runReplayW at h
  rcases hr : replayRunW driverW c { remaining := oracle } work with ⟨res, st, left⟩
  rw [hr] at h
  have hne : res ≠ .error .outOfWork := by
    rintro rfl
    cases h
  have hM : runReplayRun driverM c.base oracle = (res, st) := hb c hc _ _ _ _ _ hr hne
  unfold runReplay
  rw [hM]
  have hA := anyCounted_agrees hh st.traceRev left
  split at h <;> grind

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- `runReplayWLeft` without the work left is `runReplayW`. -/
private theorem runReplayWLeft_fst {CmdT : Type} (driver : ReplayWM P (IConfig P CmdT))
    (c : ReplayWCfg P) (haltW : IEvent P → Nat → Option (Bool × Nat)) (work : Nat)
    (oracle : List P.Expr) :
    (runReplayWLeft driver c haltW work oracle).1 = runReplayW driver c haltW work oracle := by
  unfold runReplayWLeft runReplayW
  rcases replayRunW driver c { remaining := oracle } work with ⟨res, st, left⟩
  simp only
  rw [← anyCountedLeft_map haltW st.traceRev left]
  rcases anyCountedLeft haltW st.traceRev left with _ | ⟨_ | _, _⟩ <;>
    rcases res with e | a <;> (try cases e) <;> rfl

omit [InterpLangCounted P] in
/-- `runReplayW_genuine` for `runReplayWLeft`: its `genuine` verdict, from any budget and with
    any work left, is the `genuine` verdict of the `ReplayM` run, with the same consumed
    oracle. -/
theorem runReplayWLeft_genuine {CmdT : Type} {driverW : ReplayWM P (IConfig P CmdT)}
    {driverM : ReplayM P (IConfig P CmdT)} (hb : WorkBridge driverW driverM)
    {c : ReplayWCfg P} (hc : c.HookAgrees) {haltW : IEvent P → Nat → Option (Bool × Nat)}
    {haltOn : IEvent P → Bool} (hh : ∀ ev w b w', haltW ev w = some (b, w') → haltOn ev = b)
    {work left : Nat} {oracle used : List P.Expr}
    (h : runReplayWLeft driverW c haltW work oracle = ((.genuine, used), left)) :
    runReplay driverM c.base haltOn oracle = (.genuine, used) :=
  runReplayW_genuine hb hc hh (by rw [← runReplayWLeft_fst, h])

omit [HasBool P] [DecidableEq P.Expr] [InterpLangCounted P] in
/-- The verdict, oracle and work left of `runReplayWLeftStop` are those of `runReplayWLeft`. -/
theorem runReplayWLeftStop_fst {CmdT α : Type} (driver : ReplayWM P (IConfig P CmdT))
    (c : ReplayWCfg P) (haltW : IEvent P → Nat → Option (Bool × Nat)) (work : Nat)
    (oracle : List P.Expr) (stopOf : StopReason → List (IEvent P) → Option α) :
    (runReplayWLeftStop driver c haltW work oracle stopOf).1 =
      runReplayWLeft driver c haltW work oracle := rfl

namespace Calls

variable [DecidableEq P.Ident]

/-- A finished counted `assertFailureHaltW` gives `assertFailureHalt`'s decision. -/
theorem assertFailureHaltW_agrees {target : AssertId P} {fuel : Nat} {ev : IEvent P} {w : Nat}
    {b : Bool} {w' : Nat} (h : assertFailureHaltW target fuel ev w = some (b, w')) :
    assertFailureHalt target fuel ev = b := by
  cases ev <;> simp only [assertFailureHaltW] at h <;> simp only [assertFailureHalt]
  all_goals grind [InterpLangCounted.countedEval_agrees, Option.map_eq_some_iff]

/-- A finished counted `enforceInterruptW` gives `enforceInterrupt`'s decision. -/
theorem enforceInterruptW_agrees {target : AssertId P} {fuel : Nat} {ev : IEvent P} {w : Nat}
    {r : Option StopReason} {w' : Nat} (h : enforceInterruptW target fuel ev w = some (r, w')) :
    enforceInterrupt target fuel ev = r := by
  cases ev <;> simp only [enforceInterruptW] at h <;> simp only [enforceInterrupt]
  all_goals
    grind [InterpLangCounted.countedEval_agrees, assertFailureHaltW_agrees, Option.map_eq_some_iff]

/-- A finished counted `targetInterruptW` gives `targetInterrupt`'s decision. -/
theorem targetInterruptW_agrees {target : AssertId P} {fuel : Nat} {ev : IEvent P} {w : Nat}
    {r : Option StopReason} {w' : Nat} (h : targetInterruptW target fuel ev w = some (r, w')) :
    targetInterrupt target fuel ev = r := by
  obtain ⟨⟨b, _⟩, hb, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  simp only [targetInterrupt, assertFailureHaltW_agrees hb]

omit [DecidableEq P.Expr] [DecidableEq P.Ident] in
/-- A finished counted `PathFeasibleBW` gives `PathFeasibleB`'s decision. -/
theorem PathFeasibleBW_agrees {fuel : Nat} :
    ∀ (evs : List (IEvent P)) (w : Nat) (b : Bool) (w' : Nat),
      PathFeasibleBW fuel evs w = some (b, w') → PathFeasibleB fuel evs = b := by
  intro evs
  induction evs with
  | nil =>
    rintro _ _ _ ⟨⟩
    rfl
  | cons ev evs ih =>
    intro w b w' h
    cases ev <;> simp only [PathFeasibleBW] at h <;>
      simp only [PathFeasibleB, List.all_cons] at ih ⊢
    all_goals grind [InterpLangCounted.countedEval_agrees]

omit [DecidableEq P.Expr] [DecidableEq P.Ident] in
/-- A finished counted `PathFeasibleBWIf` gives the decision `cond && PathFeasibleB`. -/
theorem PathFeasibleBWIf_agrees {cond : Bool} {fuel : Nat} {evs : List (IEvent P)} {w : Nat}
    {b : Bool} {w' : Nat} (h : PathFeasibleBWIf cond fuel evs w = some (b, w')) :
    (cond && PathFeasibleB fuel evs) = b := by
  cases cond <;> simp only [PathFeasibleBWIf, Bool.false_and, Bool.true_and] at h ⊢
  · grind
  · exact PathFeasibleBW_agrees _ _ _ _ h

omit [DecidableEq P.Expr] [DecidableEq P.Ident] in
/-- `PathFeasibleBW` accepts exactly when `failingAssumeW` finds no failing assumption, from the
    same steps and leaving the same steps: the assumption `failingAssumeW` names is the one at
    which the counted feasibility check fails. -/
theorem PathFeasibleBW_eq_failingAssumeW {fuel : Nat} :
    ∀ (evs : List (IEvent P)) (w : Nat),
      PathFeasibleBW fuel evs w = (failingAssumeW fuel evs w).map fun p => (p.1.isNone, p.2)
  | [], _ => rfl
  | .assume arg :: evs, w => by
    simp only [PathFeasibleBW, failingAssumeW]
    split
    · rfl
    · split
      · exact PathFeasibleBW_eq_failingAssumeW evs _
      · rfl
  | .assert _ :: evs, w => PathFeasibleBW_eq_failingAssumeW evs w
  | .check _ :: evs, w => PathFeasibleBW_eq_failingAssumeW evs w
  | .cover _ :: evs, w => PathFeasibleBW_eq_failingAssumeW evs w

omit [DecidableEq P.Expr] [DecidableEq P.Ident] in
/-- `PathFeasibleBWIfAt` decides as `PathFeasibleBWIf` from the same steps and leaves the same
    steps: naming the failing assumption costs the check nothing. -/
theorem PathFeasibleBWIfAt_agrees {cond : Bool} {fuel : Nat} {evs : List (IEvent P)}
    {w : Nat} {b : Bool} {w' : Nat} {s : Option (String × Option Bool)}
    (h : PathFeasibleBWIfAt cond fuel evs w = some (b, w', s)) :
    PathFeasibleBWIf cond fuel evs w = some (b, w') := by
  cases cond <;> simp only [PathFeasibleBWIfAt, PathFeasibleBWIf, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
  · exact ⟨h.1, h.2.1⟩
  · rw [PathFeasibleBW_eq_failingAssumeW]
    obtain ⟨p, hp, hq⟩ := Option.map_eq_some_iff.1 h
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩

set_option hygiene false in
/-- `wb_step`: one step towards a `WorkBridge` goal between the `ReplayWM` and the `ReplayM`
    instances of one engine term: a `workBridge_…` lemma, a local hypothesis, a split of a match
    the two sides share, or an unfolding. -/
local macro "wb_step" : tactic => `(tactic| with_reducible first
  | apply workBridge_pure
  | apply workBridge_throw
  | apply workBridge_choose
  | apply workBridge_branch
  | apply workBridge_emit
  | apply workBridge_forM_emit
  | apply workBridge_throw_bind
  | apply workBridge_bind (hg := fun _ => ?_)
  | apply workBridge_tick
  | apply workBridge_evalE (hk := fun _ => ?_)
  | apply workBridge_evalListE (hk := fun _ => ?_)
  | split
  | dsimp only
  | unfold resolveGuard
  | unfold Calls.runAbstractCallee
  | assumption
  | exact hstep _ _ _
  | exact hstep _ _ _ _
  | exact ih _ _
  | apply workBridge_stepBaseCmdStore
  | (apply workBridge_stepInterp
     assumption)
  | (apply workBridge_stepInterpCFG
     assumption)
  | (apply workBridge_runInterp
     assumption)
  | (apply workBridge_runInterpCFG
     intro _ _ _ _
     apply workBridge_bind (hg := fun _ => ?_))
  | apply workBridge_havocVarList
  | (apply workBridge_runCallee
     intro _ _ _)
  | (apply workBridge_callBody
     intro _ _ _))

/-- `wb_close`: `wb_step` on every goal until none applies. -/
local macro "wb_close" : tactic => `(tactic| repeat' wb_step)

/-- `stepBaseCmdStore` with and without metering: a metered run that does not run out of work ends
    as the unmetered run does (`WorkBridge`). -/
private theorem workBridge_stepBaseCmdStore (fuel : Nat) (factory : InterpLang.RFactory P)
    (store : IStore P) (cmd : Cmd P) :
    WorkBridge (stepBaseCmdStore (m := ReplayWM P) fuel factory store cmd)
      (stepBaseCmdStore (m := ReplayM P) fuel factory store cmd) := by
  unfold stepBaseCmdStore
  wb_close

/-- `stepInterp` over a metered and an unmetered command stepper of which a metered run that does
    not run out of work ends as the unmetered run does (`WorkBridge`): its metered run, too, ends as
    the unmetered one does. -/
private theorem workBridge_stepInterp {CmdT : Type} [CmdDefs P CmdT]
    {stepW : StepCmdM P CmdT (ReplayWM P)} {stepM : StepCmdM P CmdT (ReplayM P)}
    (hstep : ∀ f e cmd, WorkBridge (stepW f e cmd) (stepM f e cmd)) (n : Nat) :
    ∀ c, WorkBridge (stepInterp stepW n c) (stepInterp stepM n c) := by
  intro c
  induction c <;> unfold stepInterp <;> wb_close

/-- `runInterp` over a metered and an unmetered command stepper of which a metered run that does not
    run out of work ends as the unmetered run does (`WorkBridge`): its metered run, too, ends as the
    unmetered one does. -/
private theorem workBridge_runInterp {CmdT : Type} [CmdDefs P CmdT]
    {stepW : StepCmdM P CmdT (ReplayWM P)} {stepM : StepCmdM P CmdT (ReplayM P)}
    (hstep : ∀ f e cmd, WorkBridge (stepW f e cmd) (stepM f e cmd)) (fuel : Nat) :
    ∀ c, WorkBridge (runInterp stepW fuel c) (runInterp stepM fuel c) := by
  suffices hgo : ∀ n c, WorkBridge (runInterp.go stepW fuel n c) (runInterp.go stepM fuel n c)
    from hgo fuel
  intro n
  induction n with
  | zero =>
    intro c
    unfold runInterp.go
    wb_close
  | succ n ih =>
    intro c
    unfold runInterp.go
    split
    · exact workBridge_pure _
    · exact workBridge_pure _
    · exact workBridge_bind (workBridge_tick (workBridge_stepInterp hstep fuel _)) (ih ·)

/-- `stepInterpCFG` over a metered and an unmetered store stepper of which a metered run that does
    not run out of work ends as the unmetered run does (`WorkBridge`): its metered run, too, ends as
    the unmetered one does. -/
private theorem workBridge_stepInterpCFG {l CmdT : Type} [BEq l]
    {stepW : StepCmdStoreM P CmdT (ReplayWM P)} {stepM : StepCmdStoreM P CmdT (ReplayM P)}
    (hstep : ∀ f fac σ cmd, WorkBridge (stepW f fac σ cmd) (stepM f fac σ cmd)) (n : Nat) :
    ∀ c : ICFGConfig l CmdT P,
      WorkBridge (stepInterpCFG stepW n c) (stepInterpCFG stepM n c) := by
  intro c
  cases c <;> unfold stepInterpCFG <;> wb_close

/-- `runInterpCFG` over a metered and an unmetered store stepper of which a metered run that does
    not run out of work ends as the unmetered run does (`WorkBridge`): its metered run, too, ends as
    the unmetered one does. -/
private theorem workBridge_runInterpCFG {l CmdT : Type} [BEq l]
    {stepW : StepCmdStoreM P CmdT (ReplayWM P)} {stepM : StepCmdStoreM P CmdT (ReplayM P)}
    (hstep : ∀ f fac σ cmd, WorkBridge (stepW f fac σ cmd) (stepM f fac σ cmd)) (fuel : Nat) :
    ∀ c : ICFGConfig l CmdT P,
      WorkBridge (runInterpCFG stepW fuel c) (runInterpCFG stepM fuel c) := by
  suffices hgo : ∀ n (c : ICFGConfig l CmdT P),
      WorkBridge (runInterpCFG.go stepW fuel n c) (runInterpCFG.go stepM fuel n c) from hgo fuel
  intro n
  induction n with
  | zero =>
    intro c
    unfold runInterpCFG.go
    wb_close
  | succ n ih =>
    intro c
    unfold runInterpCFG.go
    split
    · exact workBridge_pure _
    · exact workBridge_bind (workBridge_tick (workBridge_stepInterpCFG hstep fuel _)) (ih ·)

variable [HasOldIdent P] [HasFvar P]
  {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

omit [HasOldIdent P] [HasFvar P] in
/-- `havocVarList` with and without metering: a metered run that does not run out of work ends as
    the unmetered run does (`WorkBridge`). -/
private theorem workBridge_havocVarList (f : Nat) (fac : InterpLang.RFactory P) :
    ∀ (names : List P.Ident) (store : IStore P),
      WorkBridge (havocVarList (m := ReplayWM P) f fac names store)
        (havocVarList (m := ReplayM P) f fac names store) := by
  intro names
  induction names with
  | nil => exact fun _ => workBridge_pure _
  | cons _ _ ih => exact fun _ => workBridge_bind (workBridge_stepBaseCmdStore _ _ _ _) ih

omit [HasOldIdent P] [HasFvar P] in
/-- The callee body run `runCallee` over a metered and an unmetered command stepper of which a
    metered run that does not run out of work ends as the unmetered run does (`WorkBridge`): its
    metered run, too, ends as the unmetered one does. -/
private theorem workBridge_runCallee {CmdT : Type} [CmdDefs P CmdT]
    {stepW : StepCmdM P CmdT (ReplayWM P)} {stepM : StepCmdM P CmdT (ReplayM P)}
    (hstep : ∀ f e cmd, WorkBridge (stepW f e cmd) (stepM f e cmd))
    (procName : String) (body : Body P CmdT) (fac : InterpLang.RFactory P) (n : Nat)
    (σ : RStore P) :
    WorkBridge (runCallee stepW procName body fac n σ)
      (runCallee stepM procName body fac n σ) := by
  cases body <;> unfold runCallee <;> wb_close

omit [ProcedureTypeInstantiation P Hdr] in
/-- The call protocol `callBody` over a metered and an unmetered command stepper of which a metered
    run that does not run out of work ends as the unmetered run does (`WorkBridge`): its metered
    run, too, ends as the unmetered one does. -/
private theorem workBridge_callBody {CmdT : Type} [CmdDefs P CmdT] (mode : CallMode)
    {stepW : StepCmdM P CmdT (ReplayWM P)} {stepM : StepCmdM P CmdT (ReplayM P)}
    (hstep : ∀ f e cmd, WorkBridge (stepW f e cmd) (stepM f e cmd)) (fuel fuel' : Nat)
    (p : Procedure P CmdT Hdr) (env : IEnv P) (procName : String) (args : List (CallArg P))
    (md : MetaData P) :
    WorkBridge (callBody mode stepW fuel fuel' p env procName args md)
      (callBody mode stepM fuel fuel' p env procName args md) := by
  unfold callBody
  simp only [core_protocol]
  wb_close

/-- `stepCmd π mode` with and without metering, at every fuel and call-depth budget: a metered run
    that does not run out of work ends as the unmetered run does (`WorkBridge`). -/
private theorem workBridge_stepCmd (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) :
    ∀ (k d : Nat) (env : IEnv P) (cmd : CmdExt P),
      WorkBridge (stepCmd (m := ReplayWM P) π mode d k env cmd)
        (stepCmd (m := ReplayM P) π mode d k env cmd) := by
  intro k
  induction k with
  | zero =>
    intro d env c
    cases c <;> rw [stepCmd, stepCmdWith, stepCmd, stepCmdWith] <;>
      simp only [CmdExt.view, dispatchCall] <;> wb_close
  | succ k ih =>
    intro d env c
    cases c
    · rw [stepCmd, stepCmdWith, stepCmd, stepCmdWith]
      simp only [CmdExt.view]
      wb_close
    · cases d
      · rw [stepCmd, stepCmdWith, stepCmd, stepCmdWith]
        simp only [CmdExt.view, dispatchCall]
        wb_close
      · rename_i d
        rw [stepCmd, stepCmdWith, stepCmd, stepCmdWith]
        simp only [CmdExt.view, dispatchCall]
        have ih := ih d
        wb_close

/-- **The metered call-aware run is the replay run.** `runCallInterp π mode` in `ReplayWM` runs as
    `runCallInterp π mode` in `ReplayM` (`WorkBridge`): a metered run that does not run out of work
    has the outcome and the final replay state of the replay run. -/
theorem workBridge_runCallInterp (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (fuel : Nat) (start : IConfig P (CmdExt P)) (d : Nat) :
    WorkBridge (runCallInterp (m := ReplayWM P) π mode fuel start d)
      (runCallInterp (m := ReplayM P) π mode fuel start d) :=
  workBridge_runInterp (fun f => workBridge_stepCmd π mode f d) fuel start

/-- **A metered step of the call-aware stepper is the replay step.** One `stepInterp` step with the
    stepper `stepCmd π mode d` in `ReplayWM` runs as the same step in `ReplayM` (`WorkBridge`). -/
theorem workBridge_stepInterpCall (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (d fuel : Nat) (c : IConfig P (CmdExt P)) :
    WorkBridge (stepInterp (stepCmd (m := ReplayWM P) π mode d) fuel c)
      (stepInterp (stepCmd (m := ReplayM P) π mode d) fuel c) :=
  workBridge_stepInterp (fun f => workBridge_stepCmd π mode f d) fuel c

/-- **A metered step of the call-aware CFG stepper is the replay step.** One `stepInterpCFG` step
    with the store stepper `StepCmdM.toStore (stepCmd π .contract d)` in `ReplayWM` runs as the
    same step in `ReplayM` (`WorkBridge`). -/
theorem workBridge_stepInterpCFGCall {l : Type} [BEq l]
    (π : String → Option (Procedure P (CmdExt P) Hdr)) (d fuel : Nat)
    (c : ICFGConfig l (CmdExt P) P) :
    WorkBridge (stepInterpCFG (StepCmdM.toStore (stepCmd (m := ReplayWM P) π .contract d)) fuel c)
      (stepInterpCFG (StepCmdM.toStore (stepCmd (m := ReplayM P) π .contract d)) fuel c) :=
  workBridge_stepInterpCFG (fun f _ _ _ =>
    workBridge_bind (workBridge_stepCmd π .contract f d _ _) fun _ => workBridge_pure _) fuel c

/-- **The metered call-aware CFG run is the replay run.** `runInterpCFG` with the store stepper
    `StepCmdM.toStore (stepCmd π .contract d)` in `ReplayWM` runs as the same run in `ReplayM`
    (`WorkBridge`). -/
theorem workBridge_runInterpCFGCall {l : Type} [BEq l]
    (π : String → Option (Procedure P (CmdExt P) Hdr)) (d fuel : Nat)
    (c : ICFGConfig l (CmdExt P) P) :
    WorkBridge (runInterpCFG (StepCmdM.toStore (stepCmd (m := ReplayWM P) π .contract d)) fuel c)
      (runInterpCFG (StepCmdM.toStore (stepCmd (m := ReplayM P) π .contract d)) fuel c) :=
  workBridge_runInterpCFG (fun f _ _ _ =>
    workBridge_bind (workBridge_stepCmd π .contract f d _ _) fun _ => workBridge_pure _) fuel c

end Calls

end -- public section

end Imperative
