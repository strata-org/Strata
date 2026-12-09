/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.CFGSourceReplay
public import Strata.Languages.Core.InterpreterEvalSound
public import Strata.DL.Imperative.InterpreterCallSound
public import Strata.DL.Imperative.InterpreterCFGCallSound
import Strata.Languages.Core.Counterexample.RunProps
import all Strata.Languages.Core.CFGSourceReplay
import all Strata.Languages.Core.InterpreterCFG
import all Strata.DL.Imperative.InterpreterCFGCallSound
import Strata.DL.Imperative.InterpreterCFGProps
import Strata.DL.Imperative.InterpreterConfigProps

/-! # What a decided CFG counterexample means

A claim `CFGSourceReplay.decideAt` returns is valid for its target and starts at the top of the
CFG it was decided at (`decideAt_valid`). For an assertion target, valid means that the
counterexample's strict replay fails the target on a path whose assumptions all hold
(`genuineFeasibleCFG`). A target fails as `failureOfKind` says: an assertion target by an
assertion that evaluates to false, a cover target by a cover that evaluates to true. This
module relates that replay to the reference semantics: its events are those of a run of the
call-aware CFG reference semantics from the counterexample's start, possibly stopped inside a
command (`Calls.CFGInterrupted`), and one of them fails the target.

Key theorems:
* `CFGTarget.validB_iff`: `validB` decides `Valid`;
* `decideAt_valid`: a claim `decideAt` returns is valid and starts at the top of its CFG;
* `assertFailureHalt_of_failureOfKind`: a failure of a check of its kind is a failure of the
  target;
* `core_cfgReplaySound`: a genuine, path-feasible CFG counterexample is a reference run that
  fails its target; `decideAt_sound` is its instance for the claims `decideAt` returns, and
  `decideAt_sound_flat` the same as a flat reference run;
* `cfgWalk_sound`: a successful walk is a reference run reaching where its watch fires;
* `CFGTarget.reached_of_valid`: for a check decided by a walk, a valid claim is a reference run
  reaching the check with its expression or invariant false (`CFGTarget.Reached`);
  `decideAt_sound_walk` is its instance for the claims `decideAt` returns;
* `decideAt_start`: a claim `decideAt` returns starts at the entry block of its CFG with an
  empty store and the factory it was decided with;
* `cfgCfgInv_start`: at a CFG without calls (`DetCFG.callFree`), that start satisfies the CFG
  invariant `CFGCfgInv`, and `start_callFree` gives both premises on a claim's start there;
  `decideAt_sound_callFree` is `decideAt_sound` without them. -/

namespace Core.CFGSourceReplay

open Imperative
open Imperative.StmtLift hiding CexValidity
open Core.CFGLift (CFGCex)

public section

/-- `validB` decides `Valid`. -/
theorem CFGTarget.validB_iff {π : String → Option Procedure} {f : Nat} {c : CFGCex}
    {t : CFGTarget} : t.validB π f c = true ↔ t.Valid π f c := by
  cases t with
  | assert a k =>
    simp only [validB, Valid, genuineFeasibleCFGB, genuineFeasibleCFG, genuineCFG,
      Bool.and_eq_true, Calls.pathFeasibleB_iff]
  | _ => exact Iff.rfl

/-- **Every claim `decideAt` returns is valid** for its target through `π`, and it starts at
    the top of the CFG `g` (`isTopLevelAt`: about to fetch `g`'s entry block). -/
theorem decideAt_valid {π : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {g : DetCFG} {target : CFGTarget} {oracle : List Expression.Expr}
    {fuel f : Nat} {c : CFGCex}
    (h : (decideAt π F g target oracle fuel).1 = some (c, f)) :
    target.Valid π f c ∧ Imperative.CFGLift.isTopLevelAt g c := by
  have key : ∀ (ok : Bool) (x y : CFGCex × Nat),
      (if ok then some x else none) = some y → ok = true ∧ x = y := by
    intro ok x y h
    cases ok <;> simp_all
  unfold decideAt at h
  obtain ⟨hok, hxy⟩ := key _ _ _ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  simp only [Bool.and_eq_true] at hok
  refine ⟨CFGTarget.validB_iff.1 hok.2, ?_⟩
  unfold Imperative.CFGLift.isTopLevelAt
  exact ⟨_, rfl⟩

/-- **Soundness of a genuine CFG counterexample.**  If every procedure of `π` passes Core's call
    checks (`ProcsOk`), the counterexample's start configuration denotes at a well-formed factory
    `F` (`FactoryWF`) whose functions meet the conditions under which the bounded evaluator is
    sound (`EvalFactoryWF`), and its image satisfies the CFG invariant (`CFGCfgInv`), then a
    `genuineFeasibleCFG` counterexample's events are those of a CFG reference run from its
    start, possibly stopped inside a command (`CFGInterrupted`); one of them fails the target,
    and every assumption among them holds. -/
theorem core_cfgReplaySound (π : String → Option Procedure) (target : AssertId Expression)
    (isCover : Bool) (fuel : Nat) (c : CFGCex) (hprocs : Calls.ProcsOk π)
    (F : Expression.Factory) (hEvalF : EvalFactoryWF F.factory)
    (hfac : FactoryWF (P := Expression) F) (hd : c.cfg.Denoting F)
    (hinv : Calls.CFGCfgInv π F (c.cfg.abs F))
    (hg : genuineFeasibleCFG π target isCover fuel c) :
    ∃ revs : List (IEvent Expression),
      Calls.CFGInterrupted π (c.cfg.abs F) (revs.map (REvent.abs F)) ∧
      (∃ ev ∈ revs, failureOfKind isCover target fuel ev = true) ∧
      Calls.PathFeasible fuel revs := by
  obtain ⟨revs, hc, htr⟩ := Calls.cfg_replayRun_interruptedSound π hprocs fuel F
    (boundedEvalSoundAt_of_evalFactoryWF F hEvalF) hfac c.cfg hd hinv _ _ defaultMaxCallDepth
    (cfgReplayRun π target isCover fuel c).1 (cfgReplayRun π target isCover fuel c).2 rfl
  have hmem : ∀ ev, ev ∈ (cfgReplayRun π target isCover fuel c).2.traceRev ↔ ev ∈ revs := by
    intro ev
    rw [htr]
    simp
  obtain ⟨hgen, hfeas⟩ := hg
  obtain ⟨ev, hev, hh⟩ := List.any_eq_true.1 hgen
  exact ⟨revs, hc, ⟨ev, (hmem ev).1 hev, hh⟩, fun arg harg => hfeas arg ((hmem _).2 harg)⟩

/-- A failure of a check of either kind (`failureOfKind`) is a failure of the target
    (`Calls.assertFailureHalt`). -/
theorem assertFailureHalt_of_failureOfKind {isCover : Bool} {target : AssertId Expression}
    {fuel : Nat} {ev : IEvent Expression} (h : failureOfKind isCover target fuel ev = true) :
    Calls.assertFailureHalt target fuel ev = true := by
  cases ev <;> simp_all [failureOfKind]

/-- **A claim `decideAt` returns for an assertion is a reference run that fails it**, under
    the premises of `core_cfgReplaySound` for `π` and the claim's start. -/
theorem decideAt_sound {π : String → Option Procedure} {Fr : Lambda.Factory CoreLParams}
    {g : DetCFG} {a : AssertId Expression} {k : Bool} {oracle : List Expression.Expr}
    {fuel f : Nat} {c : CFGCex}
    (h : (decideAt π Fr g (.assert a k) oracle fuel).1 = some (c, f))
    (hprocs : Calls.ProcsOk π)
    (F : Expression.Factory) (hEvalF : EvalFactoryWF F.factory)
    (hfac : FactoryWF (P := Expression) F) (hd : c.cfg.Denoting F)
    (hinv : Calls.CFGCfgInv π F (c.cfg.abs F)) :
    ∃ revs : List (IEvent Expression),
      Calls.CFGInterrupted π (c.cfg.abs F) (revs.map (REvent.abs F)) ∧
      (∃ ev ∈ revs, failureOfKind k a f ev = true) ∧
      Calls.PathFeasible f revs :=
  core_cfgReplaySound π a k f c hprocs F hEvalF hfac hd hinv (decideAt_valid h).1

/-- **A claim `decideAt` returns for an assertion is a flat reference run** when the target
    occurs in no procedure of `π` (`TargetNotInProcs`; for an assertion of a procedure that
    cannot call itself, the target is only in its replayed CFG): a CFG reference run from the
    counterexample's start records an event that reaches the target. The CFG counterpart of
    `core_replaySound`'s flat run. -/
theorem decideAt_sound_flat {π : String → Option Procedure} {Fr : Lambda.Factory CoreLParams}
    {g : DetCFG} {a : AssertId Expression} {k : Bool} {oracle : List Expression.Expr}
    {fuel f : Nat} {c : CFGCex}
    (h : (decideAt π Fr g (.assert a k) oracle fuel).1 = some (c, f))
    (hprocs : Calls.ProcsOk π) (htgt : Calls.TargetNotInProcs π a)
    (F : Expression.Factory) (hEvalF : EvalFactoryWF F.factory)
    (hfac : FactoryWF (P := Expression) F) (hd : c.cfg.Denoting F)
    (hinv : Calls.CFGCfgInv π F (c.cfg.abs F)) :
    ∃ evs final, StepCFGStarE Expression (EvalCmdExtE π) (c.cfg.abs F) evs final ∧
      ∃ ev ∈ evs, Calls.targetReachedE a ev = true := by
  obtain ⟨revs, hc, ⟨ev, hev, hh⟩, -⟩ :=
    decideAt_sound h hprocs F hEvalF hfac hd hinv
  have hreach : Calls.targetReachedE a (REvent.abs F ev) = true :=
    Calls.targetReachedE_abs_of_assertFailureHalt (assertFailureHalt_of_failureOfKind hh)
  obtain ⟨evs, final, R, hm⟩ := Calls.cfgInterrupted_flat_of_targetReached π a htgt hc
    (List.mem_map_of_mem hev) hreach
  exact ⟨evs, final, R, _, hm, hreach⟩

/-! ## Soundness of the CFG target walk -/

/-- **What a successful CFG walk certifies**: a CFG reference run from the semantic image of
    `start` reaches, on a feasible path, the image of a configuration that denotes at `F` where
    the watch `W` fires before a step (`pre`), or one from which a reference step reaches the
    image of a configuration that denotes at `F`, on a feasible path, with `W` firing on that
    step (`post`). -/
def CFGWalkReached (π : String → Option Procedure) (F : Expression.Factory) (W : CFGFire)
    (f : Nat) (start : ICFGConfig String Command Expression) : Prop :=
  ∃ (revs : List (IEvent Expression)) (c : ICFGConfig String Command Expression),
    StepCFGStarE Expression (EvalCmdExtE π) (start.abs F) (revs.map (REvent.abs F)) (c.abs F) ∧
    c.Denoting F ∧
    ((Calls.PathFeasible f revs ∧ W.pre c = true) ∨
     ∃ (revs' : List (IEvent Expression)) (c' : ICFGConfig String Command Expression),
       StepCFGE Expression (EvalCmdExtE π) (c.abs F) (revs'.map (REvent.abs F)) (c'.abs F) ∧
       c'.Denoting F ∧ Calls.PathFeasible f (revs ++ revs') ∧ W.post c c' = true)

/-- The walk from a configuration reached by a reference run certifies what it accepts. -/
private theorem cfgWalk_go_sound (π : String → Option Procedure) (hprocs : Calls.ProcsOk π)
    (W : CFGFire) (f : Nat) (start : ICFGConfig String Command Expression)
    (F : Expression.Factory) (hEval : BoundedEvalSoundAt Expression F)
    (hfac : FactoryWF (P := Expression) F) :
    ∀ (budget : Nat) (c : ICFGConfig String Command Expression) (st : ReplayState Expression)
      (revs : List (IEvent Expression)),
      StepCFGStarE Expression (EvalCmdExtE π) (start.abs F) (revs.map (REvent.abs F)) (c.abs F) →
      c.Denoting F → st.traceRev = revs.reverse → Calls.CFGCfgInv π F (c.abs F) →
      cfgWalk.go π W f budget c st = true → CFGWalkReached π F W f start := by
  intro budget
  induction budget with
  | zero =>
    intro c st revs hrun hd htr hinv h
    unfold cfgWalk.go at h
    split at h
    · rename_i hpre
      simp only [Bool.and_eq_true] at hpre
      exact ⟨revs, c, hrun, hd, .inl ⟨Calls.pathFeasibleB_reverse (htr ▸ hpre.2), hpre.1⟩⟩
    · split at h <;> simp at h
  | succ budget ih =>
    intro c st revs hrun hd htr hinv h
    unfold cfgWalk.go at h
    split at h
    · rename_i hpre
      simp only [Bool.and_eq_true] at hpre
      exact ⟨revs, c, hrun, hd, .inl ⟨Calls.pathFeasibleB_reverse (htr ▸ hpre.2), hpre.1⟩⟩
    · split at h
      · simp at h
      · rename_i hnt
        simp only at h
        split at h
        · simp at h
        · rename_i c' st' hc'
          obtain ⟨⟨revs', htr', hstep⟩, hd', hinv'⟩ := Calls.stepInterpCFG_callSoundE
            (obsReplay (P := Expression)) π F hprocs hfac hEval f defaultMaxCallDepth
            (fun ρ he => hnt ρ he) hd hinv hc'
          have htr'' : st'.traceRev = (revs ++ revs').reverse := by
            simp only [obsReplay] at htr'
            rw [htr', htr, List.reverse_append]
          split at h
          · rename_i hpost
            simp only [Bool.and_eq_true] at hpost
            exact ⟨revs, c, hrun, hd, .inr ⟨revs', c', hstep, hd',
              Calls.pathFeasibleB_reverse (htr'' ▸ hpost.2), hpost.1⟩⟩
          · exact ih c' st' (revs ++ revs')
              (by simpa [StepCFGStarE] using
                ReflTransTrace.trans _ hrun (.step _ _ _ _ _ hstep (.refl _)))
              hd' htr'' hinv' h

/-- **Soundness of the CFG target walk against the reference semantics.** For a procedure
    table whose procedures pass Core's call checks (`ProcsOk`), if `cfgWalk` with the watch `W`
    accepts at fuel `f` a counterexample whose start denotes at a well-formed factory `F`
    (`FactoryWF`), whose functions meet the conditions under which the bounded evaluator is sound
    (`EvalFactoryWF`), and whose image satisfies the CFG invariant (`CFGCfgInv`), a CFG reference
    run from that image reaches, on a feasible path, a configuration or step where `W` fires
    (`CFGWalkReached`). The CFG counterpart of `targetWalk_sound`. -/
theorem cfgWalk_sound (π : String → Option Procedure) (hprocs : Calls.ProcsOk π)
    (W : CFGFire) (f : Nat) (c : CFGCex) (F : Expression.Factory)
    (hEvalF : EvalFactoryWF F.factory) (hfac : FactoryWF (P := Expression) F)
    (hd : c.cfg.Denoting F) (hinv : Calls.CFGCfgInv π F (c.cfg.abs F))
    (h : cfgWalk π W f c = true) : CFGWalkReached π F W f c.cfg :=
  cfgWalk_go_sound π hprocs W f c.cfg F (boundedEvalSoundAt_of_evalFactoryWF F hEvalF) hfac f
    c.cfg _ [] (.refl _) hd rfl hinv h

/-- The configuration is about to run the check of a point target: the next command has
    metadata `md` (`atTransfer` false), or the block's commands are done and its conditional
    transfer has metadata `md` (`atTransfer` true). -/
def PointAt (md : MetaData Expression) (atTransfer : Bool) :
    ICFGConfig String Command Expression → Prop
  | .inBlock _ _ (c :: _) _ _ => atTransfer = false ∧ cmdMd c = md
  | .inBlock _ _ [] (.condGoto _ _ _ tmd) _ => atTransfer = true ∧ tmd = md
  | _ => False

/-- The step from `c` to `c'` enters the header `h` from the end of a block that `fromOk`
    accepts. -/
def EdgeInto (h : String) (fromOk : String → Bool) :
    ICFGConfig String Command Expression → ICFGConfig String Command Expression → Prop
  | .inBlock _ src [] _ _, .atBlock _ h' _ => h' = h ∧ fromOk src = true
  | _, _ => False

/-- `e` evaluates under the bounded evaluator at fuel `f`, in the environment of `c`, to a
    value equal to the false literal up to metadata. -/
def FalseAt (f : Nat) (c : ICFGConfig String Command Expression) (e : Expression.Expr) :
    Prop :=
  ∃ v, evalBounded f c.env.factory c.env.store.get e = some v ∧
    InterpLang.eqModuloMeta v (HasBool.ff (P := Expression)) = true

/-- **A CFG reference run reaches a walk target's check failing.** From the image of `start`,
    a CFG reference run reaches, on a feasible path, a configuration that denotes at `F` and:
    for a point check, is about to run the check (`PointAt`) with its expression false there;
    for a loop invariant, takes a step into the loop's header (`EdgeInto`: from outside the
    loop for `loopEntry`, along the back edge from `src` for `loopMaintain`) to a configuration
    that denotes at `F`, with the invariant false at the header. An assertion target is
    decided by its replay (`decideAt_sound`), not by a walk, so it has no such statement. The
    CFG counterpart of `PointReached` and `LoopVCReached`. -/
def CFGTarget.Reached (π : String → Option Procedure) (F : Expression.Factory) (f : Nat)
    (start : ICFGConfig String Command Expression) : CFGTarget → Prop
  | .assert _ _ => False
  | .point md atT e =>
    ∃ (revs : List (IEvent Expression)) (c : ICFGConfig String Command Expression),
      StepCFGStarE Expression (EvalCmdExtE π) (start.abs F) (revs.map (REvent.abs F)) (c.abs F) ∧
      c.Denoting F ∧ Calls.PathFeasible f revs ∧ PointAt md atT c ∧ FalseAt f c e
  | .loopEntry h back inv => edgeReached π F f start h (fun b => !back.contains b) inv
  | .loopMaintain h src inv => edgeReached π F f start h (· == src) inv
where
  /-- A CFG reference run reaches, on a feasible path, a step into `h` from a block `fromOk`
      accepts, with `inv` false at the header. -/
  edgeReached (π : String → Option Procedure) (F : Expression.Factory) (f : Nat)
      (start : ICFGConfig String Command Expression) (h : String) (fromOk : String → Bool)
      (inv : Expression.Expr) : Prop :=
    ∃ (revs : List (IEvent Expression)) (c : ICFGConfig String Command Expression)
      (revs' : List (IEvent Expression)) (c' : ICFGConfig String Command Expression),
      StepCFGStarE Expression (EvalCmdExtE π) (start.abs F) (revs.map (REvent.abs F)) (c.abs F) ∧
      c.Denoting F ∧
      StepCFGE Expression (EvalCmdExtE π) (c.abs F) (revs'.map (REvent.abs F)) (c'.abs F) ∧
      c'.Denoting F ∧ Calls.PathFeasible f (revs ++ revs') ∧ EdgeInto h fromOk c c' ∧
      FalseAt f c' inv

/-- A point check fires exactly at a configuration about to run the check, with its
    expression false there. -/
private theorem pointFires_spec {md : MetaData Expression} {atT : Bool} {e : Expression.Expr}
    {f : Nat}
    {c : ICFGConfig String Command Expression} (h : pointFires md atT e f c = true) :
    PointAt md atT c ∧ FalseAt f c e := by
  unfold pointFires at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨⟨h.1.1, h.1.2⟩, evalsFalse_iff.1 h.2⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨⟨h.1.1, h.1.2⟩, evalsFalse_iff.1 h.2⟩
  · simp at h

/-- A loop check fires exactly on a step into the header from an accepted block, with the
    invariant false at the header. -/
private theorem edgeFires_spec {h : String} {fromOk : String → Bool} {inv : Expression.Expr}
    {f : Nat}
    {c c' : ICFGConfig String Command Expression} (hf : edgeFires h fromOk inv f c c' = true) :
    EdgeInto h fromOk c c' ∧ FalseAt f c' inv := by
  unfold edgeFires at hf
  split at hf
  · simp only [Bool.and_eq_true, beq_iff_eq] at hf
    exact ⟨⟨hf.1.1, hf.1.2⟩, evalsFalse_iff.1 hf.2⟩
  · simp at hf

/-- **A valid claim for a check decided by a walk is a reference run reaching the check
    failing** (`CFGTarget.Reached`): for a point, loop-entry or loop-maintenance target `target`
    and a claim `c` valid for it (`CFGTarget.Valid`), a CFG reference run from the claim's start
    reaches, on a feasible path, the check with its expression or the loop's invariant false.
    Assumes what `cfgWalk_sound` assumes. -/
theorem CFGTarget.reached_of_valid {π : String → Option Procedure} {target : CFGTarget}
    {f : Nat} {c : CFGCex} (hv : target.Valid π f c) (hwalk : ∀ a k, target ≠ .assert a k)
    (hprocs : Calls.ProcsOk π)
    (F : Expression.Factory) (hEvalF : EvalFactoryWF F.factory)
    (hfac : FactoryWF (P := Expression) F) (hd : c.cfg.Denoting F)
    (hinv : Calls.CFGCfgInv π F (c.cfg.abs F)) :
    target.Reached π F f c.cfg := by
  cases target with
  | assert a k => exact absurd rfl (hwalk a k)
  | point md atT e =>
    obtain ⟨revs, c', hrun, hd', hpre | ⟨_, _, _, _, _, hpost⟩⟩ :=
      cfgWalk_sound π hprocs _ f c F hEvalF hfac hd hinv hv
    · obtain ⟨hat, hfalse⟩ := pointFires_spec hpre.2
      exact ⟨revs, c', hrun, hd', hpre.1, hat, hfalse⟩
    · simp at hpost
  | loopEntry hh back inv =>
    obtain ⟨revs, c', hrun, hd', hpre | ⟨revs', c'', hstep, hd'', hfeas, hpost⟩⟩ :=
      cfgWalk_sound π hprocs _ f c F hEvalF hfac hd hinv hv
    · simp at hpre
    · obtain ⟨hedge, hfalse⟩ := edgeFires_spec hpost
      exact ⟨revs, c', revs', c'', hrun, hd', hstep, hd'', hfeas, hedge, hfalse⟩
  | loopMaintain hh src inv =>
    obtain ⟨revs, c', hrun, hd', hpre | ⟨revs', c'', hstep, hd'', hfeas, hpost⟩⟩ :=
      cfgWalk_sound π hprocs _ f c F hEvalF hfac hd hinv hv
    · simp at hpre
    · obtain ⟨hedge, hfalse⟩ := edgeFires_spec hpost
      exact ⟨revs, c', revs', c'', hrun, hd', hstep, hd'', hfeas, hedge, hfalse⟩

/-- **A claim `decideAt` returns for a check decided by a walk is a reference run reaching
    the check failing** (`CFGTarget.Reached`): the claim is valid (`decideAt_valid`), so
    `CFGTarget.reached_of_valid` applies. Assumes what `cfgWalk_sound` assumes. -/
theorem decideAt_sound_walk {π : String → Option Procedure} {Fr : Lambda.Factory CoreLParams}
    {g : DetCFG} {target : CFGTarget} {oracle : List Expression.Expr}
    {fuel f : Nat} {c : CFGCex}
    (h : (decideAt π Fr g target oracle fuel).1 = some (c, f))
    (hwalk : ∀ a k, target ≠ .assert a k)
    (hprocs : Calls.ProcsOk π)
    (F : Expression.Factory) (hEvalF : EvalFactoryWF F.factory)
    (hfac : FactoryWF (P := Expression) F) (hd : c.cfg.Denoting F)
    (hinv : Calls.CFGCfgInv π F (c.cfg.abs F)) :
    target.Reached π F f c.cfg :=
  CFGTarget.reached_of_valid (decideAt_valid h).1 hwalk hprocs F hEvalF hfac hd hinv

/-! ## The start of a CFG without calls -/

/-- No command of any block of the CFG is a call. -/
def _root_.Core.DetCFG.callFree (g : DetCFG) : Bool :=
  g.blocks.all fun lb => lb.2.cmds.all fun c => c matches .cmd _

/-- **A claim `decideAt` returns starts at the entry block of its CFG** `g`, with an empty store
    and the factory `F` it was decided with (`startEnv`). -/
theorem decideAt_start {π : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {g : DetCFG} {target : CFGTarget} {oracle : List Expression.Expr}
    {fuel f : Nat} {c : CFGCex}
    (h : (decideAt π F g target oracle fuel).1 = some (c, f)) :
    c.cfg = .atBlock g g.entry (startEnv F) := by
  have key : ∀ (ok : Bool) (x y : CFGCex × Nat),
      (if ok then some x else none) = some y → x = y := by
    intro ok x y h
    cases ok <;> simp_all
  unfold decideAt at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (key _ _ _ h)
  rfl

/-- **The CFG invariant holds at the start of a CFG without calls.** For a CFG `g` none of
    whose commands is a call (`DetCFG.callFree`), the image under any factory `F` of the entry
    configuration with an empty store satisfies `CFGCfgInv π F`, for every runtime factory `Fr`
    and procedure table `π`. -/
theorem cfgCfgInv_start (π : String → Option Procedure) (F : Expression.Factory)
    (Fr : Lambda.Factory CoreLParams) {g : DetCFG} (hg : g.callFree = true) :
    Calls.CFGCfgInv π F ((ICFGConfig.atBlock g g.entry (startEnv Fr)).abs F) := by
  refine ⟨⟨fun x v hx => ?_, fun x v hx => ?_⟩, CFG.allCmds_of_mem fun lb hlb => ?_, rfl⟩
  · simp [IEnv.abs, startEnv, InterpLang.absStore] at hx
  · simp [IEnv.abs, startEnv, InterpLang.absStore] at hx
  · have hb := List.all_eq_true.1 hg lb hlb
    refine List.all_eq_true.2 fun c hc => ?_
    have hcmd := List.all_eq_true.1 hb c hc
    cases c with
    | cmd _ => rfl
    | call => simp at hcmd

/-- **The start premises hold at the empty-store entry of a CFG without calls.** A claim that
    starts at the entry block of a CFG `g` without calls (`DetCFG.callFree`) with an empty store
    and the factory `Fr` (`startEnv`) denotes at every factory `F` whose runtime factory is
    `Fr`, and its image satisfies `CFGCfgInv`: the premises `core_cfgReplaySound` and
    `cfgWalk_sound` ask of a claim's start. -/
theorem start_callFree {π : String → Option Procedure} {F : Expression.Factory}
    {Fr : Lambda.Factory CoreLParams} {g : DetCFG} {c : CFGCex}
    (hstart : c.cfg = .atBlock g g.entry (startEnv Fr)) (hg : g.callFree = true)
    (hFr : Fr = F.factory) :
    c.cfg.Denoting F ∧ Calls.CFGCfgInv π F (c.cfg.abs F) := by
  refine ⟨?_, hstart ▸ cfgCfgInv_start π F Fr hg⟩
  rw [hstart]
  refine ⟨fun x r hx => ?_, hFr⟩
  simp [startEnv, ICFGConfig.env] at hx

/-- **A claim `decideAt` returns for an assertion at a CFG without calls is a reference run that
    fails it.** `decideAt_sound` without its premises on the claim's start, for a claim decided
    at `F`'s runtime factory (`Fr = F.factory`): the start is the empty-store entry
    (`decideAt_start`), which meets them (`cfgCfgInv_start`). -/
theorem decideAt_sound_callFree {π : String → Option Procedure}
    {Fr : Lambda.Factory CoreLParams} {g : DetCFG} {a : AssertId Expression} {k : Bool}
    {oracle : List Expression.Expr} {fuel f : Nat} {c : CFGCex}
    (h : (decideAt π Fr g (.assert a k) oracle fuel).1 = some (c, f))
    (hg : g.callFree = true) (hprocs : Calls.ProcsOk π)
    (F : Expression.Factory) (hEvalF : EvalFactoryWF F.factory)
    (hfac : FactoryWF (P := Expression) F) (hFr : Fr = F.factory) :
    ∃ revs : List (IEvent Expression),
      Calls.CFGInterrupted π (c.cfg.abs F) (revs.map (REvent.abs F)) ∧
      (∃ ev ∈ revs, failureOfKind k a f ev = true) ∧
      Calls.PathFeasible f revs := by
  obtain ⟨hd, hinv⟩ := start_callFree (π := π) (decideAt_start h) hg hFr
  exact decideAt_sound h hprocs F hEvalF hfac hd hinv

end -- public section

end Core.CFGSourceReplay
