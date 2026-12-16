/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.InterpreterCFG
public import Strata.DL.Imperative.CFGSemantics
public import Strata.DL.Imperative.InterpreterSemanticsSpec
import Strata.DL.Imperative.CFGSemanticsProps
import all Strata.DL.Imperative.InterpreterCFG
import Strata.DL.Imperative.InterpreterSoundGeneric
public import Strata.DL.Imperative.StmtCFGCallSemantics

/-! # Soundness of the monadic CFG interpreter against `StepCFGE`

The executable, monad-generic `runInterpCFG`, run through any `InterpObs P m`
observation, is sound against the *event-trace* relational semantics `StepCFGE`
(`CFGSemantics.lean`): a successful run from a configuration `start` whose stores denote at
the factory `F` (`ICFGConfig.Denoting`) to `final` corresponds to a `StepCFGStarE` derivation
from the semantic image `start.abs F` to `final.abs F` whose emitted events are the semantic
images of the runtime events the run recorded in the observation's trace, and `final` denotes
at `F` again.

The whole-run bookkeeping is phrased against the observation's `trace`, which is
most-recent-first: a run that chronologically emits `evs` lands in a state whose
trace is `evs.reverse ++ (trace of the start state)`.  Both the command
correspondence hypothesis `hCmd` and the conclusion use this `evs.reverse ++ …`
shape.

Two hypotheses parameterize the theorem:
* `hCmd` — the command-level correspondence between the executable store-stepper
  `stepCmd` and the command relation `EvalCmd`, under a configuration invariant `Inv`
  (the reusable content proved for the structured engine, instantiated per
  language);
* `hPres` — `Inv` is closed under `StepCFGE` steps.

Each command runs at the factory and store of the configuration's environment.

This module's own content is the CFG control-flow induction, event-trace–aware.

`stepInterpCFG_soundG` and `runInterpCFG_soundG` are the same theorems over a command relation
that relates a global component `G` before and after a command, tracked through the monad state
(`GlobObs`), with the CFG run over the state `Env P × G` (`StepCFGGE`). The theorems over
`StepCFGE` are their instances at `G := Unit`, observed by `GlobObs.unit`.

Key theorems: `runInterpCFG_soundE` and `runInterpCFG_soundG` (whole-run soundness). -/

namespace Imperative

public section

variable {P : PureExpr} {l CmdT : Type} [BEq l]
variable [HasBool P] [HasBoolOps P] [HasFvars P]
    [DecidableEq P.Expr] [DecidableEq P.Ident] [InterpLang P]
variable {m : Type → Type} [Monad m] [InterpEffects P m] [MonadExcept StopReason m]

variable {G : Type}


omit [HasBoolOps P] [HasFvars P] in
/-- **Per-step soundness of `stepInterpCFG`, tracking the global value.** As
    `stepInterpCFG_soundE`, for a command relation `E` over the global value: a successful step
    from a state that stands for `γ` is one step over `Env P × G` to a state that stands for its
    end value. -/
theorem stepInterpCFG_soundG [InterpLangBool P] (obs : InterpObs P m) (gobs : GlobObs obs G)
    (E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop)
    (stepCmd : StepCmdStoreM P CmdT m) (Inv : CFGConfig l CmdT P → Prop) (F : P.Factory)
    (hCmd : ∀ fuel g t c cs tr (ρ : IEnv P) σ' cfgr st st' γ,
        RStore.Denoting F ρ.store.get → ρ.factory = InterpLang.rfactory F →
        Inv (.inBlock g t (c :: cs) tr (ρ.abs F)) →
        obs.run (stepCmd fuel ρ.factory ρ.store c) cfgr st = (.ok σ', st') →
        gobs.Denotes F st γ →
        ∃ (revs : List (IEvent P)) (γ' : G), obs.trace st' = revs.reverse ++ obs.trace st
          ∧ E F (InterpLang.absStore F ρ.store.get) γ c (InterpLang.absStore F σ'.get) γ'
            (revs.map (REvent.abs F))
          ∧ RStore.Denoting F σ'.get ∧ gobs.Denotes F st' γ')
    (hPres : ∀ a emitted b, StepCFGGE P E a emitted b → Inv a.1 → Inv b.1)
    (hEvalBridge : BoundedEvalSoundAt P F) (fuel : Nat)
    {start next : ICFGConfig l CmdT P} {cfgr : obs.Cfg} {st st' : obs.St} {γ : G}
    (hnt : ∀ ρ, start ≠ .terminal ρ) (hden : start.Denoting F) (hInv : Inv (start.abs F))
    (hγ : gobs.Denotes F st γ)
    (hrun : obs.run (stepInterpCFG stepCmd fuel start) cfgr st = (.ok next, st')) :
    (∃ (revs : List (IEvent P)) (γ' : G), obs.trace st' = revs.reverse ++ obs.trace st
      ∧ StepCFGGE P E (start.abs F, γ) (revs.map (REvent.abs F)) (next.abs F, γ') ∧
      gobs.Denotes F st' γ')
    ∧ next.Denoting F ∧ Inv (next.abs F) := by
  obtain ⟨hds, hfac⟩ := hden
  rcases start with ⟨g, t, ρ⟩ | ⟨g, t, _ | ⟨c, cs⟩, tr, ρ⟩ | ρ
  · simp only [stepInterpCFG] at hrun
    split at hrun <;> simp only [obs.run_pure, obs.run_throw, Prod.mk.injEq, reduceCtorEq,
      false_and, Except.ok.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hs : StepCFGGE P E (ICFGConfig.abs F (.atBlock g t ρ), γ)
        (([] : List (IEvent P)).map (REvent.abs F)) (ICFGConfig.abs F (.inBlock g t _ _ ρ), γ) :=
      StepCFGGeneric.fetch (m := (_, γ)) ‹_›
    exact ⟨⟨[], γ, by simp, hs, hγ⟩, ⟨hds, hfac⟩, hPres _ _ _ hs hInv⟩
  · simp only [stepInterpCFG, InterpMeter.evalE_unmetered] at hrun
    have hg := fun {c r : P.Expr}
        (hb : InterpLang.boundedEval (P := P) fuel ρ.factory ρ.store.get c = some r) =>
      BoundedEvalSoundAt.guard hEvalBridge hds (hfac ▸ hb)
    cases tr with
    | condGoto c tl el md =>
      simp only at hrun
      (repeat' (first
        | split at hrun
        | simp only [obs.run_pure, obs.run_throw, obs.run_bind, obs.branch_stuck, Prod.mk.injEq,
            reduceCtorEq, false_and, Except.ok.injEq] at hrun))
      all_goals obtain ⟨rfl, rfl⟩ := hrun
      all_goals subst_vars
      · have hs : StepCFGGE P E
            (ICFGConfig.abs F (.inBlock g t [] (.condGoto c tl el md) ρ), γ)
            (([] : List (IEvent P)).map (REvent.abs F)) (ICFGConfig.abs F (.atBlock g tl ρ), γ) :=
          StepCFGGeneric.goto_true (m := (_, γ)) ((hg ‹_›).1 ‹_›)
        exact ⟨⟨[], γ, by simp, hs, hγ⟩, ⟨hds, hfac⟩, hPres _ _ _ hs hInv⟩
      · have hs : StepCFGGE P E
            (ICFGConfig.abs F (.inBlock g t [] (.condGoto c tl el md) ρ), γ)
            (([] : List (IEvent P)).map (REvent.abs F)) (ICFGConfig.abs F (.atBlock g el ρ), γ) :=
          StepCFGGeneric.goto_false (m := (_, γ)) ((hg ‹_›).2 ‹_›)
        exact ⟨⟨[], γ, by simp, hs, hγ⟩, ⟨hds, hfac⟩, hPres _ _ _ hs hInv⟩
    | nondetGoto tl el md =>
      simp only [obs.run_bind] at hrun
      split at hrun
      · rename_i v st₁ hch
        have htr := (obs.choose_sound _ _ _ _ _ _ _ hch).2
        have hγ₁ := gobs.choose_keeps F _ _ _ _ _ _ _ γ hch hγ
        split at hrun <;> simp only [obs.run_pure, obs.run_bind, obs.branch_stuck, Prod.mk.injEq,
          reduceCtorEq, false_and, Except.ok.injEq] at hrun
        all_goals obtain ⟨rfl, rfl⟩ := hrun
        · have hs : StepCFGGE P E
              (ICFGConfig.abs F (.inBlock g t [] (.nondetGoto tl el md) ρ), γ)
              (([] : List (IEvent P)).map (REvent.abs F)) (ICFGConfig.abs F (.atBlock g tl ρ), γ) :=
            StepCFGGeneric.nondet_true (m := (_, γ))
          exact ⟨⟨[], γ, by simp [htr], hs, hγ₁⟩, ⟨hds, hfac⟩, hPres _ _ _ hs hInv⟩
        · have hs : StepCFGGE P E
              (ICFGConfig.abs F (.inBlock g t [] (.nondetGoto tl el md) ρ), γ)
              (([] : List (IEvent P)).map (REvent.abs F)) (ICFGConfig.abs F (.atBlock g el ρ), γ) :=
            StepCFGGeneric.nondet_false (m := (_, γ))
          exact ⟨⟨[], γ, by simp [htr], hs, hγ₁⟩, ⟨hds, hfac⟩, hPres _ _ _ hs hInv⟩
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and] at hrun
    | finish md =>
      simp only [obs.run_pure, Prod.mk.injEq, Except.ok.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hs : StepCFGGE P E (ICFGConfig.abs F (.inBlock g t [] (.finish md) ρ), γ)
          (([] : List (IEvent P)).map (REvent.abs F)) (ICFGConfig.abs F (.terminal ρ), γ) :=
        StepCFGGeneric.finish (m := (_, γ))
      exact ⟨⟨[], γ, by simp, hs, hγ⟩, ⟨hds, hfac⟩, hPres _ _ _ hs hInv⟩
  · simp only [stepInterpCFG, obs.run_bind, obs.run_pure] at hrun
    split at hrun <;> simp only [Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, false_and] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rename_i σ' _ hc
    obtain ⟨revs, γ', htr, he, hd', hγ'⟩ := hCmd _ _ _ _ _ _ _ _ _ _ _ _ hds hfac hInv hc hγ
    have hs : StepCFGGE P E (ICFGConfig.abs F (.inBlock g t (c :: cs) tr ρ), γ)
        (revs.map (REvent.abs F))
        (ICFGConfig.abs F (.inBlock g t cs tr { ρ with store := σ' }), γ') :=
      StepCFGGeneric.step_cmd (m := (_, γ)) (m' := (_, γ')) he
    exact ⟨⟨revs, γ', htr, hs, hγ'⟩, ⟨hd', hfac⟩, hPres _ _ _ hs hInv⟩
  · exact absurd rfl (hnt _)

omit [HasBoolOps P] [HasFvars P] in
/-- **Soundness of the monadic CFG interpreter, tracking the global value.** As
    `runInterpCFG_soundE`, for a command relation `E` over the global value: a successful run
    from a state that stands for `γ` is a run over `Env P × G` from `γ` to a value the end state
    stands for. -/
theorem runInterpCFG_soundG [InterpLangBool P] (obs : InterpObs P m) (gobs : GlobObs obs G)
    (E : P.Factory → SemanticStore P → G → CmdT → SemanticStore P → G → Trace P → Prop)
    (stepCmd : StepCmdStoreM P CmdT m) (Inv : CFGConfig l CmdT P → Prop) (F : P.Factory)
    (hCmd : ∀ fuel g t c cs tr (ρ : IEnv P) σ' cfgr st st' γ,
        RStore.Denoting F ρ.store.get → ρ.factory = InterpLang.rfactory F →
        Inv (.inBlock g t (c :: cs) tr (ρ.abs F)) →
        obs.run (stepCmd fuel ρ.factory ρ.store c) cfgr st = (.ok σ', st') →
        gobs.Denotes F st γ →
        ∃ (revs : List (IEvent P)) (γ' : G), obs.trace st' = revs.reverse ++ obs.trace st
          ∧ E F (InterpLang.absStore F ρ.store.get) γ c (InterpLang.absStore F σ'.get) γ'
            (revs.map (REvent.abs F))
          ∧ RStore.Denoting F σ'.get ∧ gobs.Denotes F st' γ')
    (hPres : ∀ a emitted b, StepCFGGE P E a emitted b → Inv a.1 → Inv b.1)
    (hEvalBridge : BoundedEvalSoundAt P F) :
    ∀ (fuel : Nat) (start final : ICFGConfig l CmdT P) (cfgr : obs.Cfg) (st st' : obs.St)
      (γ : G),
      start.Denoting F → Inv (start.abs F) → gobs.Denotes F st γ →
      obs.run (runInterpCFG stepCmd fuel start) cfgr st = (.ok final, st') →
      ∃ (revs : List (IEvent P)) (γ' : G), obs.trace st' = revs.reverse ++ obs.trace st
        ∧ ReflTransTrace (StepCFGGE P E) (start.abs F, γ) (revs.map (REvent.abs F))
          (final.abs F, γ')
        ∧ final.Denoting F ∧ gobs.Denotes F st' γ' := by
  intro fuel c _ _ s _ γ hd hi hγ h
  unfold runInterpCFG at h
  fun_induction runInterpCFG.go stepCmd fuel fuel c generalizing s γ <;>
    simp only [InterpObs.run_pure, InterpObs.run_throw, InterpObs.run_bind, Prod.mk.injEq,
      Except.ok.injEq, reduceCtorEq, false_and] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], γ, by simp, .refl _, hd, hγ⟩
  rename_i hnt ih
  split at h <;> rename_i hs
  · obtain ⟨⟨revs, γ₁, htr, hstepE, hγ₁⟩, hd', hi'⟩ :=
      stepInterpCFG_soundG obs gobs E stepCmd Inv F hCmd hPres hEvalBridge _
        (fun ρ heq => hnt ρ heq) hd hi hγ hs
    obtain ⟨revs2, γ₂, htr2, hrest, hdf, hγ₂⟩ := ih _ _ _ hd' hi' hγ₁ h
    refine ⟨revs ++ revs2, γ₂, by simp [htr, htr2], ?_, hdf, hγ₂⟩
    rw [List.map_append]
    exact .step _ _ _ _ _ hstepE hrest
  · simp at h


omit [DecidableEq P.Expr] [DecidableEq P.Ident] [InterpLang P] in
/-- A CFG step over the state `CFGConfig × Unit` and the command relation `EvalCmd` at `Unit` is a
    `StepCFGE` step. -/
private theorem stepCFGE_ofUnitG {EvalCmd : EvalCmdParamE P CmdT (Event P)}
    {a b : CFGConfig l CmdT P × Unit} {evs : List (Event P)}
    (h : StepCFGGE P (fun f σ _ c σ' _ evs => EvalCmd f σ c σ' evs) a evs b) :
    StepCFGE P EvalCmd a.1 evs b.1 := by
  cases h with
  | fetch h => exact .fetch h
  | step_cmd h => exact .step_cmd h
  | goto_true h => exact .goto_true h
  | goto_false h => exact .goto_false h
  | nondet_true => exact .nondet_true
  | nondet_false => exact .nondet_false
  | finish => exact .finish

/-- **Per-step soundness of `stepInterpCFG`.**  One successful executable CFG step from a
    non-terminal config that satisfies a configuration invariant `Inv` is one transition of the
    event-trace CFG reference relation `StepCFGE`, emitting exactly the events the step recorded
    (chronologically, so the observed trace grows by their reverse), and the next config
    satisfies `Inv`.  It assumes that each successful command step is a reference command step,
    that `Inv` is closed under reference steps, and that at the factory `F` every value the
    bounded evaluator commits to denotes the reference evaluator's value. -/
theorem stepInterpCFG_soundE [InterpLangBool P]
    (obs : InterpObs P m)
    (EvalCmd : EvalCmdParamE P CmdT (Event P))
    (stepCmd : StepCmdStoreM P CmdT m)
    (Inv : CFGConfig l CmdT P → Prop)
    (F : P.Factory)
    (hCmd : ∀ fuel g t c cs tr (ρ : IEnv P) σ' cfgr st st',
        RStore.Denoting F ρ.store.get → ρ.factory = InterpLang.rfactory F →
        Inv (.inBlock g t (c :: cs) tr (ρ.abs F)) →
        obs.run (stepCmd fuel ρ.factory ρ.store c) cfgr st = (.ok σ', st') →
        ∃ revs : List (IEvent P), obs.trace st' = revs.reverse ++ obs.trace st
          ∧ EvalCmd F (InterpLang.absStore F ρ.store.get) c (InterpLang.absStore F σ'.get)
            (revs.map (REvent.abs F))
          ∧ RStore.Denoting F σ'.get)
    (hPres : ∀ a emitted b,
        StepCFGE P EvalCmd a emitted b → Inv a → Inv b)
    (hEvalBridge : BoundedEvalSoundAt P F)
    (fuel : Nat)
    {start next : ICFGConfig l CmdT P} {cfgr : obs.Cfg} {st st' : obs.St}
    (hnt : ∀ ρ, start ≠ .terminal ρ)
    (hden : start.Denoting F)
    (hInv : Inv (start.abs F))
    (hrun : obs.run (stepInterpCFG stepCmd fuel start) cfgr st = (.ok next, st')) :
    (∃ revs : List (IEvent P), obs.trace st' = revs.reverse ++ obs.trace st
      ∧ StepCFGE P EvalCmd (start.abs F) (revs.map (REvent.abs F)) (next.abs F))
    ∧ next.Denoting F ∧ Inv (next.abs F) := by
  obtain ⟨⟨revs, γ', htr, hs, -⟩, hd, hi⟩ := stepInterpCFG_soundG obs (GlobObs.unit obs)
    (fun f σ _ c σ' _ evs => EvalCmd f σ c σ' evs) stepCmd Inv F
    (fun fuel g t c cs tr ρ σ' cfgr st st' _ hd hrf hi hc _ =>
      let ⟨revs, htr, he, hd'⟩ := hCmd fuel g t c cs tr ρ σ' cfgr st st' hd hrf hi hc
      ⟨revs, (), htr, he, hd', trivial⟩)
    (fun a e b hs hi => hPres a.1 e b.1 (stepCFGE_ofUnitG (EvalCmd := EvalCmd) hs) hi)
    hEvalBridge fuel hnt hden hInv
    (γ := ()) trivial hrun
  exact ⟨⟨revs, htr, stepCFGE_ofUnitG hs⟩, hd, hi⟩

/-- **Soundness of the monadic CFG interpreter against `StepCFGE`.**  A successful
    observation of `runInterpCFG` from a config `start` whose `CFGConfig` (`ICFGConfig.abs`)
    satisfies a configuration invariant `Inv` to `final` is a derivation from the `CFGConfig` of
    `start` to that of `final` of `StepCFGStarE`, the multi-step
    event-trace CFG reference semantics, emitting exactly the run's recorded events
    (chronologically, so the observed trace grows by their reverse).  It assumes that each
    successful command step is a reference command step, that `Inv` is closed under reference
    steps, and that at the factory `F` every value the bounded evaluator commits to denotes the
    reference evaluator's value. -/
theorem runInterpCFG_soundE [InterpLangBool P]
    (obs : InterpObs P m)
    (EvalCmd : EvalCmdParamE P CmdT (Event P))
    (stepCmd : StepCmdStoreM P CmdT m)
    (Inv : CFGConfig l CmdT P → Prop)
    (F : P.Factory)
    (hCmd : ∀ fuel g t c cs tr (ρ : IEnv P) σ' cfgr st st',
        RStore.Denoting F ρ.store.get → ρ.factory = InterpLang.rfactory F →
        Inv (.inBlock g t (c :: cs) tr (ρ.abs F)) →
        obs.run (stepCmd fuel ρ.factory ρ.store c) cfgr st = (.ok σ', st') →
        ∃ revs : List (IEvent P), obs.trace st' = revs.reverse ++ obs.trace st
          ∧ EvalCmd F (InterpLang.absStore F ρ.store.get) c (InterpLang.absStore F σ'.get)
            (revs.map (REvent.abs F))
          ∧ RStore.Denoting F σ'.get)
    (hPres : ∀ a emitted b,
        StepCFGE P EvalCmd a emitted b → Inv a → Inv b)
    (hEvalBridge : BoundedEvalSoundAt P F) :
    ∀ (fuel : Nat) (start final : ICFGConfig l CmdT P) (cfgr : obs.Cfg) (st st' : obs.St),
      start.Denoting F → Inv (start.abs F) →
      obs.run (runInterpCFG stepCmd fuel start) cfgr st = (.ok final, st') →
      ∃ revs : List (IEvent P), obs.trace st' = revs.reverse ++ obs.trace st
        ∧ StepCFGStarE P EvalCmd (start.abs F) (revs.map (REvent.abs F)) (final.abs F)
        ∧ final.Denoting F := by
  intro fuel start final cfgr st st' hd hi h
  obtain ⟨revs, γ', htr, R, hdf, -⟩ := runInterpCFG_soundG obs (GlobObs.unit obs)
    (fun f σ _ c σ' _ evs => EvalCmd f σ c σ' evs) stepCmd Inv F
    (fun fuel g t c cs tr ρ σ' cfgr st st' _ hd hrf hi hc _ =>
      let ⟨revs, htr, he, hd'⟩ := hCmd fuel g t c cs tr ρ σ' cfgr st st' hd hrf hi hc
      ⟨revs, (), htr, he, hd', trivial⟩)
    (fun a e b hs hi => hPres a.1 e b.1 (stepCFGE_ofUnitG (EvalCmd := EvalCmd) hs) hi)
    hEvalBridge fuel start final cfgr
    st st' () hd hi trivial h
  exact ⟨revs, htr, Calls.reflTransTrace_map Prod.fst (fun _ _ _ hs => stepCFGE_ofUnitG hs) R, hdf⟩

end -- public section

end Imperative
