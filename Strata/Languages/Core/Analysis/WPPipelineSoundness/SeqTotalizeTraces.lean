/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeSim
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Imperative.CmdSemantics
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.DL.Imperative.Logic.TraceRelationsProps
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement

/-! # Totalized bodies over-approximate the traces of the original

A runtime factory whose function definitions are rewritten so that they hold in a model of the
original (`FactoryReframesAt`, `eval_reframeAt` in `FactorySwap.lean`) evaluates every
expression as the original. Over it, the
totalization of a call-free body over-approximates the original's traces in mainline's
`OverapproximatesTraces2UptoWhen` form: entries are related by carrying the runtime factory
(`TotIn`), and traces by `TotTrace`, under which every assertion and cover is kept, assumptions
are weakened, and each side's events are read over its own factory. `TotTrace` reflects the
validity of the last assertion of a prefix and keeps reachability, as the per-procedure lifting
(`ProcedureWiseLift`) needs.

## Key definitions

`TotIn`, `TotTrace`.

## Key theorems

- `totTrace_lastAssertReflected`, `totTrace_reachable`: what `TotTrace` keeps.
- `tot_overapproximatesTraces`: totalizing a call-free body over-approximates its traces.
-/

public section

namespace Core.SeqTotalize

open Core Imperative Lambda Core.Specification.Analysis.WPPipeline

/-! ## The relations -/

/-- The entry relation: the source's runtime factory is over `F`, and the target is the
    source with its runtime factory carried to `G`. -/
@[expose] def TotIn (F G : Lambda.Factory CoreLParams) (ρ ρ' : Imperative.Env Expression) :
    Prop :=
  ρ.factory.factory = F ∧ ∃ h : FactoryReframesAt ρ.factory G,
    ρ' = { ρ with factory := ρ.factory.reframeAt h }

/-- **The trace relation of totalization across factories**: assumptions weakened and every
    assertion and cover kept under evaluation, the source's events captured over `F` and the
    target's over `G`. -/
@[expose] def TotTrace (F G : Lambda.Factory CoreLParams) (t t' : Trace Expression) : Prop :=
  Trace.WeakensAssumes BigStep.evalInterp t t' ∧ (∀ ev ∈ t, ev.condition.factory.factory = F) ∧
    ∀ ev ∈ t', ev.condition.factory.factory = G

/-- On a trace over `F`, the assumptions hold under `DenoteBasedInterp F` in a world exactly when
    they hold under evaluation. -/
private theorem assumptionsHold_denote_iff {F : Lambda.Factory CoreLParams}
    {t : Trace Expression} (ht : ∀ ev ∈ t, ev.condition.factory.factory = F)
    (w : (Logic.DenoteBasedInterp F).World) :
    Trace.AssumptionsHold Expression (Logic.DenoteBasedInterp F) w t ↔
      Trace.AssumptionsHold Expression BigStep.evalInterp () t :=
  forall_congr' fun c => imp_congr_right fun hc =>
    (Logic.evalInterp_holds_iff_denoteBasedInterp w c (ht _ hc)).symm

/-- On a trace over `F`, assertion validity under `DenoteBasedInterp F` is validity under
    evaluation. -/
private theorem assertionsValid_denote {F : Lambda.Factory CoreLParams}
    {t : Trace Expression} (ht : ∀ ev ∈ t, ev.condition.factory.factory = F)
    (hv : Trace.AssertionsValid Expression (Logic.DenoteBasedInterp F) t) :
    Trace.AssertionsValid Expression BigStep.evalInterp t := by
  rw [Trace.AssertionsValid_iff_occurrences] at hv ⊢
  intro pre c post hp _ hpre
  obtain ⟨ev, hevc, hpre', hev⟩ : ∃ ev : Event Expression, ev.condition = c ∧
      (∀ e ∈ pre, e ∈ t) ∧ ev ∈ t := by
    rcases hp with hp | hp <;> subst hp
    · exact ⟨.assert c, rfl, fun e he => List.mem_append_left _ he,
        List.mem_append_right _ List.mem_cons_self⟩
    · exact ⟨.check c, rfl, fun e he => List.mem_append_left _ he,
        List.mem_append_right _ List.mem_cons_self⟩
  have hpo : ∀ ev ∈ pre, ev.condition.factory.factory = F := fun ev hev => ht ev (hpre' ev hev)
  exact (Logic.evalInterp_holds_iff_denoteBasedInterp ⟨fun _ => True⟩ c
    (hevc ▸ ht ev hev)).2
    (hv pre c post hp _ ((assumptionsHold_denote_iff hpo _).2 hpre))

/-- **The trace relation reflects the validity of the last assertion of a prefix.** -/
theorem totTrace_lastAssertReflected (F G : Lambda.Factory CoreLParams) :
    LastAssertReflected (TotTrace F G) (Logic.DenoteBasedInterp F)
      (Logic.DenoteBasedInterp G) := by
  rintro t t' ⟨hW, hs, ht⟩ hv t₀ c hlast w hw
  have hval := (Trace.AssertionsValid_iff_occurrences _).1
    (hW.assertionsValid_reflect (assertionsValid_denote ht hv))
  have hs₀ : ∀ ev ∈ t₀, ev.condition.factory.factory = F := fun ev hev => hs ev
    (by rcases hlast with rfl | rfl <;> exact List.mem_append_left _ hev)
  have hw' := (assumptionsHold_denote_iff hs₀ w).1 hw
  rcases hlast with rfl | rfl
  · exact (Logic.evalInterp_holds_iff_denoteBasedInterp w c
      (hs (.assert c) (by simp))).1 (hval t₀ c [] (Or.inl rfl) () hw')
  · exact (Logic.evalInterp_holds_iff_denoteBasedInterp w c
      (hs (.check c) (by simp))).1 (hval t₀ c [] (Or.inr rfl) () hw')

/-- **The trace relation keeps reachability.** -/
theorem totTrace_reachable {F G : Lambda.Factory CoreLParams} {t t' : Trace Expression}
    (h : TotTrace F G t t') :
    Trace.Reachable Expression (Logic.DenoteBasedInterp F) t →
      Trace.Reachable Expression (Logic.DenoteBasedInterp G) t' := fun ⟨w, hw⟩ =>
  ⟨⟨fun _ => True⟩, (assumptionsHold_denote_iff h.2.2 _).2
    (h.1.assumptionsHold_transfer ((assumptionsHold_denote_iff h.2.1 w).1 hw))⟩

/-- **A trace and its counterpart, carried to the reframed factory, weaken nothing.** -/
private theorem weakens_tot {M : Lambda.ModeledFactory CoreLParams} {G : Lambda.Factory CoreLParams}
    (h : FactoryReframesAt M G) (hagr : TotAgree M) :
    ∀ {t t₁ : Trace Expression}, List.Rel₂ EvTot t t₁ → (∀ e ∈ t, e.condition.factory = M) →
      Trace.WeakensAssumes BigStep.evalInterp t (t₁.map (Event.withFactory (M.reframeAt h)))
  | [], [], .nil, _ => .nil
  | e :: t, e' :: t₁, .cons he hr, hf => by
    refine .cons ?_ (weakens_tot h hagr hr fun e' he' => hf e' (List.mem_cons_of_mem _ he'))
    have hM := hf e List.mem_cons_self
    have hiff : ∀ (c : EventArg Expression), c.factory = M → CheckedAnn c.expr →
        (BigStep.evalInterp.holds () c ↔
          BigStep.evalInterp.holds () { c with factory := M.reframeAt h, expr := tot c.expr }) := by
      rintro c hc ha
      change Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory) ↔
        Expression.eval (M.reframeAt h) c.store (tot c.expr) =
          some (HasBool.ttVal (M.reframeAt h))
      rw [eval_reframeAt, hagr _ _ ha, hc]
      rfl
    rcases e with c | c | c | c <;> rcases e' with c' | c' | c' | c' <;>
      simp only [EvTot] at he <;> obtain ⟨rfl, ha⟩ := he
    · exact ⟨rfl, rfl, fun w => hiff c hM ha⟩
    · exact ⟨rfl, rfl, fun w => hiff c hM ha⟩
    · exact ⟨rfl, rfl, fun w => (hiff c hM ha).1⟩
    · exact ⟨rfl, rfl, fun w => hiff c hM ha⟩

open Classical in
/-- **Totalizing a call-free body, read over a factory with totalized definitions,
    over-approximates its traces.** From an entry over `F`, which resolves the checked sequence
    operations to Core's built-ins, to the entry with its runtime factory carried to `G`: prefixes
    and completed runs correspond by `TotTrace F G`, completed runs end in the same store with
    the factory carried, and the target entry meets the gate. -/
theorem tot_overapproximatesTraces (π : String → Option Procedure)
    (params : Logic.InitEnvWFParams) {F G : Lambda.Factory CoreLParams} (hF : SeqBuiltins F)
    {ss ss' : Statements} (hrel : BlockTot ss ss') (hnc : Statements.noCalls ss = Bool.true) :
    Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen (TotTrace F G)
      (TotTrace F G) (TotIn F G) (TotIn F G)
      (Logic.EventLang.coreBlock π) (Logic.EventLang.coreBlock π)
      (fun x => if x = ss then some ss' else none) (· = ss) params params := by
  rintro st st' hT rfl ρ₀ _ ⟨hF', h, rfl⟩ hwf
  simp only [ite_true] at hT
  cases hT
  have hagr : TotAgree ρ₀.factory := fun σ e ha =>
    eval_tot (seqAgree_of_interp ρ₀.factory.model (hF' ▸ hF)) σ ha
  have hS := sameEval_reframeAt ρ₀.factory h
  have hWB : WellFormedSemanticEvalBool (P := Expression) (ρ₀.factory.reframeAt h) := hwf.bool
  have hG : ∀ (t : Trace Expression), ∀ ev ∈ t.map (Event.withFactory (ρ₀.factory.reframeAt h)),
      ev.condition.factory.factory = G := fun t ev hev => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hev
    rw [Event.withFactory_condition]
    rfl
  refine ⟨fun cfg trace hr => ?_, fun ρ' trace hr => ?_, fun l ρ' trace hr => ?_,
    blockInitEnvWF_reframeAt h rfl (gate_tot hrel hwf)⟩
  all_goals have hFr := Logic.star_evalE hr hnc
  all_goals have hev := Logic.coreBlock_events_factory hnc hr
  all_goals have hsrc : ∀ ev ∈ trace, ev.condition.factory.factory = F := fun ev he =>
    (hev ev he).symm ▸ hF'
  · rcases Classical.em (trace = []) with rfl | htr
    · exact ⟨_, [], .refl _, .nil, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil⟩
    obtain ⟨t₁, hb₁, hr₁⟩ := breach_tot hagr (Imperative.BigStep.star_breach hFr htr) hrel
    obtain ⟨cfg', hc⟩ := Imperative.BigStep.breach_star hWB
      (Imperative.BigStep.breach_sameEval hS hb₁)
    exact ⟨cfg', _, Logic.star_core π hc, weakens_tot h hagr hr₁ hev, hsrc, hG _⟩
  all_goals
    have hE := starE_preserves_factory hFr
    obtain ⟨σ', F'⟩ := ρ'
    cases hE
    first
    | have hb := Imperative.BigStep.star_brun.1 hFr
    | have hb := Imperative.BigStep.star_brun.2 hFr
    obtain ⟨t₁, hb₁, hr₁⟩ := brun_tot hagr hb hrel
    exact ⟨_, _, Logic.star_core π (Imperative.BigStep.brun_star hWB
      (Imperative.BigStep.brun_sameEval hS hb₁)), ⟨hF', h, rfl⟩,
      weakens_tot h hagr hr₁ hev, hsrc, hG _⟩

end Core.SeqTotalize
