/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core.PipelineProducerUnit
public import Strata.Languages.Core.PipelineRunRecords
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.DefinitionSlicing
import all Strata.Languages.Core.InterpreterReplay
import all Strata.Languages.Core.RuntimeCompositionProof
import all Strata.Languages.Core.PipelineUnitChain
import Strata.Languages.Core.PipelineRunRecordsProps
import Strata.Languages.Core.PipelineUnitChainProps
import Strata.DL.Imperative.Counterexample.Tactics
import Strata.Languages.Core.DefinitionSlicingProps
import Strata.Languages.Core.Counterexample.ValuationToRunProducerProps

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

/-! # End-to-end soundness of a lifted counterexample

`verify` transforms the program with `runTransformsWithBackLinks`, extracts the obligations
of the program the pipeline returns, discharges them, and lifts each result's model with
`VCResult.liftCounterexample` through the carriers the run recorded.  `verify` itself runs
the solvers in `EIO` and is not reasoned about here; `verify_counterexample_sound` is stated
about the two pure pieces it composes: a successful pipeline run, and the lift of a result
whose linked obligation is one the verifier's extraction produced from the run's output, the
result's own obligation being that one without some of its definitions.

What a valid outcome guarantees: each slice of the chain is a well-formed configuration and
the head is the top of the first level's unit; the claim, when there is one, is
`genuineFeasibleT` — a replay of the unit from the claim's store and oracle reaches a failing
occurrence of the target on a feasible path.  The units are contract-wrapped procedure bodies
(`WPObl.procPassive`): the preconditions are assumed before the body and the postconditions
asserted after it, so a claim's path passes the preconditions' assumes, and a failing
postcondition is an assertion of the unit.  The lift chooses each level's unit by procedure,
starting at the obligation procedure the extracted obligation comes from.

Key theorems:

* `verify_counterexample_sound` — the top-level statement;
* `verify_counterexample_sound_levelsT` — the same from per-level validity for the lifted
  target;
* `LiftPremises.of_obligation` — the premises for a result pending with its own obligation;
* `extractedFuel_valid` — the validation fuel the lift gives its extraction is valid
  (`CexValuationValid`).

Key definition: `LiftPremises`, the premises of the end-to-end theorems. They use
`VCResult.target`, `VCResult.liftObligation` (`Verifier.lean`), `DefinitionsRemoved`
(`DefinitionSlicing.lean`) and `cexValuationValid_of_lift` (`ValuationToRunProducerProps.lean`). -/

namespace Core

open Imperative

public section

/-- The premises the end-to-end soundness theorems share about one verifier result: the run
    of the pipeline that produced the obligation program `pk`, the factory the lift replays
    with, and the result's pending reconstruction inputs. The obligation these inputs carry
    (`VCResult.liftObligation`), which the lift reads, is one the linked extraction produced
    from `pk`; the result's own obligation is that one without some of its definitions, as the
    verifier discharges it. -/
structure LiftPremises (p : Program) (phases : List PipelinePhase) (pk : Program)
    (links : LiftWorkBudget → List RuntimeBackLink) (factory : @Lambda.Factory CoreLParams)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink) : Prop where
  /-- A run of `phases` on `p` succeeds with output program `pk` and carriers `links`, a
      function of the share they are built under. -/
  run : ∃ s0 ctx pfx w st w',
    runTransformsWithBackLinks p phases s0 ctx pfx w = .ok (pk, st, links) w'
  /-- The factory is well-formed. -/
  factoryWF : Lambda.FactoryWF factory
  /-- No constructor of the factory produces a Boolean. -/
  constrsNotBool : Lambda.FactoryG.ConstrsNotBool factory
  /-- The result is pending with the solver's `valuation`, the back-link `link` and an
      obligation. -/
  pending : ∃ verdict lob, result.reconstruction = .pending (some (valuation, verdict, link, lob))
  /-- The obligation the result is pending with, with `link`, is one the linked extraction
      produces from `pk`, and the result's obligation is that one without some of its
      definitions. -/
  extracted : ∃ arr, ObligationExtraction.extractLinkedObligations pk = .ok arr ∧
    (result.liftObligation, link) ∈ arr.toList ∧
    DefinitionsRemoved result.liftObligation result.obligation
  /-- The valuation is adequate for the obligation (`ModelBinds`): it binds every input and
      nondeterministically written variable to a well-typed value or a default exists for it,
      and it binds every free variable of the goal, for the obligation the lift reads. -/
  modelBinds : ModelBinds link result.liftObligation factory valuation
  /-- The obligation program is well-scoped under the entry store built from the valuation. -/
  wellScoped : ∀ env oracle,
    valuationToEnv factory (PassiveUnit.forObligation link result.liftObligation)
        result.liftObligation link valuation = .ok (env, oracle) →
    WellScopedObl env.store.get link.entryStatements

/-- **The premises for a result pending with its own obligation.**  When the obligation a
    result is pending with is its own (`lob := result.obligation`), the premise that it is an
    extracted one is the membership of the result's obligation in the linked extraction:
    `LiftPremises` then holds from the premises about the result's obligation, as for a result
    discharged with all its definitions. -/
theorem LiftPremises.of_obligation {p : Program} {phases : List PipelinePhase} {pk : Program}
    {links : LiftWorkBudget → List RuntimeBackLink} {factory : @Lambda.Factory CoreLParams}
    {result : VCResult}
    {valuation : RStore Expression} {link : ObligationExtraction.ExtractBackLink}
    (hrun : ∃ s0 ctx pfx w st w',
      runTransformsWithBackLinks p phases s0 ctx pfx w = .ok (pk, st, links) w')
    (hWF : Lambda.FactoryWF factory) (hCB : Lambda.FactoryG.ConstrsNotBool factory)
    (hpend : ∃ verdict, result.reconstruction =
      .pending (some (valuation, verdict, link, result.obligation)))
    (hext : ∃ arr, ObligationExtraction.extractLinkedObligations pk = .ok arr ∧
      (result.obligation, link) ∈ arr.toList)
    (hmb : ModelBinds link result.obligation factory valuation)
    (hsc : ∀ env oracle,
      valuationToEnv factory (PassiveUnit.forObligation link result.obligation)
          result.obligation link valuation = .ok (env, oracle) →
      WellScopedObl env.store.get link.entryStatements) :
    LiftPremises p phases pk links factory result valuation link := by
  obtain ⟨verdict, hp⟩ := hpend
  have hl : result.liftObligation = result.obligation := by simp [VCResult.liftObligation, hp]
  obtain ⟨arr, ha, hm⟩ := hext
  exact ⟨hrun, hWF, hCB, ⟨verdict, _, hp⟩, ⟨arr, ha, hl ▸ hm, hl ▸ .refl _⟩, hl ▸ hmb,
    hl ▸ hsc⟩

/-- **The lift's outcome is `composeRuntimeBackLinks`'.**  The outcome of
    `composeRuntimeBackLinksRanOut`, which `VCResult.liftCounterexample` reads, is the outcome
    `composeRuntimeBackLinks` gives: both fold `composeRuntimeBackLinks.step`, and the first carries
    whether a level ran out alongside. -/
private theorem composeRuntimeBackLinksRanOut_fst (target : Target)
    (π : String → Option Procedure) (links : List RuntimeBackLink)
    (initial : BackLinkOutcome Expression Command) (procName : Option String) :
    (composeRuntimeBackLinksRanOut target π links initial procName).1 =
      composeRuntimeBackLinks target π links initial procName := by
  have h : ∀ {α β γ : Type} (f : α × γ → β → α × γ) (g : α → β → α),
      (∀ a b, (f a b).1 = g a.1 b) → ∀ (l : List β) (A : α × γ),
        (l.foldl f A).1 = l.foldl g A.1 := by
    intro _ _ _ f g hf l
    induction l with
    | nil => intro; rfl
    | cons _ _ ih => intro A; simp only [List.foldl_cons, ih, hf]
  unfold composeRuntimeBackLinksRanOut composeRuntimeBackLinks
  exact congrArg Prod.fst (h _ _ (fun ⟨_, _⟩ _ => rfl) _ _)

/-- The validation fuel the lift gives its extraction (`extractedFuel`, from the valuation
    `valuation` with verdict `verdict` for the extracted obligation `lob`, in `factory`) is valid
    (`CexValuationValid`): when it is a fuel, the bounded check at that fuel finds `valuation`
    violating `lob`. -/
theorem extractedFuel_valid [LiftWorkBudget] (factory : @Lambda.Factory CoreLParams)
    (valuation : RStore Expression) (verdict : Imperative.CEValidationVerdict String)
    (lob : ProofObligation Expression) :
    CexValuationValid factory lob
      { valuation := valuation, fuel := (extractedFuel factory valuation verdict lob).1 } := by
  have h := cexValuationValid_of_lift factory lob valuation verdict vcCheckDefaultFuel
    liftWorkBudget
  cases verdict <;> exact h

/-- **End-to-end soundness from per-level validity for the lifted target.**  As
    `verify_counterexample_sound`, with every level of the run valid for the target it lifts
    (`LevelsOKT`) in place of validity for every target (`LevelsOK`, which implies it:
    `levelsOKT_of_levelsOK`). -/
theorem verify_counterexample_sound_levelsT
    (p : Program) (phases : List PipelinePhase) (pk : Program)
    (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (h : LiftPremises p phases pk links factory result valuation link)
    (huniq : pk.ProcNamesUnique) :
    (∃ records, RunRecords p phases pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        LevelsOKT π (pk.unitBodyOf link.procName) result.target (some link.procName) (links w) →
        ∀ o, (result.liftCounterexample factory π (links w) pk).reconstruction =
            .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) := by
  letI : LiftWorkBudget := ⟨result.liftStageWorkLeft⟩
  obtain ⟨⟨_, _, _, _, _, _, hrun⟩, hWF, hCB, ⟨verdict, lob, hpend⟩, ⟨_, hext, hmem, hrm⟩, hmb,
    hsc⟩ := h
  have hl : result.liftObligation = lob := by simp [VCResult.liftObligation, hpend]
  rw [hl] at hmem hrm hmb hsc
  obtain ⟨hlab, -, -, hmd, -⟩ := hrm
  obtain ⟨hbody, hvalid⟩ :=
    reconstructAssertionFromCexValuationW_valid_bodyOf_of_cex _ _ _ hext _ _ hmem huniq π _
      (extractedFuel factory valuation verdict lob).2 hWF hCB _
      (extractedFuel_valid ..) (fun _ _ => hmb) (fun _ e o _ => hsc e o)
  obtain ⟨records, hrecs⟩ := runTransformsWithBackLinks_records _ _ _ _ _ _ _ _ _ _ hrun
  refine ⟨⟨records, hrecs w⟩, hbody, fun hcf hlevels o ho => ?_⟩
  simp only [VCResult.liftCounterexample, extractedOutcome, hpend] at ho
  split at ho <;> cases ho
  · exact validOutcomeT_empty ..
  · rw [composeRuntimeBackLinksRanOut_fst]
    refine composeRuntimeBackLinks_sound_levelsT π _ _ _ _ hlevels _ ?_
    rw [VCResult.target, hlab, hmd]
    exact Program.unitBodyOf_of_contractFree hcf _ ▸ hvalid

/-- **End-to-end soundness of a lifted counterexample.**

    Under the premises `LiftPremises` (a run of `phases` on `p` with output program `pk` and
    carriers `links`, a function of the share they are built under, a well-formed factory
    without Boolean constructors, and a result pending
    with the solver's `valuation` for an obligation and link the linked extraction produced
    from `pk`, adequate for that obligation and well-scoped, the result's own obligation being
    that one without some of its definitions), and with the procedure names of `pk` unique
    (`Program.ProcNamesUnique`):

    * for every share `w`, the carriers `links w` are those of a chained list of successful
      runs of `phases` from `p` to `pk` (`RunRecords`);
    * the lift starts at the procedure of `pk` the link names (`ExtractBackLink.procName`),
      whose body is the link's entry, and
    * when moreover `pk` is contract-free (as every obligation program is) and the levels of
      the run under `w` are valid at their units (`LevelsOK`, which holds outright when every
      link is valid at every pair), the outcome the lift reconstructs is valid for the target as
      rewritten along the pipeline, at the unit the first level lifts at.

    A result the default back end discharges is pending with the extracted obligation, and its
    own obligation is that one without its unused generated definitions (`obligationsOf`) and
    the definitions it does not read (`ProofObligation.withoutDefinitions`), so
    `DefinitionsRemoved` holds (`definitionsRemoved_discharged`); with irrelevant-axiom
    removal on it also lacks some axioms, and is not covered. -/
theorem verify_counterexample_sound
    (p : Program) (phases : List PipelinePhase) (pk : Program)
    (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (h : LiftPremises p phases pk links factory result valuation link)
    (huniq : pk.ProcNamesUnique) :
    (∃ records, RunRecords p phases pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        LevelsOK π (pk.unitBodyOf link.procName) (links w)
          (runtimeUnits result.target (some link.procName) (links w)) →
        ∀ o, (result.liftCounterexample factory π (links w) pk).reconstruction =
            .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) := by
  obtain ⟨hrecs, hbody, hv⟩ := verify_counterexample_sound_levelsT _ _ _ _ w _ π _ _ _ h huniq
  exact ⟨hrecs, hbody, fun hcf hl => hv hcf (levelsOKT_of_levelsOK _ _ _ _ _ hl)⟩

end -- public section

end Core
