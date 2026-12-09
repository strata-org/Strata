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
* `LiftPremises.of_obligation` — the premises for a result pending with its own obligation.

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
    (links : List RuntimeBackLink) (factory : @Lambda.Factory CoreLParams) (result : VCResult)
    (valuation : RStore Expression) (link : ObligationExtraction.ExtractBackLink) : Prop where
  /-- A run of `phases` on `p` succeeds with output program `pk` and carriers `links`. -/
  run : ∃ s0 ctx pfx w st w',
    runTransformsWithBackLinks p phases s0 ctx pfx w = .ok (pk, st, links) w'
  /-- The factory is well-formed. -/
  factoryWF : Lambda.FactoryWF factory
  /-- No constructor of the factory produces a Boolean. -/
  constrsNotBool : Lambda.Factory.ConstrsNotBool factory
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
    {links : List RuntimeBackLink} {factory : @Lambda.Factory CoreLParams} {result : VCResult}
    {valuation : RStore Expression} {link : ObligationExtraction.ExtractBackLink}
    (hrun : ∃ s0 ctx pfx w st w',
      runTransformsWithBackLinks p phases s0 ctx pfx w = .ok (pk, st, links) w')
    (hWF : Lambda.FactoryWF factory) (hCB : Lambda.Factory.ConstrsNotBool factory)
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
    `composeRuntimeBackLinksNoLink`, which `VCResult.liftCounterexample` reads, is the outcome
    `composeRuntimeBackLinks` gives: both fold `composeRuntimeBackLinks.step`, and the first carries
    the phase alongside. -/
private theorem composeRuntimeBackLinksNoLink_fst (target : Target)
    (π : String → Option Procedure) (links : List RuntimeBackLink)
    (initial : BackLinkOutcome Expression Command) (procName : Option String) :
    (composeRuntimeBackLinksNoLink target π links initial procName).1 =
      composeRuntimeBackLinks target π links initial procName := by
  unfold composeRuntimeBackLinksNoLink composeRuntimeBackLinks
  change (List.foldl (α := (_ × Target × _) × Option String) _ _ _).1.1 =
    (List.foldl _ (((initial, target, procName), (none : Option String)).1) _).1
  generalize ((initial, target, procName), (none : Option String)) = A
  induction links.reverse generalizing A with
  | nil => rfl
  | cons _ _ ih => obtain ⟨_, _⟩ := A; exact ih _

/-- **End-to-end soundness from per-level validity for the lifted target.**  As
    `verify_counterexample_sound`, with every level of the run valid for the target it lifts
    (`LevelsOKT`) in place of validity for every target (`LevelsOK`, which implies it:
    `levelsOKT_of_levelsOK`). -/
theorem verify_counterexample_sound_levelsT
    (p : Program) (phases : List PipelinePhase) (pk : Program) (links : List RuntimeBackLink)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (h : LiftPremises p phases pk links factory result valuation link) :
    (∃ records, RunRecords p phases pk links records) ∧
    ∃ n, pk.procNameOfBody? link.entryStatements = some n ∧
      ((pk.decls.filter (Decl.isProcNamed n)).length ≤ 1 →
        pk.bodyOf n = link.entryStatements ∧
        (pk.ContractFree →
          LevelsOKT π (pk.unitBodyOf n) result.target (some n) links →
          ∀ o, (result.liftCounterexample factory π links pk).reconstruction = .reconstructed o →
            ValidOutcomeOf (genuineFeasibleT π)
              (runtimeState result.target (some n) links).1
              ((runtimeUnits result.target (some n) links).headD (pk.unitBodyOf n))
              o)) := by
  obtain ⟨⟨_, _, _, _, _, _, hrun⟩, hWF, hCB, ⟨_, lob, hpend⟩, ⟨_, hext, hmem, hrm⟩, hmb, hsc⟩ :=
    h
  have hl : result.liftObligation = lob := by simp [VCResult.liftObligation, hpend]
  rw [hl] at hmem hrm hmb hsc
  obtain ⟨hlab, -, -, hmd, -⟩ := hrm
  obtain ⟨n, hn, hvalid⟩ :=
    reconstructAssertionFromCexValuation_valid_bodyOf_of_cex _ _ _ hext _ _ hmem π _ hWF hCB _
      (cexValuationValid_of_lift ..) (fun _ _ => hmb) (fun _ e o _ => hsc e o)
  refine ⟨runTransformsWithBackLinks_records _ _ _ _ _ _ _ _ _ _ hrun, n, hn, fun huniq =>
    ⟨(hvalid huniq).1, fun hcf hlevels o ho => ?_⟩⟩
  simp only [VCResult.liftCounterexample, extractedOutcome, hpend,
    composeRuntimeBackLinksNoLink_fst] at ho
  split at ho <;> cases ho
  · exact validOutcomeT_empty ..
  · rw [hn]
    refine composeRuntimeBackLinks_sound_levelsT π _ _ _ _ hlevels _ ?_
    rw [VCResult.target, hlab, hmd]
    exact Program.unitBodyOf_of_contractFree hcf n ▸ (hvalid huniq).2

/-- **End-to-end soundness of a lifted counterexample.**

    Under the premises `LiftPremises` (a run of `phases` on `p` with output program `pk` and
    carriers `links`, a well-formed factory without Boolean constructors, and a result pending
    with the solver's `valuation` for an obligation and link the linked extraction produced
    from `pk`, adequate for that obligation and well-scoped, the result's own obligation being
    that one without some of its definitions):

    * the carriers are those of a chained list of successful runs of `phases` from `p` to
      `pk` (`RunRecords`);
    * the lift starts at the procedure `n` of `pk` named by the link's entry
      (`procNameOfBody?`); when `pk` declares no other procedure named `n`, the body of
      `n` is that entry, and
    * when moreover `pk` is contract-free (as every obligation program is) and the levels of
      the run are valid at their units (`LevelsOK`, which holds outright when every link is
      valid at every pair), the outcome the lift reconstructs is valid for the target as
      rewritten along the pipeline, at the unit the first level lifts at.

    A result the default back end discharges is pending with the extracted obligation, and its
    own obligation is that one without its unused generated definitions (`obligationsOf`) and
    the definitions it does not read (`ProofObligation.withoutDefinitions`), so
    `DefinitionsRemoved` holds (`definitionsRemoved_discharged`); with irrelevant-axiom
    removal on it also lacks some axioms, and is not covered. -/
theorem verify_counterexample_sound
    (p : Program) (phases : List PipelinePhase) (pk : Program) (links : List RuntimeBackLink)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (h : LiftPremises p phases pk links factory result valuation link) :
    (∃ records, RunRecords p phases pk links records) ∧
    ∃ n, pk.procNameOfBody? link.entryStatements = some n ∧
      ((pk.decls.filter (Decl.isProcNamed n)).length ≤ 1 →
        pk.bodyOf n = link.entryStatements ∧
        (pk.ContractFree →
          LevelsOK π (pk.unitBodyOf n) links (runtimeUnits result.target (some n) links) →
          ∀ o, (result.liftCounterexample factory π links pk).reconstruction = .reconstructed o →
            ValidOutcomeOf (genuineFeasibleT π)
              (runtimeState result.target (some n) links).1
              ((runtimeUnits result.target (some n) links).headD (pk.unitBodyOf n))
              o)) := by
  obtain ⟨hrecs, n, hn, hv⟩ := verify_counterexample_sound_levelsT _ _ _ _ _ π _ _ _ h
  exact ⟨hrecs, n, hn, fun hu => ⟨(hv hu).1, fun hcf hl =>
    (hv hu).2 hcf (levelsOKT_of_levelsOK _ _ _ _ _ hl)⟩⟩

end -- public section

end Core
