/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.ValuationToRunProducer
import all Strata.Languages.Core.Counterexample.ValuationToRunProducer
import all Strata.Languages.Core.Counterexample.ValuationToRun
import Strata.Languages.Core.Counterexample.ModelToValuationProps

/-! # The fuel `resolveCexValuationFuelW` returns

`resolveCexValuationFuelW` returns a fuel only when the bounded check at that fuel finds the
valuation violating the obligation, so the bounded counterexample the lift builds is valid
(`cexValuationValid_of_lift`). `modelBindsReplayAdequateB` decides `ModelBindsReplayAdequate`
(`modelBindsReplayAdequateB_iff`). `ExtractBackLink.liftCexValuationW_eq` and
`reconstructAssertionFromCexValuationW_eq` unfold the metered lift and producer to the outcome
they compute from their work steps.
-/

namespace Core

open Imperative

public section

/-- `resolveCexValuationFuelW`, from any number of work steps, returns a fuel only when it is the
    cap and the bounded check of the obligation under the valuation at the cap reports
    `.genuine`. -/
private theorem resolveCexValuationFuelW_eq_some
    {factory : @Lambda.Factory CoreLParams}
    {obligation : ProofObligation Expression} {valuation : RStore Expression}
    {cap n work : Nat} {b : Bool}
    (h : (resolveCexValuationFuelW factory obligation valuation cap b work).1 = some n) :
    n = cap ∧ Imperative.valuationObligationCheck' (P := Expression)
      (.runtime (evalBounded cap)) factory valuation obligation
      (isValidityCheck := b) = .genuine := by
  unfold resolveCexValuationFuelW at h
  split at h
  · rename_i hc
    cases h
    exact ⟨rfl, (countedObligationCheck_some hc).symm⟩
  all_goals cases h

/-- The bounded counterexample the lift builds from a solver valuation and verdict, with the fuel
    `resolveCexValuationFuelW` resolves from any number `work` of work steps, satisfies
    `CexValuationValid`: its fuel, when present, is one at which the bounded check finds the
    valuation violating the obligation (or, for a cover, satisfying it). -/
theorem cexValuationValid_of_lift (factory : @Lambda.Factory CoreLParams)
    (obligation : ProofObligation Expression) (valuation : RStore Expression)
    (verdict : Imperative.CEValidationVerdict String) (cap work : Nat) :
    CexValuationValid factory obligation
      { valuation := valuation,
        fuel := match verdict with
          | .genuine => (resolveCexValuationFuelW factory obligation valuation cap
              (obligation.property != .cover) work).1
          | _ => none } := by
  simp only [CexValuationValid]
  split
  · rename_i fuel hfuel
    split at hfuel
    · obtain ⟨rfl, hcheck⟩ := resolveCexValuationFuelW_eq_some hfuel
      cases hprop : obligation.property <;> rw [hprop] at hcheck <;> exact hcheck
    · cases hfuel
  · trivial

/-- `modelBindsReplayAdequateB` decides `ModelBindsReplayAdequate`: it holds exactly when every
    free variable of the goal is bound by the valuation. -/
theorem modelBindsReplayAdequateB_iff (obligation : ProofObligation Expression)
    (store : RStore Expression) :
    modelBindsReplayAdequateB obligation store = true ↔
      ModelBindsReplayAdequate obligation store := by
  simp [modelBindsReplayAdequateB, ModelBindsReplayAdequate, Option.isSome_iff_ne_none]

/-! ### The producer metered from the work budget -/

/-- The outcome of the fuel-carrying lift metered from `work` steps
    (`ExtractBackLink.liftCexValuationW`): the claim at `f + fb` without replay when the
    obligation program has good shape and the counterexample a fuel; otherwise the claim of the
    replay from `work` steps, or the top of the entry statements as an unconfirmed slice, with
    the reason of the assumption the replay stops at (`replayCandidateStop`) or of the work it
    leaves. -/
theorem ObligationExtraction.ExtractBackLink.liftCexValuationW_eq
    (link : ObligationExtraction.ExtractBackLink) (env : IEnv Expression)
    (oracle : List Expression.Expr) (predictedFuel : Option Nat) (π : String → Option Procedure)
    (target : AssertId Expression) (cexFuel : Option Nat) (defaultFuel work : Nat) :
    (link.liftCexValuationW env oracle predictedFuel π target cexFuel defaultFuel work).1 =
      match predictedFuel, cexFuel with
      | some f, some fb =>
        ⟨[], .confirmed { cfg := .stmts link.entryStatements env, oracle } (f + fb)⟩
      | _, _ =>
        match replayCandidate π target (fun _ _ _ => none)
            { cfg := .stmts link.entryStatements env, oracle := oracle } defaultFuel work with
        | (some top, _) => ⟨[], .confirmed top.1 top.2⟩
        | (none, w) =>
          ⟨[{ cfg := .stmts link.entryStatements env, oracle }], .unconfirmed (.ofStop
            (replayCandidateStop π target (fun _ _ _ => none)
              { cfg := .stmts link.entryStatements env, oracle := oracle } defaultFuel work).2
            w)⟩ := by
  unfold ObligationExtraction.ExtractBackLink.liftCexValuationW
  dsimp only
  rw [← replayCandidateStop_fst]
  generalize replayCandidateStop π target (fun _ _ _ => none)
    { cfg := .stmts link.entryStatements env, oracle := oracle } defaultFuel work = p
  obtain ⟨⟨_ | _, _⟩, _⟩ := p <;> cases predictedFuel <;> cases cexFuel <;> rfl

/-- The outcome of the producer metered from `work` steps
    (`reconstructAssertionFromCexValuationW`): the empty outcome when the valuation gives no
    environment, and otherwise the outcome of the fuel-carrying lift
    (`ExtractBackLink.liftCexValuationW`) from that environment and oracle and `work` steps. -/
theorem reconstructAssertionFromCexValuationW_eq
    (factory : @Lambda.Factory CoreLParams) (unit : PassiveUnit)
    (obligation : ProofObligation Expression) (link : ObligationExtraction.ExtractBackLink)
    (π : String → Option Procedure) (defaultFuel : Nat) (cex : CexValuation) (work : Nat) :
    (reconstructAssertionFromCexValuationW factory unit obligation link π defaultFuel cex
        work).1 =
      match valuationToEnv factory unit obligation link cex.valuation with
      | .error _ => .empty
      | .ok (env, oracle) =>
        (link.liftCexValuationW env oracle
          (checkObligationProgram (unit.inputs.map (·.1)) link.entryStatements) π
          { label := obligation.label, md := obligation.metadata } cex.fuel defaultFuel
          work).1 := by
  unfold reconstructAssertionFromCexValuationW
  cases valuationToEnv factory unit obligation link cex.valuation <;> rfl

end -- public section

end Core
