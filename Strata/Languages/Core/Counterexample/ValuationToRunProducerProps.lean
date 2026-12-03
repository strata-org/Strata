/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.ValuationToRunProducer
import all Strata.Languages.Core.Counterexample.ValuationToRunProducer
import all Strata.Languages.Core.Counterexample.ValuationToRun

/-! # The fuel `resolveCexValuationFuel` returns

`resolveCexValuationFuel` returns a fuel only when the bounded check at that fuel finds the
valuation violating the obligation, so the bounded counterexample the lift builds is valid
(`cexValuationValid_of_lift`). `modelBindsReplayAdequateB` decides `ModelBindsReplayAdequate`
(`modelBindsReplayAdequateB_iff`).
-/

namespace Core

open Imperative

public section

/-- `resolveCexValuationFuel` returns a fuel only when it is the cap and the bounded check of the
    obligation under the valuation at the cap reports `.genuine`. -/
private theorem resolveCexValuationFuel_eq_some {factory : @Lambda.Factory CoreLParams}
    {obligation : ProofObligation Expression} {valuation : RStore Expression}
    {cap n : Nat} {b : Bool}
    (h : resolveCexValuationFuel factory obligation valuation cap b = some n) :
    n = cap ∧ Imperative.valuationObligationCheck' (P := Expression)
      (.runtime (evalBounded cap)) factory valuation obligation
      (isValidityCheck := b) = .genuine := by
  grind [resolveCexValuationFuel]

/-- The bounded counterexample the lift builds from a solver valuation and verdict satisfies
    `CexValuationValid`: its fuel, when present, is one at which the bounded check finds the
    valuation violating the obligation (or, for a cover, satisfying it). -/
theorem cexValuationValid_of_lift (factory : @Lambda.Factory CoreLParams)
    (obligation : ProofObligation Expression) (valuation : RStore Expression)
    (verdict : Imperative.CEValidationVerdict String) (cap : Nat) :
    CexValuationValid factory obligation
      { valuation := valuation,
        fuel := match verdict with
          | .genuine => resolveCexValuationFuel factory obligation valuation cap
              (isValidityCheck := obligation.property != .cover)
          | _ => none } := by
  simp only [CexValuationValid]
  split
  · rename_i fuel hfuel
    split at hfuel
    · obtain ⟨rfl, hcheck⟩ := resolveCexValuationFuel_eq_some hfuel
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

end -- public section

end Core
