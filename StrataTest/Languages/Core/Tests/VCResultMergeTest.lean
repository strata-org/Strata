/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core

meta section

/-!
# Reconstruction kept by `VCResult.merge`

Merging two results for one property keeps the first result's reconstruction, with its lift
phase log, when the property it gates (`gatedProperty`: satisfiability for a cover, validity
otherwise) is sat on the first result, and the second result's when neither has a model there. The
first result below is sat on its satisfiability and unsat on its
validity, and carries a finished reconstruction and no phase log; the second carries a pending
reconstruction and a phase log of one record.
-/

namespace Strata.VCResultMergeTest
open _root_.Core

/-- A result for a property of kind `property` with outcome `(sat, unsat)` and a finished
    reconstruction. -/
def satOnlyResult (property : Imperative.PropertyType) : VCResult :=
  { obligation := { label := "p", property, assumptions := [],
                    obligation := Imperative.HasBool.tt, metadata := .empty }
    outcome := .ok { satisfiabilityProperty := .sat [], validityProperty := .unsat }
    reconstruction := .reconstructed .empty }

/-- A result with outcome `(unsat, unsat)`, a pending reconstruction and a phase log of one
    record. -/
def pendingResult (property : Imperative.PropertyType) : VCResult :=
  { obligation := { label := "p", property, assumptions := [],
                    obligation := Imperative.HasBool.tt, metadata := .empty }
    outcome := .ok { satisfiabilityProperty := .unsat, validityProperty := .unsat }
    liftPhaseLog := [{ index := 0, unavailable := none, inSlices := 0, inClaimFuel := none,
                       outSlices := 0, outClaimFuel := none }] }

/-- The reconstruction state of a result. -/
def reconstructionState (r : VCResult) : String :=
  match r.reconstruction with
  | .pending _ => "pending"
  | .reconstructed _ => "reconstructed"

/-! A cover gates satisfiability, which is sat on the first result: its reconstruction is
kept. -/
#guard reconstructionState ((satOnlyResult .cover).merge (pendingResult .cover)) ==
  "reconstructed"
#guard ((satOnlyResult .cover).merge (pendingResult .cover)).liftPhaseLog.length == 0

/-! An assertion gates validity, which is unsat on the first result: the second result's
reconstruction is kept. -/
#guard reconstructionState ((satOnlyResult .assert).merge (pendingResult .assert)) == "pending"
#guard ((satOnlyResult .assert).merge (pendingResult .assert)).liftPhaseLog.length == 1

/-- A result for an assertion whose satisfiability check is sat and whose validity check is
    `v`. -/
def assertWith (v : SMT.Result) : VCResult :=
  { obligation := { label := "p", property := .assert, assumptions := [],
                    obligation := Imperative.HasBool.tt, metadata := .empty }
    outcome := .ok { satisfiabilityProperty := .sat [], validityProperty := v } }

/-- Whether a result's validity check is a solver error. -/
def validityIsErr (r : VCResult) : Bool :=
  match r.outcome with
  | .ok o => (o.validityProperty matches .err _)
  | .error _ => false

/-! A solver error on one path is kept by the merge whichever path is reported: merging a
validity check `unknown` with a model, or `sat`, with an error gives the error
(`SMT.Result.merge`: an error dominates). -/
#guard validityIsErr ((assertWith (.unknown (some []))).merge (assertWith (.err "boom")))
#guard validityIsErr ((assertWith (.err "boom")).merge (assertWith (.unknown (some []))))
#guard validityIsErr ((assertWith (.sat [])).merge (assertWith (.err "boom")))

end Strata.VCResultMergeTest

end
