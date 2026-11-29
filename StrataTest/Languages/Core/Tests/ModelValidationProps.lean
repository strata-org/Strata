/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Verifier
import Plausible

/-!
# Model Validation Properties (soundness of the VC check's verdict)

The VC check decides whether a solver model satisfies an obligation's path condition and
goal, and adjusts the solver result by its verdict (`applyVCVerdict`). Its unsafe failure is a
wrong `genuine` or a fabricated `.sat`: the verifier would then report a model as a confirmed
witness without having validated it.

The file states two properties of `applyVCVerdict` (`P2`, `P3`), checks each exhaustively
on small sample domains (`#guard`), and proves each for all inputs:
* `p2_no_fabricated_sat`: no `.sat` produced without a `genuine` verdict;
* `p3_promote_iff_genuine`: candidate promotion exactly for `genuine`.

The `#print axioms` checks pin each proof's axioms to Lean's standard ones.
-/

namespace Core.ModelValidationProps
open Core Lambda
open Imperative (CEValidationVerdict)
open Plausible

/-- Boolean `.sat?` test on a result. -/
def isSat (r : Imperative.SMT.Result Expression.Ident) : Bool :=
  match r with | .sat _ => true | _ => false

/-- **P2 — no fabricated `.sat`.**
    A non-`genuine` verdict never turns a result that is not already `.sat` into
    `.sat`. (Combined with P3, the only way to reach `.sat` is genuine, or an
    input that was already `.sat`.) -/
def P2 (v : CEValidationVerdict String) (r : Imperative.SMT.Result Expression.Ident) : Prop :=
  v ≠ .genuine → (isSat (applyVCVerdict v r) → isSat r)

/-- **P3 — candidate promotion happens only for `genuine`.**
    A candidate `.unknown (some m)` is promoted to `.sat m` iff the verdict is
    `genuine`. -/
def P3 (v : CEValidationVerdict String) (m : Imperative.SMT.Model Expression.Ident) : Prop :=
  (applyVCVerdict v (.unknown (some m)) = .sat m) ↔ v = .genuine

/-- Sample verdicts, one per constructor (the properties do not depend on the
    `cantValidate` reason). -/
private def verdictSamples : List (CEValidationVerdict String) :=
  [.genuine, .spurious, .cantValidate "x"]

/-! ## Exhaustive checks on sample domains

Each property has a Boolean mirror, evaluated by `#guard` on every combination of the
sample values. -/

/-- Sample solver results, one per constructor shape. -/
private def resultSamples : List (Imperative.SMT.Result Expression.Ident) :=
  [.sat [], .unsat, .unknown none, .unknown (some []), .err "e"]

/-- Whether a verdict is `genuine`. -/
private def isGenuine : CEValidationVerdict String → Bool
  | .genuine => true | _ => false

/-- Boolean mirror of P2: non-genuine verdict never fabricates `.sat`. -/
private def p2Bool (v : CEValidationVerdict String) (r : Imperative.SMT.Result Expression.Ident) :
    Bool :=
  if isGenuine v then true
  else if isSat (applyVCVerdict v r) then isSat r else true

/-- Boolean mirror of P3: candidate `.unknown (some m)` promoted iff genuine. -/
private def p3Bool (v : CEValidationVerdict String) (m : Imperative.SMT.Model Expression.Ident) :
    Bool :=
  isSat (applyVCVerdict v (.unknown (some m))) == isGenuine v

-- Every combination of sample values satisfies the mirror.
#guard (verdictSamples.all fun v => resultSamples.all fun r => p2Bool v r)
#guard (verdictSamples.all fun v => p3Bool v ([] : Imperative.SMT.Model Expression.Ident))

/-! ## Proofs -/

/-- Adjusting any result by a verdict other than `genuine` yields `.sat` only if the
    result was already `.sat` (`P2`). -/
theorem p2_no_fabricated_sat
    (v : CEValidationVerdict String) (r : Imperative.SMT.Result Expression.Ident) : P2 v r := by
  intro hne hsat
  cases v <;> cases r <;> simp_all [applyVCVerdict, isSat]

/-- Adjusting a candidate `.unknown (some m)` by a verdict yields `.sat m` exactly when
    the verdict is `genuine` (`P3`). -/
theorem p3_promote_iff_genuine
    (v : CEValidationVerdict String) (m : Imperative.SMT.Model Expression.Ident) : P3 v m := by
  cases v <;> simp [P3, applyVCVerdict]

/-! ## Axioms

Each proof depends only on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); in particular on no `sorryAx`. -/

/--
info: 'Core.ModelValidationProps.p2_no_fabricated_sat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms p2_no_fabricated_sat

/--
info: 'Core.ModelValidationProps.p3_promote_iff_genuine' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms p3_promote_iff_genuine

end Core.ModelValidationProps
