/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.InitsNotReachableProps

/-! # Axiom audit of the same-local reachability check's proofs

`initsNotReachableSound_holds` (when `initsNotReachableB` accepts, no reachable declarer of a
local reaches another declarer of it) and `initsNotReachableCorrect_holds` (the type checker's
hypothesis `InitsNotReachableCorrect`) use only Lean's standard axioms. -/

/-- info: 'Core.Procedure.initsNotReachableSound_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Procedure.initsNotReachableSound_holds

/-- info: 'Core.Procedure.initsNotReachableCorrect_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Procedure.initsNotReachableCorrect_holds
