/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.ProcedureScopeProps

/-!
## Axioms of the procedure-scope check's properties

Pins the axioms of what `Program.checkProcedureScope` accepts and of its consequence
`CalleesDeclaredBefore` for programs without procedure blocks. Each depends only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

/-- info: 'Core.checkProcedureScope_calls' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.checkProcedureScope_calls

/-- info: 'Core.checkProcedureScope_calleesDeclaredBefore' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.checkProcedureScope_calleesDeclaredBefore
