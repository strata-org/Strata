/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.StatementSemanticsProps

/-! # Variables a body does not modify

A procedure body keeps every variable of its entry store it does not modify
(`bigStepE_keeps`): this is the frame of a callee body that call elimination relies on, for the
input formals and the `old` snapshots.

Key theorem (in `Core.CallElimTraces`): `bigStepE_keeps`. -/

public section

namespace Core.CallElimTraces

open Core Imperative

/-- **A procedure body keeps what it does not modify.** A run of a structured body from an
    entry store binding `x` to `v`, when the body does not modify `x`, ends in a store binding
    `x` to `v`. -/
theorem bigStepE_keeps {π : String → Option Procedure} {ss : List Statement} {opq : Bool}
    {ρ : Env Expression} {σF : CoreStore} {evs : Trace Expression} {x : CoreIdent}
    {v : Expression.Val} (h : CoreBodyExecE π (.structured ss opq) ρ σF evs)
    (hx : ρ.store x = some v)
    (hm : x ∉ Block.modifiedVars (P := Expression) (C := Command) ss) : σF x = some v := by
  cases h with
  | structured h =>
    exact Config.varKept_star_ofE (fun h => evalCommandE_keeps_of_not_modified π h) h ⟨hx, hm⟩

end Core.CallElimTraces

end
