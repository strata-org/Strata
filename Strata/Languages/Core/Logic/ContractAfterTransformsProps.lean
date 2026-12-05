/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.ContractAfterTransforms
public import Strata.Languages.Core.Logic.HoareWPProps
import all Strata.Languages.Core.Logic.ContractAfterTransforms

/-! # The contract after the transforms, from the weakest precondition

When `accepts` holds of a program, a procedure and the procedure's parts, the procedure meets
its contract after the transforms (`ContractAfterTransforms`) if the weakest precondition of its
body for its postconditions follows from the contract's hypotheses, taken one at a time
(`contractAfterTransforms_of_wp`). This is `contractTriple_of_wp` (`HoareWPProps`) with its
decidable hypotheses read off `accepts`.

Key theorems: `contractAfterTransforms_of_wp`.
-/

public section

namespace Core.Logic.HoareWP

open Core Core.Logic.Hoare Imperative

/-- **The contract after the transforms, from the weakest precondition of the transformed
    body.** When `accepts` holds of the transformed program `p`, its procedure `proc` and the
    procedure's parts, the condition to prove is stated over those parts: its inputs `ins` and
    outputs `outs` hold values of their types, its preconditions `pres` hold, and the weakest
    precondition of its body `bss` for its postconditions `posts` follows. -/
theorem contractAfterTransforms_of_wp {pgm : StrataDDM.Program} {procName : String}
    {p : Core.Program} {proc : Procedure} {bss : Statements} {opq : Bool}
    {ins outs : List (Expression.Ident × Lambda.LMonoTy)} {pres posts : List Expression.Expr}
    (h : accepts pgm procName p proc bss opq ins outs pres posts = Bool.true)
    (hvc : ∀ ρ : Imperative.Env Expression,
      ρ.factory.factory = p.factoryBeforeProcedure procName →
      Imperative.WellFormedStore ρ.store ρ.factory →
      List.impAll (typedFacts ins ρ) (List.impAll (typedFacts outs ρ)
        (Procedure.oldInoutAsPredicate proc ρ →
          Core.Specification.AxiomsBeforeProcedureDecl procName p ρ →
          List.impAll (checkFacts pres ρ) (wpBlock bss (checksHold posts) ρ)))) :
    ContractAfterTransforms pgm procName := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hfind⟩, hmono⟩, hbody⟩, htyped⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hok⟩, hdisj⟩ := h
  exact ⟨p, hp, fun params =>
    contractTriple_of_wp p params procName hfind hmono hbody htyped hok hdisj hvc⟩

end Core.Logic.HoareWP

end -- public section
