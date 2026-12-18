/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness

/-! # Assignments write variables of ground types

In a statement or list whose right-hand sides are typed and whose nondeterministic values have
ground types under a name selection `N`, every assignment writes a variable of a ground type
(`NondetElimPhase.nondetGround_all`, `NondetElimPhase.nondetGround_all_block`).

Key definition: `NondetElimPhase.GroundTy`.
Key theorems: `NondetElimPhase.nondetGround_all`, `NondetElimPhase.nondetGround_all_block`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.NondetElimPhase

open Core Imperative Lambda

/-- The ground types of `Statements.WellTyped`. -/
abbrev GroundTy : Expression.Ty → Prop :=
  fun ty => ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround

mutual
/-- In a statement with typed right-hand sides whose nondeterministic values have ground types,
    every assignment writes a variable of a ground type. -/
theorem nondetGround_all (N : Expression.Ident → Prop) :
    ∀ (s : Statement) (Γ : VarTyping Expression), Stmt.rhsTyped Expression.Typed Γ s →
      Stmt.nondetGround GroundTy N Γ s → Stmt.nondetGround GroundTy (fun _ => True) Γ s
  | .cmd (.cmd (.init _ _ (.det _) _)), _, hr, _ =>
    ⟨fun _ => trivial, fun _ => hr.imp fun _ ⟨h₁, h₂, _⟩ => ⟨h₁, h₂⟩⟩
  | .cmd (.cmd (.init _ _ .nondet _)), _, _, hn => ⟨fun _ => trivial, fun _ => hn.2 (hn.1 trivial)⟩
  | .cmd (.cmd (.set _ (.det _) _)), _, hr, _ =>
    ⟨fun _ _ _ => trivial, fun x hx _ => (hr x hx).imp fun _ ⟨hT, τ, h₁, h₂, _⟩ => ⟨hT, τ, h₁, h₂⟩⟩
  | .cmd (.cmd (.set _ .nondet _)), _, _, hn =>
    ⟨fun _ _ _ => trivial, fun x hx _ => hn.2 x hx (hn.1 trivial x hx)⟩
  | .cmd (.cmd (.assert ..)), _, _, _ | .cmd (.cmd (.check ..)), _, _, _
  | .cmd (.cmd (.assume ..)), _, _, _ | .cmd (.cmd (.cover ..)), _, _, _ | .cmd (.call ..), _, _, _
  | .exit _ _, _, _, _ => trivial
  | .block _ bss _, Γ, hr, hn => nondetGround_all_block N bss Γ hr hn
  | .ite _ tss ess _, Γ, hr, hn =>
    ⟨nondetGround_all_block N tss Γ hr.2.1 hn.1, nondetGround_all_block N ess Γ hr.2.2 hn.2⟩
  | .loop _ _ _ body _, Γ, hr, hn => nondetGround_all_block N body Γ hr hn

/-- In a list with typed right-hand sides whose nondeterministic values have ground types,
    every assignment writes a variable of a ground type. -/
theorem nondetGround_all_block (N : Expression.Ident → Prop) :
    ∀ (ss : List Statement) (Γ : VarTyping Expression), Block.rhsTyped Expression.Typed Γ ss →
      Block.nondetGround GroundTy N Γ ss → Block.nondetGround GroundTy (fun _ => True) Γ ss
  | [], _, _, _ => trivial
  | s :: rest, Γ, hr, hn =>
    ⟨nondetGround_all N s Γ hr.1 hn.1, nondetGround_all_block N rest _ hr.2 hn.2⟩
end

end Core.Specification.Analysis.WPPipeline.NondetElimPhase

end -- public section
