/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.WP

/-! # Partial correctness of `iter` from cut-point invariants

`wpUntil f cut J post epost a s` says that from `a` the runs of `f` reach, after finitely many
steps, a cut state meeting `J`, or finish meeting `post`, and that every exit meets `epost`.
`wp_iter_of_cuts` turns such facts, from the start and from every cut state meeting `J`, into
`wp` of `iter f`.

Key definitions: `wpUntil`. Key theorems: `wpUntil_eq`, `wp_iter_of_cuts`.
-/

namespace Strata.Semantics.Monadic

public section

universe u

section
variable {σ ε κ α : Type u}

open Lean.Order in
/-- `wp c Q epost s` is monotone in the postcondition `Q`, for the implication order. -/
@[partial_fixpoint_monotone]
theorem monotone_wp_post {γ : Type _} [PartialOrder γ] (c : M σ ε κ α)
    (Q : γ → α → σ → ImplicationOrder) (hQ : monotone Q) (epost : EPost σ ε κ) (s : σ) :
    @monotone _ _ _ ImplicationOrder.instOrder (fun x => wp c (Q x) epost s) :=
  fun x y hxy => wp_mono (fun a s' => monotone_apply s' _ (monotone_apply a Q hQ) x y hxy)
    (fun _ _ h => h) id s

end

/-- From `a`, the runs of `f` reach a cut state meeting `J`, or finish meeting `post`, after
    finitely many steps; every exit meets `epost`. -/
@[expose] def wpUntil {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) (cut : α → Prop)
    (J : α → σ → Prop) (post : β → σ → Prop) (epost : EPost σ ε κ) (a : α) (s : σ) : Prop :=
  wp (f a) (fun r s' => match r with
    | .inl a' => (cut a' ∧ J a' s') ∨ (¬ cut a' ∧ wpUntil f cut J post epost a' s')
    | .inr b => post b s') epost s
inductive_fixpoint

section
variable {σ ε κ α β : Type u}

/-- One step of `wpUntil`: `wp` of the step from `a`, where a continuation at a cut state must
    meet `J` and a continuation at any other state must meet `wpUntil` again. -/
theorem wpUntil_eq (f : α → M σ ε κ (α ⊕ β)) (cut : α → Prop) (J : α → σ → Prop)
    (post : β → σ → Prop) (epost : EPost σ ε κ) (a : α) (s : σ) :
    wpUntil f cut J post epost a s = wp (f a) (fun r s' => match r with
      | .inl a' => (cut a' ∧ J a' s') ∨ (¬ cut a' ∧ wpUntil f cut J post epost a' s')
      | .inr b => post b s') epost s := wpUntil.eq_1 ..

/-- Partial correctness of `iter` from cut-point invariants: when divergence is allowed, every
    cut state meeting `J` satisfies `wpUntil`, and the start satisfies `wpUntil`, then `iter f`
    from the start meets `post` on return and `epost` on every exit. -/
theorem wp_iter_of_cuts (f : α → M σ ε κ (α ⊕ β)) (cut : α → Prop) (J : α → σ → Prop)
    (post : β → σ → Prop) (epost : EPost σ ε κ) (hdv : epost.2 ⟨⟩)
    (hcut : ∀ a s, cut a → J a s → wpUntil f cut J post epost a s)
    (a₀ : α) (s₀ : σ) (h₀ : wpUntil f cut J post epost a₀ s₀) :
    wp (iter f a₀) post epost s₀ := by
  refine (wp_iter_iff_wpPartial f post epost hdv a₀ s₀).2 <|
    wpPartial.coinduct f post epost (fun a s => wpUntil f cut J post epost a s) ?_ a₀ s₀ h₀
  intro a s h
  rw [wpUntil_eq, wp_step_eq] at h
  rcases hf : f a s with _ | ⟨_ | (a' | _), s'⟩ <;> rw [hf] at h
  · exact h
  · exact h
  · exact h.elim (fun hc => hcut a' s' hc.1 hc.2) And.right
  · exact h

end

end -- public section

end Strata.Semantics.Monadic
