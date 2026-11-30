/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.IterCut
public import Strata.DL.Semantics.Monadic.VCGen.PartialCut

/-! # Transferring `wpUntil` along a simulation

A VC-closing tactic sometimes faces a cut obligation from a configuration the generator cannot
step, which behaves like a simpler configuration. `wpUntil_of_rel` transfers `wpUntil` from the
simpler configuration `a` to every configuration `a'` with `Rel a' a`, when each related pair
either steps alike up to `Rel` (`StepRel`) or transfers `wpUntil` directly, cut tests agree on
related configurations, and invariants transfer.

The same simulation transfers the run of `iter` (`iter_eq_of_rel`), and partial correctness of
the run up to the next cut, read by `untilPost` (`wp_iterUntil_of_rel`, and `wp_stepUntil_of_rel`
from a cut).

Key definitions: `StepRel`. Key theorems: `wpUntil_of_rel`, `iter_eq_of_rel`,
`wp_iterUntil_of_rel`, `wp_stepUntil_of_rel`.
-/

namespace Strata.Semantics.Monadic

public section

universe u

section
variable {σ ε κ α β : Type u}

/-- Two outcomes of one step agree up to the relation `Rel` on continuing configurations. -/
@[expose] def StepRel (Rel : α → α → Prop) :
    Option (Except (Exit ε κ) (α ⊕ β) × σ) → Option (Except (Exit ε κ) (α ⊕ β) × σ) → Prop
  | none, none => True
  | some (.error e', s'), some (.error e, s) => e' = e ∧ s' = s
  | some (.ok (.inl a'), s'), some (.ok (.inl a), s) => Rel a' a ∧ s' = s
  | some (.ok (.inr b'), s'), some (.ok (.inr b), s) => b' = b ∧ s' = s
  | _, _ => False

/-- **Transfer of `wpUntil` along a simulation.** When every pair related by `Rel` either steps
    alike up to `Rel` or transfers `wpUntil` directly, cut tests agree on related
    configurations and invariants transfer, `wpUntil` from `a` gives `wpUntil` from every `a'`
    related to it. -/
theorem wpUntil_of_rel (f : α → M σ ε κ (α ⊕ β)) (cut : α → Prop) (J : α → σ → Prop)
    (post : β → σ → Prop) (E : EPost σ ε κ) (Rel : α → α → Prop)
    (hcut : ∀ a' a, Rel a' a → (cut a' ↔ cut a))
    (hJ : ∀ a' a s, Rel a' a → J a s → J a' s)
    (hstep : ∀ a' a, Rel a' a → (∀ s, StepRel Rel (f a' s) (f a s)) ∨
      (∀ s, wpUntil f cut J post E a s → wpUntil f cut J post E a' s))
    {a : α} {s : σ} (h : wpUntil f cut J post E a s) :
    ∀ a', Rel a' a → wpUntil f cut J post E a' s := by
  suffices H : ∀ a s, wpUntil f cut J post E a s →
      wpUntil f cut J post E a s ∧ ∀ a', Rel a' a → wpUntil f cut J post E a' s from
    (H a s h).2
  refine wpUntil.induct f cut J post E _ fun a s ih => ?_
  have hw : wpUntil f cut J post E a s := by
    rw [wpUntil_eq]
    unfold wp
    rcases hf : f a s with _ | ⟨_ | (a₁ | b), s₁⟩ <;> rw [hf] at ih
    · exact ih
    · exact ih
    · exact ih.imp id fun h => ⟨h.1, h.2.1⟩
    · exact ih
  refine ⟨hw, fun a' hr => ?_⟩
  rcases hstep a' a hr with hl | hj
  · rw [wpUntil_eq]
    unfold wp
    have hs := hl s
    rcases hf' : f a' s with _ | ⟨_ | (a₁' | b'), s₁'⟩ <;>
      rcases hf : f a s with _ | ⟨_ | (a₁ | b), s₁⟩ <;> rw [hf', hf] at hs <;>
      simp only [StepRel] at hs <;> rw [hf] at ih
    · exact ih
    · obtain ⟨rfl, rfl⟩ := hs; exact ih
    · obtain ⟨hr₁, rfl⟩ := hs
      rcases ih with ⟨hc, hj⟩ | ⟨hc, hp⟩
      · exact .inl ⟨(hcut _ _ hr₁).2 hc, hJ _ _ _ hr₁ hj⟩
      · exact .inr ⟨fun h => hc ((hcut _ _ hr₁).1 h), hp.2 _ hr₁⟩
    · obtain ⟨rfl, rfl⟩ := hs; exact ih
  · exact hj s hw

/-- **Transfer of the run of `iter` along a simulation.** When every pair related by `Rel` either
    steps alike up to `Rel` or has equal runs, related configurations have equal runs. -/
theorem iter_eq_of_rel (f : α → M σ ε κ (α ⊕ β)) (Rel : α → α → Prop)
    (hstep : ∀ a' a, Rel a' a → (∀ s, StepRel Rel (f a' s) (f a s)) ∨
      (∀ s, iter f a' s = iter f a s))
    {a' a : α} (hr : Rel a' a) (s : σ) : iter f a' s = iter f a s := by
  have fwd : ∀ n a' a s r, Rel a' a → iterFuel f n a' s = some r → iter f a s = some r := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h; cases h
    | succ n ih =>
      intro a' a s r hr h
      rcases hstep a' a hr with hl | hj
      · have hs := hl s
        rw [iterFuel_succ] at h
        rw [iter_unfold]
        rcases hf' : f a' s with _ | ⟨_ | (a₁' | b'), s₁'⟩ <;>
          rcases hf : f a s with _ | ⟨_ | (a₁ | b), s₁⟩ <;> rw [hf', hf] at hs <;>
          simp only [StepRel] at hs <;> rw [hf'] at h
        · cases h
        · obtain ⟨rfl, rfl⟩ := hs; exact h
        · obtain ⟨hr₁, rfl⟩ := hs; exact ih a₁' a₁ s₁' r hr₁ h
        · obtain ⟨rfl, rfl⟩ := hs; exact h
      · rw [← hj s]
        exact (iter_eq_some_iff f a' s r).2 ⟨n + 1, h⟩
  have bwd : ∀ n a' a s r, Rel a' a → iterFuel f n a s = some r → iter f a' s = some r := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h; cases h
    | succ n ih =>
      intro a' a s r hr h
      rcases hstep a' a hr with hl | hj
      · have hs := hl s
        rw [iterFuel_succ] at h
        rw [iter_unfold]
        rcases hf' : f a' s with _ | ⟨_ | (a₁' | b'), s₁'⟩ <;>
          rcases hf : f a s with _ | ⟨_ | (a₁ | b), s₁⟩ <;> rw [hf', hf] at hs <;>
          simp only [StepRel] at hs <;> rw [hf] at h
        · cases h
        · obtain ⟨rfl, rfl⟩ := hs; exact h
        · obtain ⟨hr₁, rfl⟩ := hs; exact ih a₁' a₁ s₁' r hr₁ h
        · obtain ⟨rfl, rfl⟩ := hs; exact h
      · rw [hj s]
        exact (iter_eq_some_iff f a s r).2 ⟨n + 1, h⟩
  rcases h' : iter f a' s with _ | r
  · rcases h : iter f a s with _ | r
    · rfl
    · obtain ⟨n, hn⟩ := (iter_eq_some_iff f a s r).1 h
      rw [bwd n a' a s r hr hn] at h'
      cases h'
  · obtain ⟨n, hn⟩ := (iter_eq_some_iff f a' s r).1 h'
    exact (fwd n a' a s r hr hn).symm

/-- **Transfer of the run up to the next cut along a simulation, partial correctness.** When cut
    tests agree on related configurations, invariants transfer, related configurations have equal
    runs of `iter`, and every related pair whose configurations are not cuts either steps alike up
    to `Rel` or has equal runs up to the next cut, `untilPost` of the run from `a` gives it of the
    run from every `a'` related to it; divergence must be allowed. -/
theorem wp_iterUntil_of_rel (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (J : α → σ → Prop)
    (post : β → σ → Prop) (E : EPost σ ε κ) (hdv : E.2 ⟨⟩) (Rel : α → α → Prop)
    (hcut : ∀ a' a, Rel a' a → cut a' = cut a)
    (hJ : ∀ a' a s, Rel a' a → J a s → J a' s)
    (hiter : ∀ a' a s, Rel a' a → iter f a' s = iter f a s)
    (hstep : ∀ a' a, Rel a' a → cut a = false → (∀ s, StepRel Rel (f a' s) (f a s)) ∨
      (∀ s, iterUntil f cut a' s = iterUntil f cut a s))
    {a' a : α} (hr : Rel a' a) {s : σ} (h : wp (iterUntil f cut a) (untilPost f J post) E s) :
    wp (iterUntil f cut a') (untilPost f J post) E s := by
  let Rd : Except (Exit ε κ) (α ⊕ β) × σ → Prop := fun r => match r with
    | (.ok x, s') => untilPost f J post x s'
    | (.error e, s') => E.1 e s'
  have L : ∀ n a' a s r, Rel a' a → iterFuel (untilStep f cut) n a' s = some r →
      wp (iterUntil f cut a) (untilPost f J post) E s → Rd r := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h; cases h
    | succ n ih =>
      intro a' a s r hr hn hw
      rw [iterFuel_succ] at hn
      unfold wp at hw
      rw [iterUntil_unfold] at hw
      by_cases hc : cut a' = true
      · have hca : cut a = true := (hcut a' a hr).symm.trans hc
        simp only [untilStep, hc, ↓reduceIte] at hn
        simp only [hca, ↓reduceIte] at hw
        cases hn
        exact fun hs => hJ a' a s hr (hw (by rw [← hiter a' a s hr]; exact hs))
      · have hca : cut a = false := by
          rw [← hcut a' a hr]; simpa using hc
        rw [untilStep_of_not_cut f cut hc] at hn
        simp only [hca, Bool.false_eq_true, ↓reduceIte] at hw
        rcases hstep a' a hr hca with hl | hj
        · have hs := hl s
          rcases hf' : f a' s with _ | ⟨_ | (a₁' | b'), s₁'⟩ <;>
            rcases hf : f a s with _ | ⟨_ | (a₁ | b), s₁⟩ <;> rw [hf', hf] at hs <;>
            simp only [StepRel] at hs <;> rw [hf'] at hn <;> rw [hf] at hw
          · cases hn
          · obtain ⟨rfl, rfl⟩ := hs; cases hn; exact hw
          · obtain ⟨hr₁, rfl⟩ := hs; exact ih a₁' a₁ s₁' r hr₁ hn hw
          · obtain ⟨rfl, rfl⟩ := hs; cases hn; exact hw
        · have hu : iterUntil f cut a' s = some r := by
            rw [iterUntil_unfold]
            simp only [show cut a' = false by simpa using hc, Bool.false_eq_true, ↓reduceIte]
            rcases hf' : f a' s with _ | ⟨_ | (a₁' | b'), s₁'⟩ <;> rw [hf'] at hn
            · cases hn
            · exact hn
            · exact (iter_eq_some_iff _ a₁' s₁' r).2 ⟨n, hn⟩
            · exact hn
          have hw' : wp (iterUntil f cut a) (untilPost f J post) E s := by
            unfold wp
            rw [iterUntil_unfold]
            simp only [hca, Bool.false_eq_true, ↓reduceIte]
            exact hw
          unfold wp at hw'
          rw [← hj s, hu] at hw'
          rcases r with ⟨_ | _, _⟩ <;> exact hw'
  unfold wp
  rcases hu : iterUntil f cut a' s with _ | r
  · exact hdv
  · obtain ⟨n, hn⟩ := (iter_eq_some_iff _ a' s r).1 hu
    have := L n a' a s r hr hn h
    rcases r with ⟨_ | _, _⟩ <;> exact this

/-- **Transfer of a cut obligation along a simulation.** When the configurations `a'` and `a` step
    alike up to `Rel`, and `untilPost` of the run up to the next cut transfers along `Rel`, the
    obligation from `a` gives the obligation from `a'`. -/
theorem wp_stepUntil_of_rel (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool)
    (Q : α ⊕ β → σ → Prop) (E : EPost σ ε κ) (Rel : α → α → Prop) {a' a : α}
    (hs : ∀ s, StepRel Rel (f a' s) (f a s))
    (htr : ∀ a₁' a₁ s, Rel a₁' a₁ → wp (iterUntil f cut a₁) Q E s → wp (iterUntil f cut a₁') Q E s)
    {s : σ} (h : wp (stepUntil f cut a) Q E s) : wp (stepUntil f cut a') Q E s := by
  unfold stepUntil wp at h ⊢
  rw [M.bind_apply] at h ⊢
  have hs := hs s
  rcases hf' : f a' s with _ | ⟨_ | (a₁' | b'), s₁'⟩ <;>
    rcases hf : f a s with _ | ⟨_ | (a₁ | b), s₁⟩ <;> rw [hf', hf] at hs <;>
    simp only [StepRel] at hs <;> rw [hf] at h
  · exact h
  · obtain ⟨rfl, rfl⟩ := hs; exact h
  · obtain ⟨hr₁, rfl⟩ := hs
    have := htr a₁' a₁ s₁' hr₁ h
    exact this
  · obtain ⟨rfl, rfl⟩ := hs; exact h

end

end -- public section

end Strata.Semantics.Monadic
