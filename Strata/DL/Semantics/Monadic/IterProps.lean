/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Iter

/-! # Properties of `iter`: equations of iterations

Two ways to prove an equation between an `iter` and another computation, without fuel:

- `iter_eq_of_unfold`: a candidate meaning `g` that satisfies the unfolding equation of `iter f`
  on the states of an invariant `I`, from which every continuing step decreases a measure `μ`,
  is `iter f` there. This gives a loop its closed form.
- `iter_eq_pure_of_det`: `iter_eq_of_unfold` for a step that neither reads nor changes the
  state, and either continues or returns: the closed form of a deterministic loop.
- `iter_eq_pure_of_det_enc`: `iter_eq_pure_of_det` for starts written as the encoding of a
  simpler type, such as the integers a loop's variables hold.
- `iter_eq_iter_of_lockstep`: two iterations whose steps agree from related starts, continuing in
  related starts, are equal. This relates two loops that take their steps together.

The unfolding of `iter` as an equation of computations is its generated equation `iter.eq_1`.

Key theorems: `iter_eq_of_unfold`, `iter_eq_pure_of_det`, `iter_eq_pure_of_det_enc`,
`iter_eq_iter_of_lockstep`.
-/

namespace Strata.Semantics.Monadic

public section

universe u

variable {σ ε κ α α' β : Type u}

/-- **Closed form of an iteration**: when `g` satisfies the unfolding equation of `iter f` at every
    start satisfying `I`, and every continuing step from such a start, in any state, continues
    from a start satisfying `I` with a smaller measure `μ`, then `iter f a = g a` on `I`. -/
theorem iter_eq_of_unfold {f : α → M σ ε κ (α ⊕ β)} {g : α → M σ ε κ β} (I : α → Prop)
    (μ : α → Nat)
    (hg : ∀ a, I a → (f a >>= fun r => match r with
      | .inl a' => g a'
      | .inr b => pure b) = g a)
    (hdec : ∀ a s a' s', I a → f a s = some (.ok (.inl a'), s') → I a' ∧ μ a' < μ a) :
    ∀ a, I a → iter f a = g a := by
  intro a
  induction h : μ a using Nat.strongRecOn generalizing a with
  | _ n ih =>
    intro ha
    funext s
    rw [iter_unfold, ← hg a ha]
    show _ = (f a s).bind _
    rcases hf : f a s with _ | ⟨_ | (a' | b), s'⟩
    · rfl
    · rfl
    · obtain ⟨ha', hlt⟩ := hdec a s a' s' ha hf
      exact congrFun (ih _ (h ▸ hlt) a' rfl ha') s'
    · rfl

/-- **Closed form of a deterministic iteration, through an encoding**: when, from the encoding
    `enc a` of every `a` satisfying `I`, the step of `f` neither reads nor changes the state and
    either continues from the encoding of `next a` (when `cond a`) or returns `done a`, and the
    iteration's candidate result `final` is invariant along the continuing steps and is `done a`
    at a returning one, then `iter f (enc a)` returns `final a`, on `I`, without touching the state.
    The continuing steps decrease `μ` and keep `I`. The encoding lets a loop over environments be
    read as one over a few integers. -/
theorem iter_eq_pure_of_det_enc.{w} {γ : Type w} {f : α → M σ ε κ (α ⊕ β)} (enc : γ → α)
    (I : γ → Prop) (μ : γ → Nat) (cond : γ → Prop) [DecidablePred cond] (next : γ → γ)
    (done final : γ → β)
    (hf : ∀ a, I a → f (enc a) =
      if cond a then pure (.inl (enc (next a))) else pure (.inr (done a)))
    (hnext : ∀ a, I a → cond a → I (next a) ∧ μ (next a) < μ a)
    (hfin : ∀ a, I a → cond a → final (next a) = final a)
    (hdone : ∀ a, I a → ¬ cond a → done a = final a) :
    ∀ a, I a → iter f (enc a) = pure (final a) := by
  intro a
  induction h : μ a using Nat.strongRecOn generalizing a with
  | _ n ih =>
    intro ha
    rw [iter.eq_1, hf a ha]
    by_cases hc : cond a
    · obtain ⟨hI, hlt⟩ := hnext a ha hc
      simp only [hc, ↓reduceIte, pure_bind]
      rw [ih _ (h ▸ hlt) _ rfl hI, hfin a ha hc]
    · simp only [hc, ↓reduceIte, pure_bind, hdone a ha hc]

/-- **Closed form of a deterministic iteration**: when, from every start satisfying `I`, the step
    of `f` neither reads nor changes the state and either continues from `next a` (when `cond a`)
    or returns `done a`, and the iteration's candidate result `final` is invariant along the
    continuing steps and is `done a` at a returning one, then `iter f a` returns `final a`, on
    `I`, without touching the state. The continuing steps decrease `μ` and keep `I`. -/
theorem iter_eq_pure_of_det {f : α → M σ ε κ (α ⊕ β)} (I : α → Prop) (μ : α → Nat)
    (cond : α → Prop) [DecidablePred cond] (next : α → α) (done final : α → β)
    (hf : ∀ a, I a → f a = if cond a then pure (.inl (next a)) else pure (.inr (done a)))
    (hnext : ∀ a, I a → cond a → I (next a) ∧ μ (next a) < μ a)
    (hfin : ∀ a, I a → cond a → final (next a) = final a)
    (hdone : ∀ a, I a → ¬ cond a → done a = final a) :
    ∀ a, I a → iter f a = pure (final a) :=
  iter_eq_pure_of_det_enc id I μ cond next done final hf hnext hfin hdone

/-- Two step results are related by `R`: both diverge, both end in the same exit in the same
    state, both end in the same state continuing from starts related by `R`, or both end in the
    same state with the same result. -/
@[expose] def IterStepRel (R : α → α' → Prop) :
    Option (Except (Exit ε κ) (α ⊕ β) × σ) → Option (Except (Exit ε κ) (α' ⊕ β) × σ) → Prop
  | none, none => True
  | some (.error e, s), some (.error e', s') => e = e' ∧ s = s'
  | some (.ok (.inl a), s), some (.ok (.inl a'), s') => R a a' ∧ s = s'
  | some (.ok (.inr b), s), some (.ok (.inr b'), s') => b = b' ∧ s = s'
  | _, _ => False

/-- Fuelled iterations whose steps are related by `IterStepRel R` from related starts are equal. -/
private theorem iterFuel_eq_of_lockstep {f : α → M σ ε κ (α ⊕ β)} {f' : α' → M σ ε κ (α' ⊕ β)}
    {R : α → α' → Prop} (hR : ∀ a a' s, R a a' → IterStepRel R (f a s) (f' a' s)) :
    ∀ n a a' s, R a a' → iterFuel f n a s = iterFuel f' n a' s
  | 0, _, _, _, _ => rfl
  | n + 1, a, a', s, h => by
    rw [iterFuel_succ, iterFuel_succ]
    have hs := hR a a' s h
    rcases hf : f a s with _ | ⟨_ | (b | b), t⟩ <;>
      rcases hf' : f' a' s with _ | ⟨_ | (b' | b'), t'⟩ <;>
      rw [hf, hf'] at hs <;> simp only [IterStepRel] at hs <;>
      first
        | rfl
        | (obtain ⟨rfl, rfl⟩ := hs; rfl)
        | (obtain ⟨hb, rfl⟩ := hs; exact iterFuel_eq_of_lockstep hR n _ _ _ hb)

/-- **Lockstep iterations are equal**: two iterations whose steps from starts related by `R` end
    alike, continuing from related starts, are equal from related starts. -/
theorem iter_eq_iter_of_lockstep {f : α → M σ ε κ (α ⊕ β)} {f' : α' → M σ ε κ (α' ⊕ β)}
    (R : α → α' → Prop) (hR : ∀ a a' s, R a a' → IterStepRel R (f a s) (f' a' s))
    {a : α} {a' : α'} (h : R a a') : iter f a = iter f' a' := by
  funext s
  have hfuel := fun n => iterFuel_eq_of_lockstep hR n a a' s h
  cases hi : iter f a s with
  | none =>
    refine ((iter_eq_none_iff f' a' s).2 fun n => ?_).symm
    rw [← hfuel]
    exact (iter_eq_none_iff f a s).1 hi n
  | some r =>
    obtain ⟨n, hn⟩ := (iter_eq_some_iff f a s r).1 hi
    exact ((iter_eq_some_iff f' a' s r).2 ⟨n, (hfuel n).symm.trans hn⟩).symm

end -- public section

end Strata.Semantics.Monadic
