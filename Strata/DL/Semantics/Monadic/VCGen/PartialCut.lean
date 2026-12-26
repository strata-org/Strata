/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.WP

/-! # Partial correctness of `iter` from cut points, read through the run up to the next cut

`iterUntil f cut a` runs `iter f` from `a` and stops at the first configuration satisfying `cut`,
returning it (`.inl c`), or returns the result `b` of a run that finishes first (`.inr b`); a cut
configuration `a` returns itself at once. It is `iter` of the stopped step `untilStep f cut`, and
`iter f` is `iterUntil` followed by `iter f` from the cut reached (`iter_eq_iterUntil_bind`).

`wp_iter_of_untilCuts` proves `wp` of `iter f` from cut-point invariants when divergence is
allowed: from the start, and from every cut configuration after one step (`stepUntil`), the run up
to the next cut meets `untilPost`: a cut configuration from which the run finishes meets the
invariant `J`, and a finished run meets `post`. Only runs that finish are constrained, so a run
that diverges before the next cut, for example inside a call read through a partial-correctness
contract, needs no argument.

`wp_spec_iter_untilCuts`, `wp_spec_iterUntil` and `wp_spec_stepUntil` state the rule and the
steps of the run up to a cut in the shape a VC generator applies: the cut configurations covered
by families, as `wp_spec_iter_cuts` does, and one step at a time.

Key definitions: `untilStep`, `iterUntil`, `stepUntil`, `untilPost`. Key theorems:
`iter_eq_iterUntil_bind`, `iterUntil_fuel_cut`, `wp_iter_of_untilCuts`, `wp_spec_iter_untilCuts`.
-/

namespace Strata.Semantics.Monadic

public section

universe u

section
variable {σ ε κ α β : Type u}

/-- One step of `iter f` stopped at cut configurations: a cut configuration returns itself, any
    other configuration steps by `f`, and a finished step returns its result. -/
@[expose] def untilStep (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (a : α) :
    M σ ε κ (α ⊕ (α ⊕ β)) :=
  if cut a then pure (.inr (.inl a)) else
    (fun r => match r with | .inl a' => .inl a' | .inr b => .inr (.inr b)) <$> f a

/-- The run of `iter f` from `a` up to the first cut configuration (`.inl c`), or its result when
    it finishes first (`.inr b`). -/
@[expose] def iterUntil (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (a : α) :
    M σ ε κ (α ⊕ β) :=
  iter (untilStep f cut) a

/-- One step of `f` from `a`, then the run up to the next cut configuration. -/
@[expose] def stepUntil (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (a : α) :
    M σ ε κ (α ⊕ β) :=
  f a >>= fun r => match r with
    | .inl a' => iterUntil f cut a'
    | .inr b => pure (.inr b)

/-- The postcondition of a run up to the next cut: a cut configuration from which the run of
    `iter f` finishes meets `J`, and a finished run meets `post`. -/
@[expose] def untilPost (f : α → M σ ε κ (α ⊕ β)) (J : α → σ → Prop) (post : β → σ → Prop) :
    α ⊕ β → σ → Prop
  | .inl c, s => (iter f c s).isSome → J c s
  | .inr b, s => post b s

/-- The continuation of `iter f` after `iterUntil`: from the cut reached, or the result. -/
@[expose] def iterAfter (f : α → M σ ε κ (α ⊕ β)) : α ⊕ β → M σ ε κ β
  | .inl c => iter f c
  | .inr b => pure b

/-- The stopped step at a configuration that is not a cut is the step of `f`. -/
theorem untilStep_of_not_cut (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) {a : α}
    (hc : ¬ cut a = true) (s : σ) :
    untilStep f cut a s = match f a s with
      | none => none
      | some (.error e, s') => some (.error e, s')
      | some (.ok (.inl a'), s') => some (.ok (.inl a'), s')
      | some (.ok (.inr b), s') => some (.ok (.inr (.inr b)), s') := by
  simp only [untilStep, hc, Bool.false_eq_true, ↓reduceIte]
  show (f a >>= fun r => pure _) s = _
  rw [M.bind_apply]
  rcases f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rfl

/-- One step of `iterUntil`, as a case split on the cut test and the outcome of `f`. -/
theorem iterUntil_unfold (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (a : α) (s : σ) :
    iterUntil f cut a s = (if cut a then some (.ok (.inl a), s) else match f a s with
      | none => none
      | some (.error e, s') => some (.error e, s')
      | some (.ok (.inl a'), s') => iterUntil f cut a' s'
      | some (.ok (.inr b), s') => some (.ok (.inr b), s') :
        Option (Except (Exit ε κ) (α ⊕ β) × σ)) := by
  unfold iterUntil
  rw [iter_unfold]
  by_cases hc : cut a
  · simp only [untilStep, hc, ↓reduceIte]
    rfl
  · have hstep := untilStep_of_not_cut f cut hc s
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    rcases f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rfl

/-- The run up to the next cut from a configuration that is not a cut, after one step of `f`. -/
theorem iterUntil_of_not_cut (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) {a : α}
    (hc : cut a = false) :
    iterUntil f cut a = f a >>= fun r => match r with
      | .inl a' => iterUntil f cut a'
      | .inr b => pure (.inr b) := by
  funext s
  rw [iterUntil_unfold, hc, M.bind_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases f a s with _ | ⟨_ | (_ | _), _⟩ <;> rfl

/-- `iter f` is the run up to the first cut followed by `iter f` from the cut reached. -/
theorem iter_eq_iterUntil_bind (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (a : α) (s : σ) :
    iter f a s = (iterUntil f cut a >>= iterAfter f) s := by
  have fwd : ∀ n a s r, iterFuel f n a s = some r →
      (iterUntil f cut a >>= iterAfter f) s = some r := by
    intro n
    induction n with
    | zero => intro _ _ _ h; cases h
    | succ n ih =>
      intro a s r h
      rw [M.bind_apply, iterUntil_unfold]
      by_cases hc : cut a
      · simp only [hc, ↓reduceIte, iterAfter]
        exact (iter_eq_some_iff f a s r).2 ⟨n + 1, h⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [iterFuel_succ] at h
        rcases hf : f a s with _ | ⟨_ | (a' | b), s'⟩ <;> rw [hf] at h
        · cases h
        · exact h
        · have := ih a' s' r h
          rw [M.bind_apply] at this
          exact this
        · exact h
  have bwd : ∀ n a s r, iterFuel (untilStep f cut) n a s = some r → ∀ r',
      (match r with
        | (.ok x, s') => iterAfter f x s'
        | (.error e, s') => some (.error e, s')) = some r' → iter f a s = some r' := by
    intro n
    induction n with
    | zero => intro _ _ _ h; cases h
    | succ n ih =>
      intro a s r h r' hr
      rw [iterFuel_succ] at h
      by_cases hc : cut a
      · simp only [untilStep, hc, ↓reduceIte] at h
        cases h
        exact hr
      · have hstep := untilStep_of_not_cut f cut hc s
        rw [hstep] at h
        rw [iter_unfold]
        rcases hf : f a s with _ | ⟨_ | (a' | b), s'⟩ <;> rw [hf] at h
        · cases h
        · cases h; exact hr
        · exact ih a' s' r h r' hr
        · cases h; exact hr
  cases hi : iter f a s with
  | some r =>
    obtain ⟨n, hn⟩ := (iter_eq_some_iff f a s r).1 hi
    exact (fwd n a s r hn).symm
  | none =>
    cases hr : (iterUntil f cut a >>= iterAfter f) s with
    | none => rfl
    | some r' =>
      exfalso
      rw [M.bind_apply] at hr
      rcases hu : iterUntil f cut a s with _ | r
      · rw [hu] at hr; cases hr
      · obtain ⟨n, hn⟩ := (iter_eq_some_iff _ a s r).1 hu
        rw [hu] at hr
        have := bwd n a s r hn r' (by rcases r with ⟨_ | _, _⟩ <;> exact hr)
        rw [hi] at this
        cases this

/-- A run of `iter f` that finishes reaches the first cut configuration with no more fuel than it
    needs from the start. -/
theorem iterUntil_fuel_cut (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) {a c : α} {s s' : σ}
    (hu : iterUntil f cut a s = some (.ok (.inl c), s')) {n : Nat}
    {r : Except (Exit ε κ) β × σ} (hn : iterFuel f n a s = some r) :
    ∃ m ≤ n, iterFuel f m c s' = some r := by
  obtain ⟨k, hk⟩ := (iter_eq_some_iff _ a s _).1 hu
  induction k generalizing a s n with
  | zero => cases hk
  | succ k ih =>
    rw [iterFuel_succ] at hk
    by_cases hc : cut a
    · simp only [untilStep, hc, ↓reduceIte] at hk
      cases hk
      exact ⟨n, Nat.le_refl n, hn⟩
    · have hstep := untilStep_of_not_cut f cut hc s
      rw [hstep] at hk
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
        cases n with
        | zero => cases hn
        | succ n => exact ⟨n, rfl⟩
      rw [iterFuel_succ] at hn
      rcases hf : f a s with _ | ⟨_ | (a' | b), s1⟩ <;> rw [hf] at hk hn
      · cases hk
      · cases hk
      · have hu' : iterUntil f cut a' s1 = some (.ok (.inl c), s') :=
          (iter_eq_some_iff _ a' s1 _).2 ⟨k, hk⟩
        obtain ⟨m, hm, h⟩ := ih hu' hn hk
        exact ⟨m, Nat.le_succ_of_le hm, h⟩
      · cases hk

/-- **Iteration from cut points, partial correctness.** When divergence is allowed, `iter f` from
    `a₀` meets `post` and `E` when the run up to the next cut does, from the start and from every
    cut configuration meeting `J` after one step, for the postcondition `untilPost`: a cut
    configuration from which the run finishes meets `J`, and a finished run meets `post`. -/
theorem wp_iter_of_untilCuts (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (J : α → σ → Prop)
    (post : β → σ → Prop) (E : EPost σ ε κ) (hdv : E.2 ⟨⟩)
    (hcut : ∀ a s, cut a = true → J a s → wp (stepUntil f cut a) (untilPost f J post) E s)
    (a₀ : α) (s₀ : σ) (h₀ : wp (iterUntil f cut a₀) (untilPost f J post) E s₀) :
    wp (iter f a₀) post E s₀ := by
  let Rd : Except (Exit ε κ) β × σ → Prop := fun r => match r with
    | (.ok b, s') => post b s'
    | (.error e, s') => E.1 e s'
  have L : ∀ n a s r, iterFuel f n a s = some r →
      wp (iterUntil f cut a) (untilPost f J post) E s → Rd r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro a s r hn hw
      have hi : iter f a s = some r := (iter_eq_some_iff f a s r).2 ⟨n, hn⟩
      rw [iter_eq_iterUntil_bind f cut, M.bind_apply] at hi
      unfold wp at hw
      rcases hu : iterUntil f cut a s with _ | ⟨_ | (c | b), s'⟩ <;> rw [hu] at hi hw
      · cases hi
      · cases hi; exact hw
      · obtain ⟨m, hm, hmc⟩ := iterUntil_fuel_cut f cut hu hn
        have hJ : J c s' := hw (by simp only [iterAfter] at hi; rw [hi]; rfl)
        have hc : cut c = true := by
          obtain ⟨k, hk⟩ := (iter_eq_some_iff _ a s _).1 hu
          clear hi hw hn hmc ih hm
          induction k generalizing a s with
          | zero => cases hk
          | succ k ihk =>
            rw [iterFuel_succ] at hk
            by_cases hca : cut a
            · simp only [untilStep, hca, ↓reduceIte] at hk
              cases hk
              exact hca
            · have hstep := untilStep_of_not_cut f cut hca s
              rw [hstep] at hk
              rcases hf : f a s with _ | ⟨_ | (a' | b), s1⟩ <;> rw [hf] at hk
              · cases hk
              · cases hk
              · exact ihk a' s1 ((iter_eq_some_iff _ a' s1 _).2 ⟨k, hk⟩) hk
              · cases hk
        have hs := hcut c s' hc hJ
        unfold wp stepUntil at hs
        rw [M.bind_apply] at hs
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
          cases m with
          | zero => cases hmc
          | succ m => exact ⟨m, rfl⟩
        rw [iterFuel_succ] at hmc
        rcases hf : f c s' with _ | ⟨_ | (a'' | b), s''⟩ <;> rw [hf] at hmc hs
        · cases hmc
        · cases hmc; exact hs
        · exact ih m (by omega) a'' s'' r hmc hs
        · cases hmc; exact hs
      · simp only [iterAfter] at hi
        cases hi
        exact hw
  unfold wp
  rcases hi : iter f a₀ s₀ with _ | r
  · exact hdv
  · obtain ⟨n, hn⟩ := (iter_eq_some_iff f a₀ s₀ r).1 hi
    have := L n a₀ s₀ r hn h₀
    rcases r with ⟨_ | _, _⟩ <;> exact this

/-- **Cut points, partial correctness, for a VC generator.** `wp_iter_of_untilCuts` with the cut
    configurations covered by the families `shapes`: the obligation at a cut is stated once per
    family. -/
theorem wp_spec_iter_untilCuts (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (J : α → σ → Prop)
    {Θ : Type u} (shapes : List (Θ → α))
    (cover : ∀ a, cut a = true → ∃ sh ∈ shapes, ∃ θ, a = sh θ) {post : β → σ → Prop}
    {E : EPost σ ε κ} {a : α} {s : σ} (hdv : E.2 ⟨⟩)
    (hcut : ∀ sh ∈ shapes, ∀ θ s, J (sh θ) s → wp (stepUntil f cut (sh θ)) (untilPost f J post) E s)
    (h0 : wp (iterUntil f cut a) (untilPost f J post) E s) : wp (iter f a) post E s :=
  wp_iter_of_untilCuts f cut J post E hdv (fun a s hc hJ => by
    obtain ⟨sh, hsh, θ, rfl⟩ := cover a hc
    exact hcut sh hsh θ s hJ) a s h0

/-- One step of the run up to the next cut, for a VC generator: a cut configuration meets `J`, and
    any other configuration steps by `f`. -/
theorem wp_spec_iterUntil (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (J : α → σ → Prop)
    {post : β → σ → Prop} {E : EPost σ ε κ} {a : α} {s : σ}
    (h : if cut a = true then J a s else wp (f a) (fun r s' => match r with
      | .inl a' => wp (iterUntil f cut a') (untilPost f J post) E s'
      | .inr b => post b s') E s) :
    wp (iterUntil f cut a) (untilPost f J post) E s := by
  unfold wp at h ⊢
  rw [iterUntil_unfold]
  by_cases hc : cut a = true
  · simp only [hc, ↓reduceIte] at h ⊢
    exact fun _ => h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    generalize f a s = x at h ⊢
    rcases x with _ | ⟨_ | (_ | _), _⟩ <;> exact h

/-- The step from a cut configuration and the run up to the next cut, for a VC generator. -/
theorem wp_spec_stepUntil (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (J : α → σ → Prop)
    {post : β → σ → Prop} {E : EPost σ ε κ} {a : α} {s : σ}
    (h : wp (f a) (fun r s' => match r with
      | .inl a' => wp (iterUntil f cut a') (untilPost f J post) E s'
      | .inr b => post b s') E s) :
    wp (stepUntil f cut a) (untilPost f J post) E s := by
  unfold stepUntil wp at *
  rw [M.bind_apply]
  generalize f a s = x at h ⊢
  rcases x with _ | ⟨_ | (_ | _), _⟩ <;> exact h

end

end -- public section

end Strata.Semantics.Monadic
