/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Monad

/-! # Iteration of a step function

`iter f` runs the step function `f` until it returns `.inr b`. It is the only
`partial_fixpoint` of the framework. `iterFuel f n` is its `n`-th approximant, where fuel `0`
diverges. The two agree on every finished run and on divergence.

Key definitions: `iter`, `iterFuel`. Key theorems: `iter_unfold`, `iterFuel_mono`,
`iter_eq_some_iff`, `iter_eq_none_iff`, `iter_le`.
-/

namespace Strata.Semantics.Monadic

open Lean.Order

public section

universe u

/-- Run the step function `f` from `a`: `.inl a'` continues from `a'`, `.inr b` returns `b`. -/
@[expose] def iter {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) (a : α) : M σ ε κ β := do
  match ← f a with
  | .inl a' => iter f a'
  | .inr b => pure b
partial_fixpoint

/-- `iter f` with at most `n` steps of `f`; running out of steps diverges. -/
@[expose] def iterFuel {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) : Nat → α → M σ ε κ β
  | 0, _ => fun _ => none
  | n + 1, a => do
    match ← f a with
    | .inl a' => iterFuel f n a'
    | .inr b => pure b

section
variable {σ ε κ α β : Type u}

/-- One step of `iter`, as a case split on the outcome of the step function. -/
theorem iter_unfold (f : α → M σ ε κ (α ⊕ β)) (a : α) (s : σ) :
    iter f a s = match f a s with
      | none => none
      | some (.error e, s') => some (.error e, s')
      | some (.ok (.inl a'), s') => iter f a' s'
      | some (.ok (.inr b), s') => some (.ok b, s') := by
  rw [iter.eq_1]
  show (f a s).bind _ = _
  rcases f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rfl

/-- One step of `iterFuel` at fuel `n + 1`, as a case split on the outcome of the step function. -/
theorem iterFuel_succ (f : α → M σ ε κ (α ⊕ β)) (n : Nat) (a : α) (s : σ) :
    iterFuel f (n + 1) a s = match f a s with
      | none => none
      | some (.error e, s') => some (.error e, s')
      | some (.ok (.inl a'), s') => iterFuel f n a' s'
      | some (.ok (.inr b), s') => some (.ok b, s') := by
  show (f a s).bind _ = _
  rcases f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rfl

/-- A fuelled run that finishes with fuel `n` finishes with the same result with any larger fuel. -/
theorem iterFuel_mono {f : α → M σ ε κ (α ⊕ β)} {n m : Nat} (h : n ≤ m) {a : α} {s : σ}
    {r : Except (Exit ε κ) β × σ} (hr : iterFuel f n a s = some r) : iterFuel f m a s = some r := by
  induction n generalizing m a s with
  | zero => cases hr
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [iterFuel_succ] at hr ⊢
    rcases hf : f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rw [hf] at hr
    · exact hr
    · exact hr
    · exact ih (by omega) hr
    · exact hr

/-- `iter` finishes with `r` exactly when some fuelled run finishes with `r`. -/
theorem iter_eq_some_iff (f : α → M σ ε κ (α ⊕ β)) (a : α) (s : σ) (r : Except (Exit ε κ) β × σ) :
    iter f a s = some r ↔ ∃ n, iterFuel f n a s = some r := by
  constructor
  · refine iter.fixpoint_induct f
      (fun g => ∀ a s r, g a s = some r → ∃ n, iterFuel f n a s = some r)
      ?_ ?_ a s r
    · apply Lean.Order.admissible_pi_apply
        (P := fun a (g : M σ ε κ β) => ∀ s r, g s = some r → ∃ n, iterFuel f n a s = some r)
      intro a
      apply Lean.Order.admissible_pi_apply
        (P := fun s (o : Option (Except (Exit ε κ) β × σ)) =>
          ∀ r, o = some r → ∃ n, iterFuel f n a s = some r)
      intro s
      apply Lean.Order.admissible_pi
      intro r
      exact Lean.Order.Option.admissible_eq_some _ _
    · intro g hg a s r hr
      change (f a s).bind _ = _ at hr
      rcases hf : f a s with _ | ⟨_ | (_ | b), s'⟩ <;> rw [hf] at hr
      · cases hr
      · exact ⟨1, by rw [iterFuel_succ, hf]; exact hr⟩
      · obtain ⟨n, hn⟩ := hg _ _ _ hr
        exact ⟨n + 1, by rw [iterFuel_succ, hf]; exact hn⟩
      · exact ⟨1, by rw [iterFuel_succ, hf]; exact hr⟩
  · rintro ⟨n, hn⟩
    induction n generalizing a s with
    | zero => cases hn
    | succ n ih =>
      rw [iterFuel_succ] at hn
      rw [iter_unfold]
      rcases hf : f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rw [hf] at hn
      · exact hn
      · exact hn
      · exact ih _ _ hn
      · exact hn

/-- `iter` diverges exactly when every fuelled run runs out of fuel. -/
theorem iter_eq_none_iff (f : α → M σ ε κ (α ⊕ β)) (a : α) (s : σ) :
    iter f a s = none ↔ ∀ n, iterFuel f n a s = none := by
  constructor
  · intro h n
    cases hn : iterFuel f n a s with
    | none => rfl
    | some r => cases h.symm.trans ((iter_eq_some_iff f a s r).2 ⟨n, hn⟩)
  · intro h
    cases hi : iter f a s with
    | none => rfl
    | some r =>
      obtain ⟨n, hn⟩ := (iter_eq_some_iff f a s r).1 hi
      cases (h n).symm.trans hn

/-- A fuelled iteration is monotone in its step function. -/
private theorem iterFuel_le {f f' : α → M σ ε κ (α ⊕ β)} (h : ∀ a, f a ⊑ f' a) :
    ∀ n a, iterFuel f n a ⊑ iterFuel f' n a
  | 0, _ => PartialOrder.rel_refl
  | n + 1, a => M.bind_le (h a) fun
    | .inl a' => iterFuel_le h n a'
    | .inr _ => PartialOrder.rel_refl

/-- `iter` is monotone in its step function. -/
theorem iter_le {f f' : α → M σ ε κ (α ⊕ β)} (h : ∀ a, f a ⊑ f' a) (a : α) :
    iter f a ⊑ iter f' a := by
  refine M.le_iff.2 fun s r hr => ?_
  obtain ⟨n, hn⟩ := (iter_eq_some_iff f a s r).1 hr
  exact (iter_eq_some_iff f' a s r).2 ⟨n, M.le_iff.1 (iterFuel_le h n a) s r hn⟩

end

end -- public section

end Strata.Semantics.Monadic
