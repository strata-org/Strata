/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! # The monad of the monadic semantics framework

`M σ ε κ α` is a computation over a state `σ` that returns an `α`, ends abnormally with an
`Exit ε κ`, or diverges. It is `ExceptT (Exit ε κ) (StateT σ Option)`.

Key definitions: `Exit`, `M`, `M.check`, `M.assume`, `M.stuck`, `M.raise`, `M.diverge`,
`M.ofOption`, `M.Returns`. Key theorems: `M.bind_apply`, `M.bind_eq_some`, `M.le_iff`,
`M.bind_le`.
-/

namespace Strata.Semantics.Monadic

open Lean.Order

public section

universe u

/-- Abnormal ends of a computation: a language exception, a rejected `check`, a rejected
    `assume`, or the absence of an applicable rule. Divergence is not an exit. -/
inductive Exit (ε κ : Type u) : Type u where
  | lang (e : ε)
  | failed (c : κ)
  | blocked (c : κ)
  | stuck

/-- Computations over the state `σ`, with language exceptions `ε` and check payloads `κ`:
    definitionally `σ → Option (Except (Exit ε κ) α × σ)`, where `none` is divergence. -/
abbrev M (σ ε κ : Type u) (α : Type u) : Type u := ExceptT (Exit ε κ) (StateT σ Option) α

/-- Continue when `ok` holds, and end with `failed c` otherwise. -/
@[expose] def M.check {σ ε κ : Type u} (ok : Bool) (c : κ) : M σ ε κ PUnit :=
  if ok then pure ⟨⟩ else throw (.failed c)
/-- Continue when `ok` holds, and end with `blocked c` otherwise. -/
@[expose] def M.assume {σ ε κ : Type u} (ok : Bool) (c : κ) : M σ ε κ PUnit :=
  if ok then pure ⟨⟩ else throw (.blocked c)
/-- End with `stuck`: no rule applies. -/
@[expose] def M.stuck {σ ε κ α : Type u} : M σ ε κ α := throw .stuck
/-- End with the language exception `e`. -/
@[expose] def M.raise {σ ε κ α : Type u} (e : ε) : M σ ε κ α := throw (.lang e)
/-- Diverge. -/
@[expose] def M.diverge {σ ε κ α : Type u} : M σ ε κ α := fun _ => none
/-- Return the value of an option, and end with `stuck` when there is none. -/
@[expose] def M.ofOption {σ ε κ α : Type u} : Option α → M σ ε κ α
  | some a => pure a
  | none => M.stuck

section
variable {σ ε κ α β : Type u}

/-- One `bind` of `M`, as a case split on the outcome of the first computation. -/
theorem M.bind_apply (c : M σ ε κ α) (k : α → M σ ε κ β) (s : σ) :
    (c >>= k) s = match c s with
      | none => none
      | some (.error e, s') => some (.error e, s')
      | some (.ok a, s') => k a s' := by
  show (c s).bind _ = _
  rcases c s with _ | ⟨_ | a, s'⟩ <;> rfl

/-- Run on a state `s`, `M.ofOption (some a)` returns `a` and leaves `s` unchanged, and
    `M.ofOption none` is stuck at `s`. -/
theorem M.ofOption_apply (o : Option α) (s : σ) :
    (M.ofOption o : M σ ε κ α) s = match o with
      | some a => some (.ok a, s)
      | none => some (.error .stuck, s) := by
  cases o <;> rfl

/-- Binding two `M.ofOption`s is `M.ofOption` of the `Option` bind. -/
theorem M.ofOption_bind (o : Option α) (g : α → Option β) :
    (M.ofOption o >>= fun a => M.ofOption (g a) : M σ ε κ β) = M.ofOption (o.bind g) := by
  funext s
  cases o <;> rfl

/-- `get` followed by `k`, applied to a state, is `k` at that state. -/
theorem M.get_bind_apply (k : σ → M σ ε κ α) (s : σ) : (get >>= k) s = k s s := rfl

/-- `set s'` followed by `k`, applied to a state, is `k` at `s'`. -/
theorem M.set_bind_apply (s' : σ) (k : PUnit → M σ ε κ α) (s : σ) :
    (set s' >>= k) s = k ⟨⟩ s' := rfl

/-- `modify g` followed by `k`, applied to a state, is `k` at `g s`. -/
theorem M.modify_bind_apply (g : σ → σ) (k : PUnit → M σ ε κ α) (s : σ) :
    (modify g >>= k) s = k ⟨⟩ (g s) := rfl

/-- `g <$> x`, applied to a state: `g` on the result of `x`. -/
theorem M.map_apply (g : α → β) (x : M σ ε κ α) (s : σ) :
    (g <$> x) s = match x s with
      | none => none
      | some (.error e, s') => some (.error e, s')
      | some (.ok a, s') => some (.ok (g a), s') := by
  show (x s).bind _ = _
  rcases x s with _ | ⟨_ | a, s'⟩ <;> rfl

/-- Run on a state `s`, `pure a` returns `a` and leaves `s` unchanged. -/
theorem M.pure_apply (a : α) (s : σ) : (pure a : M σ ε κ α) s = some (.ok a, s) := rfl

/-- `pure` is `M.ofOption` of `some`. -/
private theorem M.pure_eq_ofOption (a : α) : (pure a : M σ ε κ α) = M.ofOption (some a) := rfl

/-- `M.ofOption` followed by `pure` is `M.ofOption` of the `Option` map. -/
theorem M.ofOption_bind_pure (o : Option α) (g : α → β) :
    (M.ofOption o >>= fun a => pure (g a) : M σ ε κ β) = M.ofOption (o.map g) := by
  funext s
  cases o <;> rfl

/-- `c` approximates `c'` in the order of `partial_fixpoint`: every finished run of `c` is a run of
    `c'`. -/
theorem M.le_iff {c c' : M σ ε κ α} :
    c ⊑ c' ↔ ∀ s r, c s = some r → c' s = some r := by
  constructor
  · intro h s r hr
    have hs := h s
    rw [hr] at hs
    generalize c' s = y at hs
    cases hs
    rfl
  · intro h s
    cases hc : c s with
    | none => exact FlatOrder.rel.bot
    | some r => rw [h s r hc]; exact FlatOrder.rel.refl

/-- `bind` is monotone in both arguments. -/
theorem M.bind_le {c c' : M σ ε κ α} {k k' : α → M σ ε κ β} (hc : c ⊑ c')
    (hk : ∀ a, k a ⊑ k' a) : c >>= k ⊑ c' >>= k' :=
  PartialOrder.rel_trans (MonoBind.bind_mono_left hc)
    (MonoBind.bind_mono_right hk)

/-- Two continuations that agree on every normal result of `x` give the same `bind`. -/
theorem M.bind_congr_on {x : M σ ε κ α} {k k' : α → M σ ε κ β}
    (h : ∀ s a s', x s = some (.ok a, s') → k a s' = k' a s') : x >>= k = x >>= k' := by
  funext s
  rw [M.bind_apply, M.bind_apply]
  rcases hx : x s with _ | ⟨_ | a, s'⟩
  · rfl
  · rfl
  · exact h s a s' hx

/-- Every normal result of `x` satisfies `Q`. -/
@[expose] def M.Returns (x : M σ ε κ α) (Q : α → Prop) : Prop :=
  ∀ s a s', x s = some (.ok a, s') → Q a

/-- `pure a` returns `a`. -/
theorem M.Returns.pure {a : α} {Q : α → Prop} (h : Q a) : M.Returns (Pure.pure a : M σ ε κ α) Q :=
  fun _ _ _ e => by cases e; exact h

/-- An exception returns nothing. -/
private theorem M.Returns.throw {e : Exit ε κ} {Q : α → Prop} : M.Returns (throw e : M σ ε κ α) Q :=
  fun _ _ _ h => by cases h

/-- `M.stuck` returns nothing. -/
theorem M.Returns.stuck {Q : α → Prop} : M.Returns (M.stuck : M σ ε κ α) Q :=
  M.Returns.throw

/-- A `bind` returns what its continuation returns. -/
theorem M.Returns.bind {x : M σ ε κ α} {k : α → M σ ε κ β} {Q : β → Prop}
    (h : ∀ a, M.Returns (k a) Q) : M.Returns (x >>= k) Q := by
  intro s b s' hb
  rw [M.bind_apply] at hb
  rcases hx : x s with _ | ⟨_ | a, s1⟩ <;> rw [hx] at hb
  · cases hb
  · cases hb
  · exact h a s1 b s' hb

/-- A map returns the image of what its argument returns. -/
private theorem M.Returns.map {x : M σ ε κ α} {g : α → β} {Q : β → Prop} (h : ∀ a, Q (g a)) :
    M.Returns (g <$> x) Q := by
  rw [map_eq_pure_bind]
  exact M.Returns.bind fun a => M.Returns.pure (h a)

/-- A finished run of a `bind`: an exception of the first computation, or a normal result of it
    followed by a finished run of the continuation. -/
theorem M.bind_eq_some {x : M σ ε κ α} {k : α → M σ ε κ β} {s : σ}
    {r : Except (Exit ε κ) β × σ} (h : (x >>= k) s = some r) :
    (∃ e s1, x s = some (.error e, s1) ∧ r = (.error e, s1)) ∨
      ∃ a s1, x s = some (.ok a, s1) ∧ k a s1 = some r := by
  rw [M.bind_apply] at h
  rcases hx : x s with _ | ⟨_ | a, s1⟩ <;> rw [hx] at h
  · cases h
  · cases h
    exact .inl ⟨_, _, rfl, rfl⟩
  · exact .inr ⟨a, s1, rfl, h⟩

/-- `M.stuck` absorbs its continuation. -/
private theorem M.stuck_bind (k : α → M σ ε κ β) : (M.stuck >>= k) = M.stuck := rfl

end

end -- public section

end Strata.Semantics.Monadic
