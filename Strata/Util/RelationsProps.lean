/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.Relations
import all Strata.Util.Relations

/-!
# Properties of relations (`RComp`, `ReflTrans`, `ReflTransT`)

## Key theorems

* `RComp.collapse`, `RComp.mono` — composition collapses under transitivity and is monotone
* `IsReflexive.dense` — every reflexive relation is dense
* `ReflTrans_Reflexive`, `ReflTrans_Transitive` — `ReflTrans` is reflexive and transitive
* `ReflTrans.mono` — `ReflTrans` is monotone in its relation
* `reflTransT_to_prop` — the `Type`-valued closure implies the `Prop`-valued one
* `reflTransTraceT_to_prop`, `reflTransTrace_nonempty_T`, and
  `reflTransTrace_to_T` — convert between the `Type`- and `Prop`-valued traced
  closures
* `ReflTransTrace.single` — one step is a traced execution
* `ReflTransTrace.trans` — traced executions compose by chronological trace
  concatenation
* `ReflTransTrace.toReflTrans` — erasing each step's emitted events recovers an
  ordinary reflexive-transitive execution
* `ReflTransTrace.imp` — a traced closure is monotone in its step relation
* `ReflTransTrace.invariant_of_silent_step` — an invariant kept by silent steps holds at
  the end of a run, whose trace is empty
* `ReflTransTrace.last_emit`, `ReflTransTrace.last_step` — a run ends with a step emitting a
  nonempty part of its trace, or with a step into its last configuration
* `ReflTransTraceN.mono`, `reflTransTrace_iff_reflTransTraceN` — a larger bound
  allows more, and a finite traced execution is one within some bound
-/

public section
section Relation
namespace Relations
end Relations

/-- `RComp R₁ R₂` reduces to `R` when `R` is transitive and `R₁, R₂ ⊆ R`. -/
theorem RComp.collapse {A : Type _} {R₁ R₂ R : Relation A} {a c : A}
    (htrans : IsTransitive R)
    (h₁ : ∀ x y, R₁ x y → R x y) (h₂ : ∀ x y, R₂ x y → R x y)
    (h : RComp R₁ R₂ a c) : R a c := by
  obtain ⟨b, hr₁, hr₂⟩ := h
  exact htrans _ _ _ (h₁ _ _ hr₁) (h₂ _ _ hr₂)


/-- `RComp` is monotone in both arguments. -/
theorem RComp.mono {A : Type _} {R₁ R₁' R₂ R₂' : Relation A}
    (h₁ : ∀ x y, R₁ x y → R₁' x y) (h₂ : ∀ x y, R₂ x y → R₂' x y)
    {a c : A} (h : RComp R₁ R₂ a c) : RComp R₁' R₂' a c := by
  obtain ⟨b, hr₁, hr₂⟩ := h
  exact ⟨b, h₁ _ _ hr₁, h₂ _ _ hr₂⟩

@[expose] def IsDense (r : Relation A) : Prop := ∀ a c, r a c → ∃ b, r a b ∧ r b c

/-- Any reflexive relation is dense: split `r a c` at the endpoint `a` using
    `r a a`.  In particular equality is dense, which is why the shared-start
    (`· = ·`) composition combinators need no separate density hypothesis. -/
theorem IsReflexive.dense {A : Type _} {r : Relation A} (h : IsReflexive r) : IsDense r :=
  fun a _c hac => ⟨a, h a, hac⟩


theorem ReflTrans_Reflexive {A : Type _} (r: Relation A):
  IsReflexive (ReflTrans r) := by apply ReflTrans.refl


theorem ReflTrans_Transitive {A : Type _} (r: Relation A):
  IsTransitive (ReflTrans r) := by
  unfold IsTransitive; intros x y z rxy
  induction rxy generalizing z
  case refl => simp
  case step x1 y1 z1 rxy1 ryz1 IH =>
    intros rzz1;
    apply (ReflTrans.step _ y1 _ rxy1 (IH _ rzz1))


theorem reflTransT_to_prop {A : Type _} {r : A → A → Prop} {a b : A} :
    ReflTransT r a b → ReflTrans r a b := by
  intro h; induction h with
  | refl => exact .refl _
  | step _ _ _ hstep _ ih => exact .step _ _ _ hstep ih


/-- One step is a traced execution. -/
theorem ReflTransTrace.single {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {a b : A} {emitted : List E} (h : r a emitted b) : ReflTransTrace r a emitted b := by
  simpa using ReflTransTrace.step _ _ _ _ _ h (.refl _)

/-- Traced executions compose by concatenating their chronological traces. -/
theorem ReflTransTrace.trans {A : Type _} {E : Type _} (r : A → List E → A → Prop)
    {a b c : A} {trace₁ trace₂ : List E}
    (h₁ : ReflTransTrace r a trace₁ b)
    (h₂ : ReflTransTrace r b trace₂ c) :
    ReflTransTrace r a (trace₁ ++ trace₂) c := by
  induction h₁ with
  | refl => simpa using h₂
  | step x emitted y rest z hstep _ ih =>
    simpa [List.append_assoc] using
      (ReflTransTrace.step x emitted y (rest ++ trace₂) c hstep (ih h₂))

/-- Forgetting labels from every step of a traced execution yields an ordinary
reflexive-transitive execution. -/
theorem ReflTransTrace.toReflTrans {A : Type _} {E : Type _}
    {r : A → List E → A → Prop} {u : A → A → Prop}
    (hforget : ∀ a emitted b, r a emitted b → u a b)
    {a b : A} {trace : List E}
    (h : ReflTransTrace r a trace b) : ReflTrans u a b := by
  induction h with
  | refl => exact .refl _
  | step x emitted y _ z hstep _ ih =>
    exact .step x y z (hforget x emitted y hstep) ih

/-- The `Type`-valued traced closure implies the `Prop`-valued one: forget the
step-count structure. -/
theorem reflTransTraceT_to_prop {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {a b : A} {trace : List E} :
    ReflTransTraceT r a trace b → ReflTransTrace r a trace b := by
  intro h; induction h with
  | refl => exact .refl _
  | step _ _ _ _ _ hstep _ ih => exact .step _ _ _ _ _ hstep ih

/-- Every `Prop`-valued traced derivation has a `Type`-valued witness with the
same endpoints and trace (its step count is not observable through `Prop`). -/
theorem reflTransTrace_nonempty_T {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {a b : A} {trace : List E} :
    ReflTransTrace r a trace b → Nonempty (ReflTransTraceT r a trace b) := by
  intro h; induction h with
  | refl => exact ⟨.refl _⟩
  | step _ _ _ _ _ hstep _ ih => exact ih.elim fun rest => ⟨.step _ _ _ _ _ hstep rest⟩

/-- Recover a `Type`-valued traced derivation from a `Prop`-valued one via choice.
`noncomputable`; harmless when the enclosing result is again a `Prop`. -/
noncomputable def reflTransTrace_to_T {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {a b : A} {trace : List E} :
    ReflTransTrace r a trace b → ReflTransTraceT r a trace b :=
  fun h => Classical.choice (reflTransTrace_nonempty_T h)

/-- The reflexive-transitive closure is monotone in the relation. -/
theorem ReflTrans.mono {A : Type _} {r r' : A → A → Prop} (hr : ∀ x y, r x y → r' x y) {a b : A}
    (h : ReflTrans r a b) : ReflTrans r' a b := by
  induction h with
  | refl => exact .refl _
  | step x y z hxy _ ih => exact .step _ _ _ (hr _ _ hxy) ih

/-- A traced closure is monotone in its step relation. -/
theorem ReflTransTrace.imp {A : Type _} {E : Type _} {r r' : A → List E → A → Prop}
    (h : ∀ x evs y, r x evs y → r' x evs y) :
    ∀ {x evs y}, ReflTransTrace r x evs y → ReflTransTrace r' x evs y :=
  (by induction · <;> solve_by_elim)

/-- An invariant that every step from a state satisfying it keeps, emitting nothing, holds
at the end of every traced execution from such a state, and the trace is empty. -/
theorem ReflTransTrace.invariant_of_silent_step {A : Type _} {E : Type _}
    {r : A → List E → A → Prop} {Inv : A → Prop}
    {x y : A} {trace : List E} (hrun : ReflTransTrace r x trace y)
    (hstep : ∀ {x emitted y}, Inv x → r x emitted y → Inv y ∧ emitted = [])
    (hinv : Inv x) :
    Inv y ∧ trace = [] := by
  induction hrun with
  | refl => exact ⟨hinv, rfl⟩
  | step _ _ _ _ _ h _ ih =>
    obtain ⟨hnext, rfl⟩ := hstep hinv h
    obtain ⟨hfinal, rfl⟩ := ih hnext
    exact ⟨hfinal, rfl⟩

/-- A larger bound allows every execution a smaller one does. -/
theorem ReflTransTraceN.mono {A : Type _} {E : Type _} {r : A → List E → A → Prop} {n m : Nat}
    (hnm : n ≤ m) :
    ∀ {x t z}, ReflTransTraceN r n x t z → ReflTransTraceN r m x t z := by
  induction n generalizing m with
  | zero =>
    intro x t z h
    cases m with
    | zero => exact h
    | succ m => exact .inl h
  | succ n ih =>
    intro x t z h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rcases h with h | ⟨emitted, y, rest, hstep, hrest, ht⟩
    · exact .inl h
    · exact .inr ⟨emitted, y, rest, hstep, ih (by omega) hrest, ht⟩

/-- A finite traced execution is one within some bound. -/
theorem reflTransTrace_iff_reflTransTraceN {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {x z : A} {t : List E} :
    ReflTransTrace r x t z ↔ ∃ n, ReflTransTraceN r n x t z := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl, rfl⟩
    | step _ emitted y rest _ hstep _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .inr ⟨emitted, y, rest, hstep, hn, rfl⟩⟩
  · rintro ⟨n, h⟩
    induction n generalizing x t with
    | zero => obtain ⟨rfl, rfl⟩ := h; exact .refl _
    | succ n ih =>
      rcases h with ⟨rfl, rfl⟩ | ⟨emitted, y, rest, hstep, hrest, rfl⟩
      · exact .refl _
      · exact .step _ emitted y rest _ hstep (ih hrest)

/-- A run with a nonempty trace has a last step emitting a nonempty part of it. -/
theorem ReflTransTrace.last_emit {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {a c : A}
    {t : List E} (h : ReflTransTrace r a t c) :
    t = [] ∨ ∃ t₀ b e b', ReflTransTrace r a t₀ b ∧ r b e b' ∧ e ≠ [] ∧ t = t₀ ++ e := by
  induction h with
  | refl => exact .inl rfl
  | step x e₁ y rest z hst hrest ih =>
    rcases ih with rfl | ⟨t₀, b, e, b', hrun, hb, hne, rfl⟩
    · by_cases he : e₁ = []
      · exact .inl (by simp [he])
      · exact .inr ⟨[], x, e₁, y, .refl _, hst, he, by simp⟩
    · exact .inr ⟨e₁ ++ t₀, b, e, b', .step _ _ _ _ _ hst hrun, hb, hne, by simp⟩

/-- A run from `a` to another configuration `c` ends with a step into `c`. -/
theorem ReflTransTrace.last_step {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {a c : A}
    {t : List E} (h : ReflTransTrace r a t c) :
    (a = c ∧ t = []) ∨ ∃ t₀ b e, ReflTransTrace r a t₀ b ∧ r b e c ∧ t = t₀ ++ e := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step x e₁ y rest z hst hrest ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨t₀, b, e, hrun, hb, rfl⟩
    · exact .inr ⟨[], x, e₁, .refl _, hst, by simp⟩
    · exact .inr ⟨e₁ ++ t₀, b, e, .step _ _ _ _ _ hst hrun, hb, by simp⟩

/-- The end of a reflexive-transitive closure is its start or the target of a step. -/
theorem ReflTrans.eq_or_step {A : Type _} {r : A → A → Prop} {x z : A}
    (h : ReflTrans r x z) : z = x ∨ ∃ u, r u z := by
  induction h with
  | refl => exact .inl rfl
  | step x _ _ hxy _ ih =>
    rcases ih with rfl | hu
    · exact .inr ⟨x, hxy⟩
    · exact .inr hu

end Relation
end
