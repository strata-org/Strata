/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.IterCut

/-! # Spec lemmas of iteration and fixpoints, and annotations

The generic VC generator reads an `iter f a` occurrence through an annotation of its step function
`f` (`IterAnn f`, of kind `IterKind`):

- an invariant at every head visit, with divergence allowed (`wp_spec_iter_inv`);
- an invariant and a variant, for total correctness (`wp_spec_iter_var`);
- cut points given as finitely many families of configurations (`shapes`), with an invariant at
  every cut configuration; between cuts the generator unrolls the step function through
  `wpUntil_of_wp` (`wp_spec_iter_cuts`).

An unannotated occurrence is unfolded once (`wp_spec_iter_unfold`). A procedure environment
defined by `partial_fixpoint` meets a partial-correctness spec when one unfolding preserves it,
because such a spec is admissible (`admissible_wp_spec`).

Key definitions: `WPGen`, `IterKind`, `IterKind.keyed`, `IterAnn`. Key theorems:
`wp_spec_iter_inv`, `wp_spec_iter_var`, `wpUntil_of_wp`, `wp_spec_iter_cuts`,
`wp_spec_iter_unfold`, `admissible_wp_spec`.
-/

namespace Strata.Semantics.Monadic

public section

universe u

/-- A VC generator for `c` under the exit reading `epost` (Paul Govereau's `WPGen`): a predicate
    transformer `get` whose precondition implies the weakest precondition of `c` for every
    postcondition. -/
structure WPGen {σ ε κ α : Type u} (c : M σ ε κ α) (epost : EPost σ ε κ) where
  /-- The precondition generated for a postcondition. -/
  get : (α → σ → Prop) → σ → Prop
  /-- The generated precondition implies the weakest precondition. -/
  sound : ∀ post s, get post s → wp c post epost s

/-- The VC generator of a computation whose spec is a backward rule: the rule's premise is the
    generated precondition. -/
@[expose] def WPGen.ofSpec {σ ε κ α : Type u} {c : M σ ε κ α} {epost : EPost σ ε κ}
    (pre : (α → σ → Prop) → σ → Prop) (h : ∀ post s, pre post s → wp c post epost s) :
    WPGen c epost := ⟨pre, h⟩

/-- The VC generator of `x >>= k` from those of `x` and of every continuation. -/
@[expose] def WPGen.bind {σ ε κ α β : Type u} {x : M σ ε κ β} {k : β → M σ ε κ α}
    {epost : EPost σ ε κ} (gx : WPGen x epost) (gk : ∀ b, WPGen (k b) epost) :
    WPGen (x >>= k) epost :=
  ⟨fun post => gx.get fun b => (gk b).get post, fun post s h => wp_spec_bind <|
    wp_mono (fun b s' hb => (gk b).sound post s' hb) (fun _ _ h => h) id s (gx.sound _ s h)⟩

section Iter
variable {σ ε κ α β : Type u} {post : β → σ → Prop} {E : EPost σ ε κ}

/-- **Iteration, partial correctness.** An invariant `I` that holds at the start and that every
    step preserves gives `wp` of `iter f a`, when divergence is allowed. -/
theorem wp_spec_iter_inv (f : α → M σ ε κ (α ⊕ β)) (I : α → σ → Prop) {a : α} {s : σ}
    (hdv : E.2 ⟨⟩)
    (hstep : ∀ a s, I a s → wp (f a) (fun r s' => match r with
      | .inl a' => I a' s' | .inr b => post b s') E s)
    (h0 : I a s) : wp (iter f a) post E s :=
  (Triple.iter_partial f I post E hdv (TriplePartial.of_invariant f I post E fun a =>
    ⟨fun s h => wp_mono (fun r _ hr => by cases r <;> exact hr) (fun _ _ h => h) id s
      (hstep a s h)⟩) a).le_wp s h0

/-- **Iteration, total correctness.** An invariant `I` and a variant `μ` that every continuing
    step strictly decreases give `wp` of `iter f a`. -/
theorem wp_spec_iter_var (f : α → M σ ε κ (α ⊕ β)) (I : α → σ → Prop) (μ : α → σ → Nat)
    {a : α} {s : σ}
    (hstep : ∀ a s n, I a s → μ a s = n → wp (f a) (fun r s' => match r with
      | .inl a' => I a' s' ∧ μ a' s' < n | .inr b => post b s') E s)
    (h0 : I a s) : wp (iter f a) post E s :=
  (Triple.iter_total f I post E (TripleTotal.of_variant f I μ post E fun a n =>
    ⟨fun s h => wp_mono (fun r _ hr => by cases r <;> exact hr) (fun _ _ h => h) id s
      (hstep a s n h.1 h.2)⟩) a).le_wp s h0

/-- One step of `wpUntil` with a Boolean cut test: a continuation at a cut configuration meets
    `J`, and one at any other configuration meets `wpUntil` again. -/
theorem wpUntil_of_wp (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (J : α → σ → Prop)
    {a : α} {s : σ}
    (h : wp (f a) (fun r s' => match r with
      | .inl a' => if cut a' = true then J a' s'
        else wpUntil f (cut · = true) J post E a' s'
      | .inr b => post b s') E s) :
    wpUntil f (cut · = true) J post E a s := by
  rw [wpUntil_eq]
  refine wp_mono (fun r s' hr => ?_) (fun _ _ h => h) id s h
  rcases r with a' | b
  · by_cases hc : cut a' = true
    · exact .inl ⟨hc, by simpa [hc] using hr⟩
    · exact .inr ⟨hc, by simpa [hc] using hr⟩
  · exact hr

/-- **Iteration from cut points.** The cut configurations are covered by finitely many families
    `shapes`; from the start and from every member of a family meeting `J`, the runs reach a cut
    configuration meeting `J` or finish meeting `post`. Divergence must be allowed. -/
theorem wp_spec_iter_cuts (f : α → M σ ε κ (α ⊕ β)) (cut : α → Bool) (J : α → σ → Prop)
    {Θ : Type u} (shapes : List (Θ → α))
    (cover : ∀ a, cut a = true → ∃ sh ∈ shapes, ∃ θ, a = sh θ) {a : α} {s : σ}
    (hdv : E.2 ⟨⟩)
    (hcut : ∀ sh ∈ shapes, ∀ θ s, J (sh θ) s → wpUntil f (cut · = true) J post E (sh θ) s)
    (h0 : wpUntil f (cut · = true) J post E a s) : wp (iter f a) post E s :=
  wp_iter_of_cuts f _ J post E hdv (fun a s hc hJ => by
    obtain ⟨sh, hsh, θ, rfl⟩ := cover a hc
    exact hcut sh hsh θ s hJ) a s h0

/-- An unannotated `iter` occurrence, unfolded by one step. -/
theorem wp_spec_iter_unfold (f : α → M σ ε κ (α ⊕ β)) {a : α} {s : σ}
    (h : wp (f a) (fun r s' => match r with
      | .inl a' => wp (iter f a') post E s' | .inr b => post b s') E s) :
    wp (iter f a) post E s := by
  rw [wp_iter_eq]
  rw [wp_step_eq] at h
  exact h

end Iter

/-- The reading of one `iter` occurrence by the VC generator. -/
inductive IterKind (σ α : Type u) : Type (u + 1) where
  /-- An invariant at every head visit (partial correctness). -/
  | inv (I : α → σ → Prop)
  /-- An invariant and a variant (total correctness). -/
  | var (I : α → σ → Prop) (μ : α → σ → Nat)
  /-- Cut configurations, covered by the families `shapes`, with their invariant `J`. -/
  | cuts (cut : α → Bool) (J : α → σ → Prop) (Θ : Type u) (shapes : List (Θ → α))
      (cover : ∀ a, cut a = true → ∃ sh ∈ shapes, ∃ θ, a = sh θ)

/-- Cut points at the configurations whose first component is one of `keys`, for a carrier of
    pairs: the families are `fun θ => (k, θ.2)` for `k ∈ keys`. -/
@[expose] def IterKind.keyed {σ : Type u} {K : Type} {Θ : Type u} [DecidableEq K]
    (keys : List K) (J : K × Θ → σ → Prop) : IterKind σ (K × Θ) :=
  .cuts (fun a => decide (a.1 ∈ keys)) J (K × Θ) (keys.map fun k θ => (k, θ.2)) fun a h =>
    ⟨fun θ => (a.1, θ.2), List.mem_map.2 ⟨a.1, of_decide_eq_true h, rfl⟩, a, rfl⟩

/-- The annotation of the step function `f` of `iter f` occurrences. -/
class IterAnn {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) where
  /-- How the generator reads the occurrence. -/
  kind : IterKind σ α

section Fix
variable {σ ε κ α : Type u} {E : EPost σ ε κ}

/-- A partial-correctness spec of a family of computations is admissible, so the fixpoint
    induction principle of a `partial_fixpoint` definition proves it of the least fixpoint. -/
theorem admissible_wp_spec {ι : Type u} (pre : ι → (α → σ → Prop) → σ → Prop) (hdv : E.2 ⟨⟩) :
    Lean.Order.admissible
      (fun D : ι → M σ ε κ α => ∀ i post s, pre i post s → wp (D i) post E s) := by
  have hwp : ∀ (c : M σ ε κ α) (q : α → σ → Prop) (s : σ),
      wp c q E s ↔ ∀ r, c s = some r → wp (fun _ => some r : M σ ε κ α) q E s :=
    fun c q s => by
      unfold wp
      cases c s with
      | none => exact ⟨fun _ _ h => (nomatch h), fun _ => hdv⟩
      | some r => exact ⟨fun h _ e => (by cases e; exact h), fun h => h r rfl⟩
  have heq : (fun D : ι → M σ ε κ α => ∀ i post s, pre i post s → wp (D i) post E s) =
      fun D => ∀ i post s, pre i post s → ∀ r, D i s = some r →
        wp (fun _ => some r : M σ ε κ α) post E s := by
    funext D
    exact propext <| forall_congr' fun i => forall_congr' fun post => forall_congr' fun s =>
      imp_congr_right fun _ => hwp _ _ _
  rw [heq]
  apply Lean.Order.admissible_pi_apply
    (P := fun i (Di : M σ ε κ α) => ∀ post s, pre i post s → ∀ r, Di s = some r →
      wp (fun _ => some r : M σ ε κ α) post E s)
  intro i
  apply Lean.Order.admissible_pi
  intro post
  apply Lean.Order.admissible_pi_apply
    (P := fun s (o : Option (Except (Exit ε κ) α × σ)) => pre i post s → ∀ r, o = some r →
      wp (fun _ => some r : M σ ε κ α) post E s)
  intro s
  apply Lean.Order.admissible_pi
  intro _
  apply Lean.Order.admissible_pi
  intro r
  exact Lean.Order.Option.admissible_eq_some _ _

end Fix

end -- public section

end Strata.Semantics.Monadic
