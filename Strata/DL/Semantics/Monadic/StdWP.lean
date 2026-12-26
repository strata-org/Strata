/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Spec
public import Std.WP
public import Std.Tactic.Do

/-! # The framework monad in Lean's `Std.WP` weakest preconditions

`M σ ε κ` is `ExceptT (Exit ε κ) (StateT σ Option)`, so the transformer instances of `Std.WP`
give it a `WPMonad` instance with assertions `σ → Prop` and exception postconditions
`(Exit ε κ → σ → Prop) × (Unit → Prop)`: a condition on each exit and its final state, then a
divergence condition. `EPost.toStd` reads the framework's exception postconditions in that shape,
and the framework's `wp` is `Std.WP.wp` of that reading (`wp_eq_stdWP`), so a certificate proved
with Lean's `vcgen` is a proof of the framework's `wp`.

The `@[spec]` lemmas read the framework's primitives for `vcgen`: `M.check`, `M.assume`,
`M.ofOption`, `M.stuck`, `M.raise`, `M.diverge`; `set` and `modify` forgetting the state they
write (`StdSpec.set_havoc`, `StdSpec.modify_havoc`, passed explicitly, not registered); and `iter`
through an invariant of type `IterInv f a` (`StdSpec.iter_inv`), tagged `@[spec_invariant_type]`
so that `vcgen` returns it as an invariant goal of the caller, who assigns it.
-/

namespace Strata.Semantics.Monadic

public section

open Lean.Order Std.WP

universe u

/-- The framework's exception postcondition as an exception postcondition of `Std.WP` for `M`:
    the exit condition, then the divergence condition. -/
@[expose] def EPost.toStd {σ ε κ : Type u} (E : EPost σ ε κ) :
    (Exit ε κ → σ → Prop) × (Unit → Prop) :=
  (E.1, fun _ => E.2 ⟨⟩)

section
variable {σ ε κ α β : Type u}

/-- The weakest precondition of `Std.WP` on `M`, unfolded: the three outcomes of `c s`. -/
private theorem stdWP_apply (c : M σ ε κ α) (post : α → σ → Prop)
    (E : (Exit ε κ → σ → Prop) × (Unit → Prop)) (s : σ) :
    Std.WP.wp c post E s = match c s with
      | none => E.2 ()
      | some (.error e, s') => E.1 e s'
      | some (.ok a, s') => post a s' := by
  rw [ExceptT.wp_apply_eq, StateT.wp_apply_eq]
  change Std.WP.wp (c s) _ _ = _
  rcases c s with _ | ⟨_ | a, s'⟩ <;> rfl

/-- The framework's `wp` of `c` is `Std.WP.wp` of `c` for the same postcondition and the reading
    `EPost.toStd` of the exception postcondition. -/
theorem wp_eq_stdWP (c : M σ ε κ α) (post : α → σ → Prop) (E : EPost σ ε κ) (s : σ) :
    wp c post E s = Std.WP.wp c post E.toStd s := by
  rw [stdWP_apply]; rfl

/-- A `Std.WP` triple on `M` from the outcomes of `c` at every state meeting `pre`. -/
theorem StdTriple.ofApply {c : M σ ε κ α} {pre : σ → Prop} {post : α → σ → Prop}
    {E : (Exit ε κ → σ → Prop) × (Unit → Prop)}
    (h : ∀ s, pre s → match c s with
      | none => E.2 ()
      | some (.error e, s') => E.1 e s'
      | some (.ok a, s') => post a s') :
    Std.WP.Triple c pre post E :=
  Std.WP.Triple.iff.mpr fun s hs => (stdWP_apply c post E s).symm ▸ h s hs

end

section Spec
variable {σ ε κ α β : Type u} {post : α → σ → Prop}
  {E : (Exit ε κ → σ → Prop) × (Unit → Prop)}

/-- `M.check ok c` continues when `ok` holds and ends with `failed c` otherwise. -/
@[spec] theorem StdSpec.check (ok : Bool) (c : κ) {post : PUnit → σ → Prop} :
    Std.WP.Triple (M.check ok c : M σ ε κ PUnit)
      ((⌜ok = true⌝ ⇨ post ⟨⟩) ⊓ (⌜ok = false⌝ ⇨ E.1 (.failed c))) post E :=
  StdTriple.ofApply fun s h => by
    simp only [meet_apply, himp_apply, CompleteLattice.ofProp_apply_1, meet_prop_eq_and,
      himp_prop_eq_imp] at h
    cases ok
    · exact h.2 rfl
    · exact h.1 rfl

/-- `M.assume ok c` continues when `ok` holds and ends with `blocked c` otherwise. -/
@[spec] theorem StdSpec.assume (ok : Bool) (c : κ) {post : PUnit → σ → Prop} :
    Std.WP.Triple (M.assume ok c : M σ ε κ PUnit)
      ((⌜ok = true⌝ ⇨ post ⟨⟩) ⊓ (⌜ok = false⌝ ⇨ E.1 (.blocked c))) post E :=
  StdTriple.ofApply fun s h => by
    simp only [meet_apply, himp_apply, CompleteLattice.ofProp_apply_1, meet_prop_eq_and,
      himp_prop_eq_imp] at h
    cases ok
    · exact h.2 rfl
    · exact h.1 rfl

/-- `M.ofOption o` returns the value of `o`, and is stuck when there is none. -/
@[spec] theorem StdSpec.ofOption (o : Option α) :
    Std.WP.Triple (M.ofOption o : M σ ε κ α)
      ((⨅ a, ⌜o = some a⌝ ⇨ post a) ⊓ (⌜o = none⌝ ⇨ E.1 .stuck)) post E :=
  StdTriple.ofApply fun s h => by
    simp only [meet_apply, himp_apply, CompleteLattice.ofProp_apply_1, meet_prop_eq_and,
      himp_prop_eq_imp, iInf_apply, iInf_prop_eq_forall] at h
    cases o with
    | none => exact h.2 rfl
    | some a => exact h.1 a rfl

/-- `M.stuck` ends with `stuck`. -/
@[spec] theorem StdSpec.stuck :
    Std.WP.Triple (M.stuck : M σ ε κ α) (E.1 .stuck) post E :=
  StdTriple.ofApply fun _ h => h

/-- `M.raise e` ends with the language exception `e`. -/
@[spec] theorem StdSpec.raise (e : ε) :
    Std.WP.Triple (M.raise e : M σ ε κ α) (E.1 (.lang e)) post E :=
  StdTriple.ofApply fun _ h => h

/-- `M.diverge` diverges. -/
@[spec] theorem StdSpec.diverge :
    Std.WP.Triple (M.diverge : M σ ε κ α) ⌜E.2 ()⌝ post E :=
  StdTriple.ofApply fun s h => (CompleteLattice.ofProp_apply_1 _ s ▸ h :)

/-- `set s₀` meets `post` when `post` holds in every state: the state it writes is forgotten. -/
theorem StdSpec.set_havoc (s₀ : σ) {post : PUnit → σ → Prop} :
    Std.WP.Triple (set s₀ : M σ ε κ PUnit) (⨅ s', fun _ => post ⟨⟩ s') post E :=
  StdTriple.ofApply fun s h => by
    simp only [iInf_apply, iInf_prop_eq_forall] at h
    exact h s₀

/-- `modify g` meets `post` when `post` holds in every state: the state it writes is
    forgotten. -/
theorem StdSpec.modify_havoc (g : σ → σ) {post : PUnit → σ → Prop} :
    Std.WP.Triple (modify g : M σ ε κ PUnit) (⨅ s', fun _ => post ⟨⟩ s') post E :=
  StdTriple.ofApply fun s h => by
    simp only [iInf_apply, iInf_prop_eq_forall] at h
    exact h (g s)

/-- The invariant of an `iter f a` occurrence, a predicate on the configurations and the states:
    `vcgen` returns a goal of this type for the caller to assign. -/
@[spec_invariant_type, expose] def IterInv (_f : α → M σ ε κ (α ⊕ β)) (_a : α) : Type u :=
  α → σ → Prop

/-- **Iteration, partial correctness.** An invariant `I` that every step preserves gives `iter f a`
    from a state meeting `I a`, when divergence is allowed. -/
@[spec] theorem StdSpec.iter_inv (f : α → M σ ε κ (α ⊕ β)) (a : α) {post : β → σ → Prop}
    (I : IterInv f a) (hdv : E.2 ())
    (hstep : ∀ a', Std.WP.Triple (f a') (I a') (fun r => match r with
      | .inl a'' => I a'' | .inr b => post b) E) :
    Std.WP.Triple (iter f a) (I a) post E := by
  refine Std.WP.Triple.iff.mpr fun s hs => ?_
  have hE : E = EPost.toStd (E.1, fun _ => E.2 ()) := rfl
  rw [hE, ← wp_eq_stdWP]
  refine wp_spec_iter_inv f I hdv (fun a' s' h => ?_) hs
  have hw := Std.WP.Triple.iff.mp (hstep a') s' h
  rw [hE, ← wp_eq_stdWP] at hw
  exact wp_mono (fun r _ hr => by cases r <;> exact hr) (fun _ _ h => h) id s' hw

/-- One unrolling of `iter f a`: run `f a`, then iterate again from a continuing result or return
    a finished one. Passed to `vcgen` as an unfold equation to step an iteration without an
    invariant. -/
theorem iter_eq_bind (f : α → M σ ε κ (α ⊕ β)) (a : α) :
    iter f a = (f a >>= fun r => match r with
      | .inl a' => iter f a'
      | .inr b => pure b) := by
  funext s
  rw [iter_unfold, M.bind_apply]
  rcases f a s with _ | ⟨_ | _ | _, _⟩ <;> rfl

end Spec

end -- public section

end Strata.Semantics.Monadic
