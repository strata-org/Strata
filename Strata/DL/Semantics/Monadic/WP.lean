/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Iter

/-! # Weakest preconditions and Hoare triples

`wp c post epost s` reads the three outcomes of `c s`. `EPost` has the shape of `Std.WP`'s
exception postconditions for `M`, and `wp` and `Triple` take `Std.WP`'s argument order. The
partial and total weakest preconditions of `iter f` are the greatest and least fixpoints
`wpPartial` and `wpTotal` of one step's reading.

Key definitions: `EPost`, `wp`, `Triple`, `wpPartial`, `wpTotal`, `TriplePartial`,
`TripleTotal`. Key theorems: the `wp_*` rules, `Triple.bind`, `wp_iter_iff_wpPartial`,
`wp_iter_iff_wpTotal`, `TriplePartial.of_invariant`, `TripleTotal.of_variant`,
`Triple.iter_partial`, `Triple.iter_total`.
-/

namespace Strata.Semantics.Monadic

public section

universe u

/-- Exception postconditions: a condition on each exit and its final state, then a divergence
    condition. -/
abbrev EPost (σ ε κ : Type u) : Type u := (Exit ε κ → σ → Prop) × (PUnit.{u+1} → Prop)
/-- Total correctness: every exit and divergence is refused. -/
@[expose] def EPost.total {σ ε κ : Type u} : EPost σ ε κ := (fun _ _ => False, fun _ => False)
/-- Partial correctness: the exits satisfying `bad` are refused, and divergence is allowed. -/
@[expose] def EPost.partial {σ ε κ : Type u} (bad : Exit ε κ → Prop) : EPost σ ε κ :=
  (fun e _ => ¬ bad e, fun _ => True)
/-- Partial correctness that refuses exactly the rejected checks. -/
@[expose] def EPost.noFail {σ ε κ : Type u} : EPost σ ε κ :=
  EPost.partial (fun e => ∃ c, e = .failed c)

/-- The weakest precondition of `c`: a normal return meets `post`, an exit `e` meets
    `epost.1 e`, and divergence meets `epost.2 ⟨⟩`. -/
@[expose] def wp {σ ε κ α : Type u} (c : M σ ε κ α) (post : α → σ → Prop) (epost : EPost σ ε κ) :
    σ → Prop := fun s =>
  match c s with
  | none => epost.2 ⟨⟩
  | some (.error e, s') => epost.1 e s'
  | some (.ok a, s') => post a s'

/-- Every state satisfying `pre` satisfies the weakest precondition of `c`. -/
structure Triple {σ ε κ α : Type u} (c : M σ ε κ α) (pre : σ → Prop) (post : α → σ → Prop)
    (epost : EPost σ ε κ) : Prop where
  /-- `pre` implies the weakest precondition. -/
  le_wp : ∀ s, pre s → wp c post epost s

/-- The partial weakest precondition of `iter f` from `a`: the greatest fixpoint of one step's
    reading, which infinite runs satisfy. -/
@[expose] def wpPartial {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) (post : β → σ → Prop)
    (epost : EPost σ ε κ) (a : α) (s : σ) : Prop :=
  match f a s with
  | none => epost.2 ⟨⟩
  | some (.error e, s') => epost.1 e s'
  | some (.ok (.inl a'), s') => wpPartial f post epost a' s'
  | some (.ok (.inr b), s') => post b s'
coinductive_fixpoint

/-- The total weakest precondition of `iter f` from `a`: the least fixpoint of one step's
    reading, which only finite runs satisfy. -/
@[expose] def wpTotal {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) (post : β → σ → Prop)
    (epost : EPost σ ε κ) (a : α) (s : σ) : Prop :=
  match f a s with
  | none => epost.2 ⟨⟩
  | some (.error e, s') => epost.1 e s'
  | some (.ok (.inl a'), s') => wpTotal f post epost a' s'
  | some (.ok (.inr b), s') => post b s'
inductive_fixpoint

/-- Every start satisfying `pre` satisfies the partial weakest precondition of `iter f`. -/
@[expose] def TriplePartial {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) (pre : α → σ → Prop)
    (post : β → σ → Prop) (epost : EPost σ ε κ) : Prop :=
  ∀ a s, pre a s → wpPartial f post epost a s
/-- Every start satisfying `pre` satisfies the total weakest precondition of `iter f`. -/
@[expose] def TripleTotal {σ ε κ α β : Type u} (f : α → M σ ε κ (α ⊕ β)) (pre : α → σ → Prop)
    (post : β → σ → Prop) (epost : EPost σ ε κ) : Prop :=
  ∀ a s, pre a s → wpTotal f post epost a s

section
variable {σ ε κ α β : Type u}

/-- `wp` of `pure a` is `post a`. -/
theorem wp_pure (a : α) (post : α → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp (pure a : M σ ε κ α) post epost s = post a s := rfl

/-- `wp` of a `bind` is `wp` of the first computation for the `wp` of the continuation. -/
theorem wp_bind (c : M σ ε κ α) (k : α → M σ ε κ β) (post : β → σ → Prop) (epost : EPost σ ε κ)
    (s : σ) :
    wp (c >>= k) post epost s = wp c (fun a => wp (k a) post epost) epost s := by
  unfold wp
  rw [M.bind_apply]
  rcases c s with _ | ⟨_ | a, s'⟩ <;> rfl

/-- `wp` of `throw e` is the exit condition at `e`. -/
theorem wp_throw (e : Exit ε κ) (post : α → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp (throw e : M σ ε κ α) post epost s = epost.1 e s := rfl

/-- `wp` of `get` reads the state. -/
theorem wp_get (post : σ → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp (get : M σ ε κ σ) post epost s = post s s := rfl

/-- `wp` of `set s'` is `post` at the new state. -/
theorem wp_set (s' : σ) (post : PUnit → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp (set s' : M σ ε κ PUnit) post epost s = post ⟨⟩ s' := rfl

/-- `wp` of `M.diverge` is the divergence condition. -/
theorem wp_diverge (post : α → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp (M.diverge : M σ ε κ α) post epost s = epost.2 ⟨⟩ := rfl

/-- `wp` of `M.check ok c` is `post` when `ok` holds, and the exit condition at `failed c`
    otherwise. -/
theorem wp_check (ok : Bool) (c : κ) (post : PUnit → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp (M.check ok c : M σ ε κ PUnit) post epost s =
      if ok then post ⟨⟩ s else epost.1 (.failed c) s := by
  cases ok <;> rfl

/-- `wp` of `M.assume ok c` is `post` when `ok` holds, and the exit condition at `blocked c`
    otherwise. -/
theorem wp_assume (ok : Bool) (c : κ) (post : PUnit → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp (M.assume ok c : M σ ε κ PUnit) post epost s =
      if ok then post ⟨⟩ s else epost.1 (.blocked c) s := by
  cases ok <;> rfl

/-- `wp` is monotone in the postcondition, the exit condition and the divergence condition. -/
theorem wp_mono {c : M σ ε κ α} {post post' : α → σ → Prop} {epost epost' : EPost σ ε κ}
    (hpost : ∀ a s, post a s → post' a s) (hexit : ∀ e s, epost.1 e s → epost'.1 e s)
    (hdv : epost.2 ⟨⟩ → epost'.2 ⟨⟩) (s : σ) :
    wp c post epost s → wp c post' epost' s := by
  unfold wp
  rcases c s with _ | ⟨_ | a, s'⟩
  · exact hdv
  · exact hexit _ _
  · exact hpost _ _

/-- Sequencing: a triple for `c` with midcondition `mid` and a triple for every continuation
    give a triple for `c >>= k`. -/
theorem Triple.bind {c : M σ ε κ α} {k : α → M σ ε κ β} {pre : σ → Prop} {mid : α → σ → Prop}
    {post : β → σ → Prop} {epost : EPost σ ε κ}
    (hc : Triple c pre mid epost) (hk : ∀ a, Triple (k a) (mid a) post epost) :
    Triple (c >>= k) pre post epost :=
  ⟨fun s hs => (wp_bind c k post epost s).symm ▸
    wp_mono (fun a s h => (hk a).le_wp s h) (fun _ _ h => h) id s (hc.le_wp s hs)⟩

/-- One step of `wpPartial`, as a case split on the outcome of the step function. -/
private theorem wpPartial_unfold (f : α → M σ ε κ (α ⊕ β)) (post : β → σ → Prop)
    (epost : EPost σ ε κ) (a : α) (s : σ) :
    wpPartial f post epost a s = match f a s with
      | none => epost.2 ⟨⟩
      | some (.error e, s') => epost.1 e s'
      | some (.ok (.inl a'), s') => wpPartial f post epost a' s'
      | some (.ok (.inr b), s') => post b s' := wpPartial.eq_1 ..

/-- `wp` of `iter f a`, unfolded by one step of `f`. -/
theorem wp_iter_eq (f : α → M σ ε κ (α ⊕ β)) (post : β → σ → Prop) (epost : EPost σ ε κ)
    (a : α) (s : σ) :
    wp (iter f a) post epost s = match f a s with
      | none => epost.2 ⟨⟩
      | some (.error e, s') => epost.1 e s'
      | some (.ok (.inl a'), s') => wp (iter f a') post epost s'
      | some (.ok (.inr b), s') => post b s' := by
  unfold wp
  rw [iter_unfold]
  rcases f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rfl

/-- On a start from which some fuelled run finishes, `wp` of `iter` agrees with every predicate
    that satisfies the one-step unfolding equation of `wp` of `iter`. -/
private theorem wp_iter_of_fuel {f : α → M σ ε κ (α ⊕ β)} {post : β → σ → Prop}
    {epost : EPost σ ε κ} {P : α → σ → Prop}
    (hP : ∀ a s, P a s = match f a s with
      | none => epost.2 ⟨⟩
      | some (.error e, s') => epost.1 e s'
      | some (.ok (.inl a'), s') => P a' s'
      | some (.ok (.inr b), s') => post b s')
    {n : Nat} {a : α} {s : σ} {r : Except (Exit ε κ) β × σ} (hn : iterFuel f n a s = some r) :
    wp (iter f a) post epost s ↔ P a s := by
  induction n generalizing a s with
  | zero => cases hn
  | succ n ih =>
    rw [iterFuel_succ] at hn
    rw [wp_iter_eq, hP]
    rcases hf : f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rw [hf] at hn
    exact ih hn

/-- When divergence is allowed, `wp` of `iter f a` is the partial weakest precondition. -/
theorem wp_iter_iff_wpPartial (f : α → M σ ε κ (α ⊕ β)) (post : β → σ → Prop) (epost : EPost σ ε κ)
    (hdv : epost.2 ⟨⟩) (a : α) (s : σ) :
    wp (iter f a) post epost s ↔ wpPartial f post epost a s := by
  refine ⟨fun h => wpPartial.coinduct f post epost (fun a s => wp (iter f a) post epost s) ?_ a s h,
    fun h => ?_⟩
  · intro a s h
    rw [wp_iter_eq] at h
    exact h
  · cases hi : iter f a s with
    | none => unfold wp; rw [hi]; exact hdv
    | some r =>
      obtain ⟨n, hn⟩ := (iter_eq_some_iff f a s r).1 hi
      exact (wp_iter_of_fuel (wpPartial_unfold f post epost) hn).2 h

/-- The total weakest precondition implies `wp` of `iter f a`. -/
private theorem wp_iter_of_wpTotal {f : α → M σ ε κ (α ⊕ β)} {post : β → σ → Prop}
    {epost : EPost σ ε κ} {a : α} {s : σ} (h : wpTotal f post epost a s) :
    wp (iter f a) post epost s := by
  refine wpTotal.induct f post epost (fun a s => wp (iter f a) post epost s) ?_ a s h
  intro a s h
  rw [wp_iter_eq]
  exact h

/-- When divergence is refused, `wp` of `iter f a` is the total weakest precondition. -/
theorem wp_iter_iff_wpTotal (f : α → M σ ε κ (α ⊕ β)) (post : β → σ → Prop) (epost : EPost σ ε κ)
    (hdv : ¬ epost.2 ⟨⟩) (a : α) (s : σ) :
    wp (iter f a) post epost s ↔ wpTotal f post epost a s := by
  refine ⟨fun h => ?_, wp_iter_of_wpTotal⟩
  cases hi : iter f a s with
  | none => unfold wp at h; rw [hi] at h; exact absurd h hdv
  | some r =>
    obtain ⟨n, hn⟩ := (iter_eq_some_iff f a s r).1 hi
    exact (wp_iter_of_fuel (wpTotal.eq_1 f post epost) hn).1 h

/-- `wp` of a computation returning a sum, as a case split on its outcome. -/
theorem wp_step_eq (c : M σ ε κ (α ⊕ β)) (Q : α ⊕ β → σ → Prop) (epost : EPost σ ε κ) (s : σ) :
    wp c Q epost s = match c s with
      | none => epost.2 ⟨⟩
      | some (.error e, s') => epost.1 e s'
      | some (.ok (.inl a'), s') => Q (.inl a') s'
      | some (.ok (.inr b), s') => Q (.inr b) s' := by
  unfold wp
  rcases c s with _ | ⟨_ | (_ | _), s'⟩ <;> rfl

/-- Partial correctness of `iter f` from an invariant `I` that every step preserves. -/
theorem TriplePartial.of_invariant (f : α → M σ ε κ (α ⊕ β)) (I : α → σ → Prop)
    (post : β → σ → Prop)
    (epost : EPost σ ε κ)
    (hstep : ∀ a, Triple (f a) (I a)
      (fun x s => match x with | .inl a' => I a' s | .inr b => post b s) epost) :
    TriplePartial f I post epost := by
  refine wpPartial.coinduct f post epost I fun a s h => ?_
  have hw := (hstep a).le_wp s h
  rw [wp_step_eq] at hw
  exact hw

/-- Total correctness of `iter f` from an invariant `I` that every step preserves while
    strictly decreasing the measure `μ`. -/
theorem TripleTotal.of_variant (f : α → M σ ε κ (α ⊕ β)) (I : α → σ → Prop) (μ : α → σ → Nat)
    (post : β → σ → Prop) (epost : EPost σ ε κ)
    (hstep : ∀ a n, Triple (f a) (fun s => I a s ∧ μ a s = n)
      (fun x s => match x with | .inl a' => I a' s ∧ μ a' s < n | .inr b => post b s) epost) :
    TripleTotal f I post epost := by
  intro a s h
  induction hn : μ a s using Nat.strongRecOn generalizing a s with
  | _ n ih =>
    have hw := (hstep a n).le_wp s ⟨h, hn⟩
    rw [wp_step_eq] at hw
    rw [wpTotal.eq_1]
    rcases hf : f a s with _ | ⟨_ | (_ | _), s'⟩ <;> rw [hf] at hw
    · exact hw
    · exact hw
    · exact ih _ hw.2 _ _ hw.1 rfl
    · exact hw

/-- A partial triple for the step function, with divergence allowed, is a triple for `iter f a`. -/
theorem Triple.iter_partial (f : α → M σ ε κ (α ⊕ β)) (I : α → σ → Prop) (post : β → σ → Prop)
    (epost : EPost σ ε κ) (hdv : epost.2 ⟨⟩) (h : TriplePartial f I post epost) (a : α) :
    Triple (iter f a) (I a) post epost :=
  ⟨fun s hs => (wp_iter_iff_wpPartial f post epost hdv a s).2 (h a s hs)⟩

/-- A total triple for the step function is a triple for `iter f a`. -/
theorem Triple.iter_total (f : α → M σ ε κ (α ⊕ β)) (I : α → σ → Prop) (post : β → σ → Prop)
    (epost : EPost σ ε κ) (h : TripleTotal f I post epost) (a : α) :
    Triple (iter f a) (I a) post epost :=
  ⟨fun s hs => wp_iter_of_wpTotal (h a s hs)⟩

end


/-! ## The `WP` interpretation and the primitive spec lemmas

`WP` has the shape of Lean 4.35's `Std.WP.WP`: a program type with its value, assertion and
exception-postcondition types, and a weakest-precondition transformer. `M` is interpreted by `wp`.
The spec lemmas below are stated backwards, `PRE → wp c post epost s`, one per primitive of `M`:
`pure`, `bind`, `map`, `seqRight`, the exits, `M.check`, `M.assume`, `M.ofOption`, and the state
operations. The `_havoc` variants of `set` and `modify` forget the written state; they are sound for
every postcondition and suit monad states that later code reads only as an arbitrary value. -/

/-- A weakest-precondition interpretation of the program type `Prog`, in the shape of
    `Std.WP.WP`. -/
class WP (Prog : Type u) (Value : outParam (Type u)) (Pred : outParam (Type u))
    (EPred : outParam (Type u)) where
  /-- The weakest precondition of a program for a postcondition and an exception
      postcondition. -/
  wp : Prog → (Value → Pred) → EPred → Pred

/-- `M` is interpreted by `wp`. -/
instance instWPM {σ ε κ α : Type u} : WP (M σ ε κ α) α (σ → Prop) (EPost σ ε κ) where
  wp c post epost := Strata.Semantics.Monadic.wp c post epost

section Specs
variable {σ ε κ α β : Type u} {post : α → σ → Prop} {E : EPost σ ε κ} {s : σ}

/-- The `WP` interpretation of `M` is `wp`. -/
private theorem WP.wp_eq (c : M σ ε κ α) (post : α → σ → Prop) (epost : EPost σ ε κ) :
    WP.wp c post epost = Strata.Semantics.Monadic.wp c post epost := rfl

/-- `pure a` meets `post` when `post a` holds. -/
theorem wp_spec_pure {a : α} (h : post a s) : wp (pure a : M σ ε κ α) post E s := h

/-- `x >>= k` meets `post` when `x` meets `wp` of every continuation. -/
theorem wp_spec_bind {x : M σ ε κ β} {k : β → M σ ε κ α}
    (h : wp x (fun b => wp (k b) post E) E s) : wp (x >>= k) post E s :=
  (wp_bind x k post E s).symm ▸ h

/-- `g <$> x` meets `post` when `x` meets `post ∘ g`. -/
theorem wp_spec_map {x : M σ ε κ β} {g : β → α} (h : wp x (fun b => post (g b)) E s) :
    wp (g <$> x) post E s := by
  show wp (x >>= fun b => pure (g b)) post E s
  exact wp_spec_bind h

/-- `x *> y` meets `post` when `x` meets `wp` of `y`. -/
theorem wp_spec_seqRight {x : M σ ε κ β} {y : M σ ε κ α} (h : wp x (fun _ => wp y post E) E s) :
    wp (x *> y) post E s := by
  show wp (x >>= fun _ => y) post E s
  exact wp_spec_bind h

/-- `throw e` meets every postcondition when the exit condition holds at `e`. -/
theorem wp_spec_throw {e : Exit ε κ} (h : E.1 e s) : wp (throw e : M σ ε κ α) post E s := h

/-- `M.stuck` meets every postcondition when `stuck` is allowed. -/
theorem wp_spec_stuck (h : E.1 .stuck s) : wp (M.stuck : M σ ε κ α) post E s := h

/-- `M.raise e` meets every postcondition when `lang e` is allowed. -/
theorem wp_spec_raise {e : ε} (h : E.1 (.lang e) s) : wp (M.raise e : M σ ε κ α) post E s := h

/-- `M.diverge` meets every postcondition when divergence is allowed. -/
theorem wp_spec_diverge (h : E.2 ⟨⟩) : wp (M.diverge : M σ ε κ α) post E s := h

/-- `M.check ok c` continues when `ok` holds and ends with `failed c` otherwise. -/
theorem wp_spec_check {ok : Bool} {c : κ} {post : PUnit → σ → Prop}
    (h : (ok = true → post ⟨⟩ s) ∧ (ok = false → E.1 (.failed c) s)) :
    wp (M.check ok c : M σ ε κ PUnit) post E s := by
  cases ok
  · exact h.2 rfl
  · exact h.1 rfl

/-- `M.assume ok c` continues when `ok` holds and ends with `blocked c` otherwise. -/
theorem wp_spec_assume {ok : Bool} {c : κ} {post : PUnit → σ → Prop}
    (h : (ok = true → post ⟨⟩ s) ∧ (ok = false → E.1 (.blocked c) s)) :
    wp (M.assume ok c : M σ ε κ PUnit) post E s := by
  cases ok
  · exact h.2 rfl
  · exact h.1 rfl

/-- `M.ofOption o` returns the value of `o`, and is `stuck` at `none`. -/
theorem wp_spec_ofOption {o : Option α}
    (h : (∀ a, o = some a → post a s) ∧ (o = none → E.1 .stuck s)) :
    wp (M.ofOption o : M σ ε κ α) post E s := by
  cases o
  · exact h.2 rfl
  · exact h.1 _ rfl

/-- `get` returns the state. -/
theorem wp_spec_get {post : σ → σ → Prop} (h : post s s) : wp (get : M σ ε κ σ) post E s := h

/-- `getThe σ` returns the state. -/
theorem wp_spec_getThe {post : σ → σ → Prop} (h : post s s) :
    wp (getThe σ : M σ ε κ σ) post E s := h

/-- `set s₀` makes `s₀` the state. -/
theorem wp_spec_set {s₀ : σ} {post : PUnit → σ → Prop} (h : post ⟨⟩ s₀) :
    wp (set s₀ : M σ ε κ PUnit) post E s := h

/-- `modify g` applies `g` to the state. -/
theorem wp_spec_modify {g : σ → σ} {post : PUnit → σ → Prop} (h : post ⟨⟩ (g s)) :
    wp (modify g : M σ ε κ PUnit) post E s := h

/-- `modifyGet g` returns the first component of `g s` and makes the second the state. -/
theorem wp_spec_modifyGet {g : σ → α × σ} (h : post (g s).1 (g s).2) :
    wp (modifyGet g : M σ ε κ α) post E s := h

/-- `set s₀` meets `post` when `post` holds in every state. -/
theorem wp_spec_set_havoc {s₀ : σ} {post : PUnit → σ → Prop} (h : ∀ s', post ⟨⟩ s') :
    wp (set s₀ : M σ ε κ PUnit) post E s := h _

/-- `modify g` meets `post` when `post` holds in every state. -/
theorem wp_spec_modify_havoc {g : σ → σ} {post : PUnit → σ → Prop} (h : ∀ s', post ⟨⟩ s') :
    wp (modify g : M σ ε κ PUnit) post E s := h _

/-- The demonic rule for a computation read as an opaque choice: every result, every exit and
    divergence must be allowed. -/
theorem wp_spec_havoc {c : M σ ε κ α}
    (h : (∀ a s', post a s') ∧ (∀ e s', E.1 e s') ∧ E.2 ⟨⟩) : wp c post E s := by
  unfold wp
  rcases c s with _ | ⟨_ | a, s'⟩
  · exact h.2.2
  · exact h.2.1 _ _
  · exact h.1 _ _

end Specs

end -- public section

end Strata.Semantics.Monadic
