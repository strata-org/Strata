/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.StdWP

/-! # Layered symbolic VC generation with merges

A *symbolic layer* (`SymLayer m`) attaches to a monad `m` with a weakest-precondition
interpretation (Lean's `Std.WP.WPMonad`) a type of *symbolic configurations* `Cfg`: the data a VC
generator keeps about the current program point (state terms, path condition, exit flags).
`Obs c P E` says that the assertion `P` holds at the points that `c` describes, `guard g c`
restricts `c` to the paths on which `g` holds, and `merge g c₁ c₂` is the configuration that
is `c₁` where `g` holds and `c₂` elsewhere (`merge_pos`, `merge_neg`); each layer supplies `merge`
componentwise.

A VC generator runs in continuation-passing style: `LSym x E c K` says that from the configuration
`c`, every run of `x` reaches a configuration `c'` with a result `a` for which the continuation
formula `K a c'` was generated, and that some such instance exists. The rules below are stated
backwards, premise first, like spec lemmas; the premise is the VC that remains. The rule for
`if g then x else y` (`sym_ite`) generates `x`, then `y`, then the continuation **once**, from the
merged configuration and the merged result: VCs stay linear in the number of sequential branches.
Case splitting (`sym_split`) is the path-splitting fallback, which copies the continuation.

Every layer is a monad transformer applied to the layer below: `StateT σ` adds the state as a
configuration component, with SSA naming of written states (`StateT.sym_set`) and the lifting
rule `StateT.sym_lift`; `ExceptT ε` adds an exit flag and an exit value (reach flags), guards the
lifted computations by the flag (`ExceptT.sym_lift`), and reads a guarded throw by
assert-then-assume (`ExceptT.sym_guardThrow`). The lifting rules are the transformer theorems: a
generator sound for `m` gives one sound for `T m`. `Option` is the base, with the path condition.

Key definitions: `SymLayer`, `LSym`. Key theorems: `sym_wp`, `sym_pure`, `sym_bind`,
`sym_bindNamed`, `sym_ite`, `sym_split`, `StateT.sym_get`, `StateT.sym_set`, `StateT.sym_lift`,
`ExceptT.sym_throw`, `ExceptT.sym_guardThrow`, `ExceptT.sym_lift`.
-/

namespace Strata.Semantics.Monadic.Layered

public section

universe u v w w' c

open Lean.Order
open scoped Std.WP
open Std.WP (Assertion WPMonad WP)

open Classical in
/-- The `if` used by merges: a configuration component that is `a` where `g` holds and `b`
    elsewhere. -/
@[expose] noncomputable def cite {α : Sort c} (g : Prop) (a b : α) : α := if g then a else b

/-- `cite` at a condition that holds. -/
theorem cite_pos {α : Sort c} {g : Prop} (h : g) (a b : α) : cite g a b = a := ite_eq_left h

/-- `cite` at a condition that fails. -/
theorem cite_neg {α : Sort c} {g : Prop} (h : ¬g) (a b : α) : cite g a b = b := ite_eq_right h

/-- `cite` at `True`. -/
@[simp] theorem cite_True {α : Sort c} (a b : α) : cite True a b = a := cite_pos trivial a b

/-- `cite` at `False`. -/
@[simp] theorem cite_False {α : Sort c} (a b : α) : cite False a b = b := cite_neg not_false a b

/-- `cite` of two equal components. -/
@[simp] theorem cite_self {α : Sort c} (g : Prop) (a : α) : cite g a a = a := by
  unfold cite; exact ite_self a

/-- A symbolic layer over a monad with a weakest-precondition interpretation: configurations,
    their observation of assertions, restriction to a condition, and merge. -/
class SymLayer (m : Type u → Type v) (Pred : outParam (Type w)) (EPred : outParam (Type w'))
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] where
  /-- Symbolic configurations. -/
  Cfg : Type c
  /-- `P` holds at the points the configuration describes, exits read by `E`. -/
  Obs : Cfg → Pred → EPred → Prop
  /-- Restrict a configuration to the paths on which a condition holds. -/
  guard : Prop → Cfg → Cfg
  /-- The configuration that is the first one where the condition holds, and the second one
      elsewhere. -/
  merge : Prop → Cfg → Cfg → Cfg
  /-- Observation is monotone in the assertion. -/
  obs_mono {k : Cfg} {P P' : Pred} {E : EPred} : P ⊑ P' → Obs k P E → Obs k P' E
  /-- Under a condition that holds, the restricted configuration observes what the
      configuration does. -/
  obs_guard {g : Prop} {k : Cfg} {P : Pred} {E : EPred} : g → Obs (guard g k) P E → Obs k P E
  /-- A merge at a condition that holds is its first configuration. -/
  merge_pos {g : Prop} {a b : Cfg} : g → merge g a b = a
  /-- A merge at a condition that fails is its second configuration. -/
  merge_neg {g : Prop} {a b : Cfg} : ¬g → merge g a b = b

open SymLayer

variable {m : Type u → Type v} {P : Type w} {EP : Type w'} [Monad m] [Assertion P] [Assertion EP]
  [WPMonad m P EP] [SymLayer.{u, v, w, w', c} m P EP]

/-- The generator judgment: from the configuration `k`, the continuation formula `K` was
    generated for some result and configuration, and every run of `x` meets each postcondition
    `Q` that `K` observes. -/
@[expose] def LSym {α : Type u} (x : m α) (E : EP) (k : Cfg m) (K : α → Cfg m → Prop) : Prop :=
  (∃ a k', K a k') ∧
    ∀ Q : α → P, (∀ a k', K a k' → Obs k' (Q a) E) → Obs k (Std.WP.wp x Q E) E

section Generic
variable {α β : Type u} {E : EP} {k : Cfg m}

/-- **Soundness.** A generated VC whose continuation formulas observe `Q` gives the weakest
    precondition of `x` for `Q` at the start configuration. -/
theorem sym_wp {x : m α} {K : α → Cfg m → Prop} {Q : α → P} (h : LSym x E k K)
    (hK : ∀ a k', K a k' → Obs k' (Q a) E) : Obs k (Std.WP.wp x Q E) E := h.2 Q hK

/-- A generated VC for a weaker continuation. -/
theorem sym_mono {x : m α} {K K' : α → Cfg m → Prop} (hK : ∀ a k', K a k' → K' a k')
    (h : LSym x E k K) : LSym x E k K' :=
  ⟨h.1.elim fun a h' => h'.elim fun k' hk => ⟨a, k', hK _ _ hk⟩,
    fun Q hQ => h.2 Q fun a k' hk => hQ a k' (hK a k' hk)⟩

/-- `pure a` generates the continuation at `a`. -/
theorem sym_pure {a : α} {K : α → Cfg m → Prop} (h : K a k) : LSym (pure a) E k K :=
  ⟨⟨a, k, h⟩, fun Q hQ => obs_mono (WPMonad.pure_le_wp_pure a Q E) (hQ a k h)⟩

/-- `x >>= f` generates `x`, then each continuation from where `x` ends. -/
theorem sym_bind {x : m α} {f : α → m β} {K : β → Cfg m → Prop}
    (h : LSym x E k fun a k₁ => LSym (f a) E k₁ K) : LSym (x >>= f) E k K :=
  ⟨h.1.elim fun _ h' => h'.elim fun _ hk => hk.1,
    fun Q hQ => obs_mono (WPMonad.bind_le_wp_bind x f Q E) (h.2 _ fun _ _ hk => hk.2 Q hQ)⟩

/-- `x >>= f` with the result of `x` named: SSA naming of a value. -/
theorem sym_bindNamed {x : m α} {f : α → m β} {K : β → Cfg m → Prop}
    (h : LSym x E k fun a k₁ => ∀ a', a' = a → LSym (f a') E k₁ K) : LSym (x >>= f) E k K :=
  sym_bind (sym_mono (fun _ _ hk => hk _ rfl) h)

/-- A computation equal to one with a generated VC. -/
theorem sym_ofEq {x y : m α} {K : α → Cfg m → Prop} (he : x = y) (h : LSym y E k K) :
    LSym x E k K := he ▸ h

/-- **Merge.** `if g then x else y` generates `x` under `g`, then `y` under `¬g`, then the
    continuation once, from the merged result and the merged configuration. -/
theorem sym_ite {g : Prop} [Decidable g] {x y : m α} {K : α → Cfg m → Prop}
    (h : LSym x E (guard g k) fun a₁ k₁ =>
      LSym y E (guard (¬g) k) fun a₂ k₂ => K (cite g a₁ a₂) (merge g k₁ k₂)) :
    LSym (if g then x else y) E k K := by
  refine ⟨?_, fun Q hQ => ?_⟩
  · obtain ⟨a₁, k₁, h₁⟩ := h.1
    obtain ⟨a₂, k₂, h₂⟩ := h₁.1
    exact ⟨_, _, h₂⟩
  · by_cases hg : g
    · rw [ite_eq_left hg]
      refine obs_guard hg (h.2 Q fun a₁ k₁ h₁ => ?_)
      obtain ⟨a₂, k₂, h₂⟩ := h₁.1
      have hq := hQ _ _ h₂
      rwa [cite_pos hg, merge_pos hg] at hq
    · rw [ite_eq_right hg]
      obtain ⟨a₁, k₁, h₁⟩ := h.1
      refine obs_guard hg (h₁.2 Q fun a₂ k₂ h₂ => ?_)
      have hq := hQ _ _ h₂
      rwa [cite_neg hg, merge_neg hg] at hq

/-- **Path splitting.** A case split on `g`, each case generating the whole continuation. -/
theorem sym_split {g : Prop} {x : m α} {K : α → Cfg m → Prop}
    (h₁ : g → LSym x E (guard g k) K) (h₂ : ¬g → LSym x E (guard (¬g) k) K) : LSym x E k K := by
  by_cases hg : g
  · exact ⟨(h₁ hg).1, fun Q hQ => obs_guard hg ((h₁ hg).2 Q hQ)⟩
  · exact ⟨(h₂ hg).1, fun Q hQ => obs_guard hg ((h₂ hg).2 Q hQ)⟩

end Generic

/-! ## The base: `Option`, with a path condition -/

/-- `Option` configurations are path conditions. -/
noncomputable instance instSymOption : SymLayer Option.{u} Prop (Unit → Prop) where
  Cfg := Prop
  Obs pc P _ := pc → P
  guard g pc := pc ∧ g
  merge g p q := cite g p q
  obs_mono h hk hpc := h (hk hpc)
  obs_guard hg hk hpc := hk ⟨hpc, hg⟩
  merge_pos h := cite_pos h _ _
  merge_neg h := cite_neg h _ _

/-! ## `StateT σ`: the state as a configuration component -/

/-- `StateT σ` configurations: a state term and a configuration of the layer below; merged
    componentwise (state write-through). -/
noncomputable instance instSymStateT {σ : Type u} {m : Type u → Type v} {P : Type w} {EP : Type w'}
    [Monad m] [Assertion P] [Assertion EP] [WPMonad m P EP] [SymLayer.{u, v, w, w', c} m P EP] :
    SymLayer (StateT σ m) (σ → P) EP where
  Cfg := σ × Cfg m
  Obs k Q E := Obs k.2 (Q k.1) E
  guard g k := (k.1, guard g k.2)
  merge g k₁ k₂ := (cite g k₁.1 k₂.1, merge g k₁.2 k₂.2)
  obs_mono h hk := obs_mono (h _) hk
  obs_guard hg hk := obs_guard hg hk
  merge_pos h := by rw [cite_pos h, merge_pos h]
  merge_neg h := by rw [cite_neg h, merge_neg h]

namespace StateT
variable {σ α : Type u} {E : EP}

/-- `get` returns the state term. -/
theorem sym_get {s : σ} {k : Cfg m} {K : σ → Cfg (StateT σ m) → Prop} (h : K s (s, k)) :
    LSym (get : StateT σ m σ) E (s, k) K :=
  ⟨⟨s, _, h⟩, fun Q hQ =>
    SymLayer.obs_mono (m := m)
      (WPMonad.pure_le_wp_pure (m := m) (s, s) (fun p => Q p.1 p.2) E) (hQ s _ h)⟩

/-- `set w` makes a fresh name equal to `w` the state term: SSA naming of the state. -/
theorem sym_set {s w : σ} {k : Cfg m} {K : PUnit → Cfg (StateT σ m) → Prop}
    (h : ∀ s', s' = w → K ⟨⟩ (s', k)) : LSym (set w : StateT σ m PUnit) E (s, k) K :=
  ⟨⟨⟨⟩, _, h w rfl⟩, fun Q hQ => SymLayer.obs_mono (m := m)
    (WPMonad.pure_le_wp_pure (m := m) (PUnit.unit, w) (fun p => Q p.1 p.2) E)
    (hQ ⟨⟩ (w, k) (h w rfl))⟩

/-- **Transformer theorem for `StateT`.** A generated VC of `x` in `m` gives one of its lift,
    the state term unchanged. -/
theorem sym_lift [LawfulMonad m] {x : m α} {s : σ} {k : Cfg m} {K : α → Cfg (StateT σ m) → Prop}
    (h : LSym x E k fun a k₁ => K a (s, k₁)) : LSym (StateT.lift x : StateT σ m α) E (s, k) K := by
  refine ⟨h.1.elim fun a h' => h'.elim fun k₁ hk => ⟨a, _, hk⟩, fun Q hQ => ?_⟩
  have hw := h.2 (fun a => Q a s) fun a k₁ hk => hQ a _ hk
  exact SymLayer.obs_mono (m := m) (PartialOrder.rel_trans (WP.wp_consequence x _ _ E fun a =>
    WPMonad.pure_le_wp_pure (m := m) (a, s) (fun p => Q p.1 p.2) E)
    (WPMonad.bind_le_wp_bind x _ _ E)) hw

end StateT

/-! ## `ExceptT ε`: exit flags and exit values (reach flags) -/

/-- `cite` is monotone in its second branch. -/
theorem cite_le {P : Type w} [PartialOrder P] {g : Prop} {X Y Y' : P} (h : Y ⊑ Y') :
    cite g X Y ⊑ cite g X Y' := by
  by_cases hg : g
  · rw [cite_pos hg, cite_pos hg]
  · rw [cite_neg hg, cite_neg hg]
    exact h

/-- `ExceptT ε` configurations: a configuration of the layer below, the flag of the paths that
    have exited, and their exit value; merged componentwise. An exited path observes the exit
    condition at its exit value. -/
noncomputable instance instSymExceptT {ε : Type u} {m : Type u → Type v} {P : Type w} {EP : Type w'}
    [Monad m] [Assertion P] [Assertion EP] [WPMonad m P EP] [SymLayer.{u, v, w, w', c} m P EP] :
    SymLayer (ExceptT ε m) P ((ε → P) × EP) where
  Cfg := Cfg m × PLift Prop × ε
  Obs k Q E := Obs k.1 (cite k.2.1.down (E.1 k.2.2) Q) E.2
  guard g k := (guard g k.1, k.2)
  merge g k₁ k₂ := (merge g k₁.1 k₂.1, ⟨cite g k₁.2.1.down k₂.2.1.down⟩, cite g k₁.2.2 k₂.2.2)
  obs_mono h hk := obs_mono (cite_le h) hk
  obs_guard hg hk := obs_guard hg hk
  merge_pos h := by rw [merge_pos h, cite_pos h, cite_pos h]
  merge_neg h := by rw [merge_neg h, cite_neg h, cite_neg h]

namespace ExceptT
variable {ε α : Type u} {E : (ε → P) × EP}

/-- The observation of an `ExceptT` configuration at an assertion. -/
private theorem obs_def {k : Cfg m} {ex : Prop} {e : ε} {Q : P} :
    Obs (m := ExceptT ε m) (k, ⟨ex⟩, e) Q E = Obs k (cite ex (E.1 e) Q) E.2 := rfl

/-- `throw e` exits every path that has not exited yet, with the value `e`. -/
theorem sym_throw [Inhabited α] {e v : ε} {ex : Prop} {k : Cfg m}
    {K : α → Cfg (ExceptT ε m) → Prop} (h : K default (k, ⟨True⟩, cite ex v e)) :
    LSym (throw e : ExceptT ε m α) E (k, ⟨ex⟩, v) K := by
  refine ⟨⟨_, _, h⟩, fun Q hQ => ?_⟩
  have hq := hQ _ _ h
  rw [obs_def, cite_pos trivial] at hq
  rw [obs_def]
  refine SymLayer.obs_mono (m := m) ?_ hq
  by_cases hx : ex
  · rw [cite_pos hx, cite_pos hx]
  · rw [cite_neg hx, cite_neg hx]
    exact WPMonad.pure_le_wp_pure (m := m) (Except.error e) (pushExcept Q E.1) E.2

/-- **Assert then assume.** A computation that continues where `ok` holds and throws `e`
    elsewhere generates the obligation that `e`'s exit condition holds on the paths that reach it
    with `ok` false, then continues on the paths where `ok` holds. With a refused exit this is the
    obligation `ok` (an assertion); with an allowed exit it is trivial and `ok` joins the path
    condition (an assumption). -/
theorem sym_guardThrow {ok : Prop} [Decidable ok] {e v : ε} {ex : Prop} {k : Cfg m}
    {K : PUnit → Cfg (ExceptT ε m) → Prop}
    (h : Obs (guard (¬ex ∧ ¬ok) k) (E.1 e) E.2 ∧ K ⟨⟩ (guard (ex ∨ ok) k, ⟨ex⟩, v)) :
    LSym (if ok then pure ⟨⟩ else throw e : ExceptT ε m PUnit) E (k, ⟨ex⟩, v) K := by
  refine ⟨⟨_, _, h.2⟩, fun Q hQ => ?_⟩
  have hK := hQ _ _ h.2
  rw [obs_def] at hK ⊢
  by_cases hx : ex
  · rw [cite_pos hx] at hK ⊢
    exact SymLayer.obs_guard (m := m) (.inl hx) hK
  · rw [cite_neg hx] at hK ⊢
    by_cases ho : ok
    · rw [ite_eq_left ho]
      exact SymLayer.obs_mono (m := m) (WPMonad.pure_le_wp_pure _ _ _)
        (SymLayer.obs_guard (m := m) (.inr ho) hK)
    · rw [ite_eq_right ho]
      exact SymLayer.obs_mono (m := m)
        (WPMonad.pure_le_wp_pure (m := m) (Except.error e) (pushExcept Q E.1) E.2)
        (SymLayer.obs_guard (m := m) ⟨hx, ho⟩ h.1)

/-- **Transformer theorem for `ExceptT`.** A generated VC of `x` in `m`, on the paths that have
    not exited, gives one of its lift; the exited paths keep their configuration (the lifted
    computation is guarded by the exit flag). -/
theorem sym_lift [LawfulMonad m] {x : m α} {v : ε} {ex : Prop} {k : Cfg m}
    {K : α → Cfg (ExceptT ε m) → Prop}
    (h : LSym x E.2 (guard (¬ex) k) fun a k₁ => K a (merge ex k k₁, ⟨ex⟩, v)) :
    LSym (ExceptT.lift x : ExceptT ε m α) E (k, ⟨ex⟩, v) K := by
  refine ⟨h.1.elim fun a h' => h'.elim fun _ hk => ⟨a, _, hk⟩, fun Q hQ => ?_⟩
  rw [obs_def]
  by_cases hx : ex
  · obtain ⟨a, k₁, hk⟩ := h.1
    have hq := hQ _ _ hk
    rw [obs_def, merge_pos hx, cite_pos hx] at hq
    rwa [cite_pos hx]
  · rw [cite_neg hx]
    have hw := h.2 Q fun a k₁ hk => by
      have hq := hQ _ _ hk
      rwa [obs_def, merge_neg hx, cite_neg hx] at hq
    refine SymLayer.obs_mono (m := m) ?_ (SymLayer.obs_guard (m := m) hx hw)
    show _ ⊑ Std.WP.wp (Except.ok <$> x) _ _
    rw [map_eq_pure_bind]
    exact PartialOrder.rel_trans (WP.wp_consequence x _ _ _ fun a =>
      WPMonad.pure_le_wp_pure (m := m) (Except.ok a) (pushExcept Q E.1) E.2)
      (WPMonad.bind_le_wp_bind x _ _ _)

end ExceptT

end -- public section

end Strata.Semantics.Monadic.Layered
