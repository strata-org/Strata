/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.Layered.Sym

/-! # The layered generator on the framework monad `M`

`M σ ε κ = ExceptT (Exit ε κ) (StateT σ Option)`, so its symbolic configurations are
`((s, pc), ⟨ex⟩, v)`: a state term, a path condition, the exit flag and the exit value. The rules
below are the generic rules of `Layered.Sym` at `M`, stated on configuration literals so that
a generator never has to reduce the layers' projections: the merge of `if` (`sym_ite_M`), the
state operations with SSA naming or with the written state forgotten (`_havoc`), and the
checks of `M` by assert-then-assume (`sym_check_M`, `sym_assume_M`). An evaluation that may
fail (`M.ofOption`) continues with a named value under the path condition that it succeeded
(`sym_ofOption_M`), so a failing evaluation does not copy the continuation.

Key theorems: `sym_wp_M`, `sym_ite_M`, `sym_get_M`, `sym_set_M`, `sym_set_havoc_M`,
`sym_modify_M`, `sym_modify_havoc_M`, `sym_modifyGet_M`, `sym_modifyGet_havoc_M`, `sym_check_M`,
`sym_assume_M`, `sym_ofOption_M`, `sym_stuck_M`, `sym_iteStuck_M`, `sym_stuckIte_M`.
-/

namespace Strata.Semantics.Monadic.Layered

public section

universe u

open SymLayer
open scoped Std.WP

variable {σ ε κ α : Type u} {E : (Exit ε κ → σ → Prop) × (Unit → Prop)} {s : σ} {pc ex : Prop}
  {v : Exit ε κ}

/-- The observation of an `M` configuration: on the path condition, the assertion at the state,
    or the exit condition of an exited path. -/
theorem obs_M {P : σ → Prop} :
    Obs (m := M σ ε κ) ((s, pc), ⟨ex⟩, v) P E = (pc → cite ex (E.1 v) P s) := rfl

/-- `Std.WP.wp` of an `M` computation is the framework's `wp` (`wp_eq_stdWP`). -/
private theorem lwp_M (c : M σ ε κ α) (Q : α → σ → Prop) :
    Std.WP.wp c Q E = fun s => wp c Q (E.1, fun _ => E.2 ()) s :=
  funext fun s => (wp_eq_stdWP c Q (E.1, fun _ => E.2 ()) s).symm

/-- **Soundness at `M`.** A generated VC from the start configuration (state `s`, path condition
    `True`, no exit) whose continuation formulas observe `Q`, both under the exit postcondition
    `E.toStd`, gives `wp c Q E s`. -/
theorem sym_wp_M {E : EPost σ ε κ} {c : M σ ε κ α} {K : α → Cfg (M σ ε κ) → Prop}
    {Q : α → σ → Prop} (h : LSym c E.toStd (((s, True), ⟨False⟩, .stuck) : Cfg (M σ ε κ)) K)
    (hK : ∀ a k', K a k' → Obs k' (Q a) E.toStd) : wp c Q E s := by
  have hw := sym_wp h hK
  rw [obs_M, cite_neg not_false] at hw
  rw [wp_eq_stdWP]
  exact hw trivial

/-- **Merge at `M`.** `sym_ite` on configuration literals: the merged configuration is the
    `cite` of each component. -/
theorem sym_ite_M {g : Prop} [Decidable g] {x y : M σ ε κ α} {K : α → Cfg (M σ ε κ) → Prop}
    (h : LSym x E ((s, pc ∧ g), ⟨ex⟩, v) fun a₁ k₁ =>
      LSym y E ((s, pc ∧ ¬g), ⟨ex⟩, v) fun a₂ k₂ =>
        K (cite g a₁ a₂) ((cite g k₁.1.1 k₂.1.1, cite g k₁.1.2 k₂.1.2),
          ⟨cite g k₁.2.1.down k₂.2.1.down⟩, cite g k₁.2.2 k₂.2.2)) :
    LSym (if g then x else y) E ((s, pc), ⟨ex⟩, v) K :=
  sym_ite h

/-- A write of the state `w` on the running paths, read by `hw` (`wp` at the written state),
    observes from the continuation at the state `cite ex s w`. -/
private theorem obs_write {c : M σ ε κ α} {w : σ} {a : α} {Q : α → σ → Prop}
    (hw : wp c Q (E.1, fun _ => E.2 ()) s = Q a w)
    (hq : Obs (m := M σ ε κ) ((cite ex s w, pc), ⟨ex⟩, v) (Q a) E) :
    Obs (m := M σ ε κ) ((s, pc), ⟨ex⟩, v) (Std.WP.wp c Q E) E := by
  rw [obs_M] at hq ⊢
  intro hpc
  have hq' := hq hpc
  by_cases hx : ex
  · rw [cite_pos hx] at hq' ⊢
    rwa [cite_pos hx] at hq'
  · rw [cite_neg hx] at hq' ⊢
    rw [cite_neg hx] at hq'
    rw [lwp_M]
    show wp c Q (E.1, fun _ => E.2 ()) s
    rw [hw]
    exact hq'

/-- `get` returns the state term. -/
theorem sym_get_M {K : σ → Cfg (M σ ε κ) → Prop} (h : K s ((s, pc), ⟨ex⟩, v)) :
    LSym (get : M σ ε κ σ) E ((s, pc), ⟨ex⟩, v) K :=
  ⟨⟨_, _, h⟩, fun _ hQ => obs_write rfl (by rw [cite_self]; exact hQ _ _ h)⟩

/-- `set w` makes a fresh name equal to `w` the state of the running paths (SSA naming); the
    exited paths keep their state. -/
theorem sym_set_M {w : σ} {K : PUnit → Cfg (M σ ε κ) → Prop}
    (h : ∀ s', s' = w → K ⟨⟩ ((cite ex s s', pc), ⟨ex⟩, v)) :
    LSym (set w : M σ ε κ PUnit) E ((s, pc), ⟨ex⟩, v) K :=
  ⟨⟨_, _, h w rfl⟩, fun _ hQ => obs_write rfl (hQ _ _ (h w rfl))⟩

/-- `set w` with the written state forgotten: the continuation holds at every state. -/
theorem sym_set_havoc_M {w : σ} {K : PUnit → Cfg (M σ ε κ) → Prop}
    (h : ∀ s', K ⟨⟩ ((s', pc), ⟨ex⟩, v)) :
    LSym (set w : M σ ε κ PUnit) E ((s, pc), ⟨ex⟩, v) K :=
  ⟨⟨_, _, h w⟩, fun _ hQ => obs_write rfl (hQ _ _ (h (cite ex s w)))⟩

/-- `modify f` makes a fresh name equal to `f s` the state of the running paths. -/
theorem sym_modify_M {f : σ → σ} {K : PUnit → Cfg (M σ ε κ) → Prop}
    (h : ∀ s', s' = f s → K ⟨⟩ ((cite ex s s', pc), ⟨ex⟩, v)) :
    LSym (modify f : M σ ε κ PUnit) E ((s, pc), ⟨ex⟩, v) K :=
  ⟨⟨_, _, h _ rfl⟩, fun _ hQ => obs_write rfl (hQ _ _ (h _ rfl))⟩

/-- `modify f` with the written state forgotten. -/
theorem sym_modify_havoc_M {f : σ → σ} {K : PUnit → Cfg (M σ ε κ) → Prop}
    (h : ∀ s', K ⟨⟩ ((s', pc), ⟨ex⟩, v)) :
    LSym (modify f : M σ ε κ PUnit) E ((s, pc), ⟨ex⟩, v) K :=
  ⟨⟨_, _, h (f s)⟩, fun _ hQ => obs_write rfl (hQ _ _ (h (cite ex s (f s))))⟩

/-- `modifyGet g` returns the first component of a fresh name equal to `g s`, whose second
    component becomes the state of the running paths. -/
theorem sym_modifyGet_M {g : σ → α × σ} {K : α → Cfg (M σ ε κ) → Prop}
    (h : ∀ p, p = g s → K p.1 ((cite ex s p.2, pc), ⟨ex⟩, v)) :
    LSym (modifyGet g : M σ ε κ α) E ((s, pc), ⟨ex⟩, v) K :=
  ⟨⟨_, _, h _ rfl⟩, fun _ hQ => obs_write rfl (hQ _ _ (h _ rfl))⟩

/-- `modifyGet g` with the written state forgotten: it returns the first component of `g s`. -/
theorem sym_modifyGet_havoc_M {g : σ → α × σ} {K : α → Cfg (M σ ε κ) → Prop}
    (h : ∀ s', K (g s).1 ((s', pc), ⟨ex⟩, v)) :
    LSym (modifyGet g : M σ ε κ α) E ((s, pc), ⟨ex⟩, v) K :=
  ⟨⟨_, _, h (g s).2⟩, fun _ hQ => obs_write rfl (hQ _ _ (h (cite ex s (g s).2)))⟩

/-- **Assert then assume.** `M.check ok c` generates the obligation that a running path with
    `ok` false meets the exit condition of `failed c`, and continues where `ok` holds. -/
theorem sym_check_M {ok : Bool} {c : κ} {K : PUnit → Cfg (M σ ε κ) → Prop}
    (h : (pc ∧ ¬ex ∧ ¬ok = true → E.1 (.failed c) s) ∧
      K ⟨⟩ ((s, pc ∧ (ex ∨ ok = true)), ⟨ex⟩, v)) :
    LSym (M.check ok c : M σ ε κ PUnit) E ((s, pc), ⟨ex⟩, v) K :=
  ExceptT.sym_guardThrow h

/-- **Guarded assumption.** `M.assume ok c` generates the obligation that a running path with
    `ok` false meets the exit condition of `blocked c`, and continues where `ok` holds. -/
theorem sym_assume_M {ok : Bool} {c : κ} {K : PUnit → Cfg (M σ ε κ) → Prop}
    (h : (pc ∧ ¬ex ∧ ¬ok = true → E.1 (.blocked c) s) ∧
      K ⟨⟩ ((s, pc ∧ (ex ∨ ok = true)), ⟨ex⟩, v)) :
    LSym (M.assume ok c : M σ ε κ PUnit) E ((s, pc), ⟨ex⟩, v) K :=
  ExceptT.sym_guardThrow h

/-- `M.stuck` generates the obligation that a running path meets the exit condition of `stuck`;
    the running paths end. -/
theorem sym_stuck_M [Nonempty α] {K : α → Cfg (M σ ε κ) → Prop}
    (h : (pc ∧ ¬ex → E.1 .stuck s) ∧ K Classical.ofNonempty ((s, pc ∧ ex), ⟨ex⟩, v)) :
    LSym (M.stuck : M σ ε κ α) E ((s, pc), ⟨ex⟩, v) K := by
  refine ⟨⟨_, _, h.2⟩, fun Q hQ => ?_⟩
  have hq := hQ _ _ h.2
  rw [obs_M] at hq ⊢
  intro hpc
  by_cases hx : ex
  · rw [cite_pos hx] at hq ⊢
    exact hq ⟨hpc, hx⟩
  · rw [cite_neg hx, lwp_M]
    exact h.1 ⟨hpc, hx⟩

/-- **A blocking branch.** `if c then x else M.stuck` generates the obligation that a running
    path with `c` false meets the exit condition of `stuck`, then `x` on the paths where `c`
    holds: no merge. -/
theorem sym_iteStuck_M {c : Prop} [Decidable c] {x : M σ ε κ α} {K : α → Cfg (M σ ε κ) → Prop}
    (h : (pc ∧ ¬ex ∧ ¬c → E.1 .stuck s) ∧ LSym x E ((s, pc ∧ (ex ∨ c)), ⟨ex⟩, v) K) :
    LSym (if c then x else M.stuck) E ((s, pc), ⟨ex⟩, v) K := by
  refine ⟨h.2.1, fun Q hQ => ?_⟩
  have hw := h.2.2 Q hQ
  rw [obs_M] at hw ⊢
  intro hpc
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact hw ⟨hpc, .inr hc⟩
  · rw [ite_eq_right hc]
    by_cases hx : ex
    · have hw' := hw ⟨hpc, .inl hx⟩
      rw [cite_pos hx] at hw' ⊢
      exact hw'
    · rw [cite_neg hx, lwp_M]
      exact h.1 ⟨hpc, hx, hc⟩

/-- **A blocking branch.** `if c then M.stuck else y` generates the obligation that a running
    path with `c` true meets the exit condition of `stuck`, then `y` on the paths where `c`
    fails: no merge. -/
theorem sym_stuckIte_M {c : Prop} [Decidable c] {y : M σ ε κ α} {K : α → Cfg (M σ ε κ) → Prop}
    (h : (pc ∧ ¬ex ∧ c → E.1 .stuck s) ∧ LSym y E ((s, pc ∧ (ex ∨ ¬c)), ⟨ex⟩, v) K) :
    LSym (if c then M.stuck else y) E ((s, pc), ⟨ex⟩, v) K := by
  refine ⟨h.2.1, fun Q hQ => ?_⟩
  have hw := h.2.2 Q hQ
  rw [obs_M] at hw ⊢
  intro hpc
  by_cases hc : c
  · rw [ite_eq_left hc]
    by_cases hx : ex
    · have hw' := hw ⟨hpc, .inl hx⟩
      rw [cite_pos hx] at hw' ⊢
      exact hw'
    · rw [cite_neg hx, lwp_M]
      exact h.1 ⟨hpc, hx, hc⟩
  · rw [ite_eq_right hc]
    exact hw ⟨hpc, .inr hc⟩

/-- **A failing evaluation.** `M.ofOption o` continues with a fresh name `w` for its value, under
    the path condition `o = some w`, and generates the obligation that a running path with
    `o = none` meets the exit condition of `stuck`. -/
theorem sym_ofOption_M [Nonempty α] {o : Option α} {K : α → Cfg (M σ ε κ) → Prop}
    (h : (pc ∧ ¬ex ∧ o = none → E.1 .stuck s) ∧
      ∀ w, K w ((s, pc ∧ (ex ∨ o = some w)), ⟨ex⟩, v)) :
    LSym (M.ofOption o : M σ ε κ α) E ((s, pc), ⟨ex⟩, v) K := by
  cases o with
  | none =>
    have hk := h.2 Classical.ofNonempty
    refine ⟨⟨_, _, hk⟩, fun Q hQ => ?_⟩
    have hq := hQ _ _ hk
    rw [obs_M] at hq ⊢
    intro hpc
    by_cases hx : ex
    · rw [cite_pos hx] at hq ⊢
      exact hq ⟨hpc, .inl hx⟩
    · rw [cite_neg hx, lwp_M]
      exact h.1 ⟨hpc, hx, rfl⟩
  | some a =>
    have hk := h.2 a
    refine ⟨⟨_, _, hk⟩, fun Q hQ => ?_⟩
    have hq := hQ _ _ hk
    rw [obs_M] at hq ⊢
    intro hpc
    have hq' := hq ⟨hpc, .inr rfl⟩
    by_cases hx : ex
    · rw [cite_pos hx] at hq' ⊢; exact hq'
    · rw [cite_neg hx] at hq' ⊢
      rwa [lwp_M]

end -- public section

end Strata.Semantics.Monadic.Layered
