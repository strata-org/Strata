/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFGDominators
public import Strata.DL.Imperative.CFGProps
import all Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.CFGProps
import all Strata.DL.Imperative.CFGDominators

/-! # Correctness of the dominator analysis

The goal: provided the root is a key of `succs` and `preds` lists exactly the predecessors of each
node under `succs`, `idomsFrom`, the Cooper-Harvey-Kennedy fixpoint behind `computeDominators`,
computes dominance exactly: for a node `b` reachable from the root, the immediate-dominator chain
of `b` lists the nodes that every walk from the root to `b` visits. Without the condition on
`preds`, step 1 below fails: a parent can get a larger number than its child. Two corollaries
close the proof debt of `CFGDominators.lean`, for a CFG with unique labels, where `predMap` lists
exactly the predecessors under `succMap`: `dominates computeDominators a b = true` (through
`dominatorsOfIdoms`, which numbers the dominator tree depth first) holds exactly when every
walk from the entry to `b` visits `a`; and `computePostIdoms`, the same fixpoint on the
reversed graph from one added exit node, computes post-dominance.

The proof follows the run of the fixpoint. It cannot start from the final state alone, because
the update leaves some wrong trees unchanged. Take root `0` and edges `0 → 1`, `1 → 2`, `1 → 1`,
`2 → 2`, and give both `1` and `2` the parent `0`. The predecessors of `2` are `1` and `2`, whose
nearest common ancestor is `0`, so the update keeps `0` as the parent of `2`; yet every walk to
`2` visits `1`. The run never reaches such a tree: its chains always contain every dominator.

Number the nodes by their position in the reverse postorder; the chain of `v` is
`v, idom v, idom (idom v), …, root`. The proof has three steps.

1. Every update keeps four invariants: the mapped nodes are reachable and include the root;
  each parent has a smaller number than its child; each chain contains every dominator of its
  node; and a dominator of `v` that lies on the chain of some `y` on `v`'s chain dominates `y`.
  Because an update starts from the node's current parent, chains only shrink.
2. After pass `k`, the chain of `v` lies on every walk from the root to `v` with fewer than `k`
  retreating edges (edges `u → w` where `w`'s number is at most `u`'s).
3. A shortest walk that avoids a node repeats no node, so it has fewer retreating edges than
  there are nodes. So after as many passes as nodes, each chain is exactly the dominators of its
  node, and later passes change nothing.

## Main results

* `idomIntersect_spec`: the finger walk returns the nearest common ancestor.
* `naturalLoop_closed`: the natural loop of a header has the header and the sources, and every
  reachable predecessor of each of its blocks other than the header, since its fuel suffices.
  The search's fuel is bounded with the measures of `Imperative.CFGProps` (`forIn_fuel`,
  `outLen`, `outLen_le`, `outLen_insert`, `lookup_toList`).
* `candidate_spec`: a node's candidate parent is the nearest common ancestor of its current
  parent and its mapped predecessors.
* `retreats` (a definition): the number of retreating edges of a walk, those whose target is
  numbered no higher than their source.
* `rpoNum_getD`: the number map that `idomsFrom` builds gives each node its position in the
  reverse postorder.
* `WalkDominates`, `ComputeIdomsCorrectFor`, `ComputeIdomsCorrect` (definitions, unproved here):
  dominance by walks; `computeIdoms` returns the reachable labels in reverse postorder with their
  immediate dominators, for one CFG and for all CFGs.
* `ComputeIdomsCorrectFor.of_targets`: the statement depends only on the entry and on each block's
  label and branch targets (`succMapWith_map_targets`, `predMapWith_map_targets`).
-/

namespace Imperative
namespace CFG

public section

/-! ## Ancestors in an immediate-dominator map -/

section tree
variable (idom : Std.HashMap String String) (root : String)

/-- `Anc x y`: `y` is on `x`'s immediate-dominator chain, `x` included. -/
inductive Anc : String → String → Prop
  | refl (x : String) : Anc x x
  | up {x y : String} : x ≠ root → Anc (idom.getD x x) y → Anc x y

variable (num : String → Nat)

/-- What a well-formed immediate-dominator map satisfies: the root maps to itself and has
number `0`; every other mapped node maps to a mapped node of smaller number; numbers are
injective on mapped nodes. -/
structure TreeOK : Prop where
  root_self : idom[root]? = some root
  root_num : num root = 0
  parent : ∀ x, idom.contains x = true → x ≠ root →
    idom.contains (idom.getD x x) = true ∧ num (idom.getD x x) < num x
  inj : ∀ x y, idom.contains x = true → idom.contains y = true → num x = num y → x = y

variable {idom root num}

/-- The root is mapped. -/
theorem TreeOK.root_mem (h : TreeOK idom root num) : idom.contains root = true := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, h.root_self]; rfl

/-- The ancestors of a mapped node are mapped. -/
theorem Anc.mem (h : TreeOK idom root num) {x y : String} (hx : idom.contains x = true)
    (hxy : Anc idom root x y) : idom.contains y = true := by
  induction hxy with
  | refl => exact hx
  | up hne _ ih => exact ih (h.parent _ hx hne).1

/-- Ancestors have numbers no larger. -/
theorem Anc.num_le (h : TreeOK idom root num) {x y : String} (hx : idom.contains x = true)
    (hxy : Anc idom root x y) : num y ≤ num x ∧ (y ≠ x → num y < num x) := by
  induction hxy with
  | refl => exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | @up x y hne _ ih =>
    have := h.parent x hx hne
    grind

/-- An ancestor of an ancestor is an ancestor. -/
theorem Anc.trans {x y z : String} (hxy : Anc idom root x y) (hyz : Anc idom root y z) :
    Anc idom root x z := by
  induction hxy with
  | refl => exact hyz
  | up hne _ ih => exact .up hne (ih hyz)

/-- A proper ancestor is an ancestor of the parent. -/
theorem Anc.of_ne {x y : String} (hxy : Anc idom root x y) (hne : y ≠ x) :
    Anc idom root (idom.getD x x) y := by
  cases hxy with
  | refl => exact absurd rfl hne
  | up _ h => exact h

/-- The root's only ancestor is itself. -/
theorem Anc.root_eq {y : String} (h : Anc idom root root y) : y = root := by
  cases h with
  | refl => rfl
  | up hne _ => exact absurd rfl hne

/-- The ancestors of a node are ordered by their numbers. -/
theorem Anc.linear (h : TreeOK idom root num) {x y z : String} (hx : idom.contains x = true)
    (hxy : Anc idom root x y) (hxz : Anc idom root x z) (hle : num y ≤ num z) :
    Anc idom root z y := by
  induction hxz with
  | refl => exact hxy
  | @up x z hne hrest ih =>
    by_cases hyx : y = x
    · subst hyx
      have := Anc.num_le h ((h.parent _ hx hne).1) hrest
      grind [TreeOK]
    · exact ih (h.parent _ hx hne).1 (hxy.of_ne hyx) hle

/-! ## The finger walk -/

/-- Climbing stops at the first ancestor with number at most `bound`; every ancestor with
number at most `bound` is an ancestor of it. -/
private theorem climb_spec (h : TreeOK idom root num) {rpoNum : Std.HashMap String Nat}
    (hnum : ∀ x, rpoNum.getD x 0 = num x) :
    ∀ (fuel : Nat) {x : String} (bound : Nat), idom.contains x = true → num x ≤ fuel →
      let z := Dom.climb idom rpoNum fuel x bound
      Anc idom root x z ∧ num z ≤ bound ∧ ∀ y, Anc idom root x y → num y ≤ bound →
        Anc idom root z y := by
  intro fuel
  induction fuel with
  | zero =>
    intro x bound hx hle
    simp only [Dom.climb]
    exact ⟨.refl x, by omega, fun y _ _ => by
      have hxr : x = root := h.inj _ _ hx h.root_mem (by rw [h.root_num]; omega)
      subst hxr; exact (by assumption : Anc idom x x y)⟩
  | succ fuel ih =>
    intro x bound hx hle
    simp only [Dom.climb, hnum]
    split
    · rename_i hgt
      have hxr : x ≠ root := fun e => by subst e; rw [h.root_num] at hgt; omega
      have ⟨hp, hlt⟩ := h.parent x hx hxr
      obtain ⟨h1, h2, h3⟩ := ih bound hp (by omega)
      refine ⟨.up hxr h1, h2, fun y hy hyb => h3 y (hy.of_ne fun e => by subst e; omega) hyb⟩
    · rename_i hle'
      exact ⟨.refl x, by omega, fun y hy _ => hy⟩

variable {rpoNum : Std.HashMap String Nat} {fuel : Nat}

/-- One round of the finger walk keeps the common ancestors and leaves the second finger no
deeper than the first. -/
private theorem round_spec (h : TreeOK idom root num) (hnum : ∀ x, rpoNum.getD x 0 = num x)
    (hfuel : ∀ x, idom.contains x = true → num x ≤ fuel) {f1 f2 : String}
    (h1 : idom.contains f1 = true) (h2 : idom.contains f2 = true) :
    let f1' := Dom.climb idom rpoNum fuel f1 (rpoNum.getD f2 0)
    let f2' := Dom.climb idom rpoNum fuel f2 (rpoNum.getD f1' 0)
    idom.contains f1' = true ∧ idom.contains f2' = true ∧ num f2' ≤ num f1' ∧
      num f1' ≤ num f2 ∧ ∀ y, (Anc idom root f1' y ∧ Anc idom root f2' y ↔
        Anc idom root f1 y ∧ Anc idom root f2 y) := by
  intro f1' f2'
  obtain ⟨a1, b1, c1⟩ := climb_spec h hnum fuel (rpoNum.getD f2 0) h1 (hfuel _ h1)
  have m1 : idom.contains f1' = true := a1.mem h h1
  obtain ⟨a2, b2, c2⟩ := climb_spec h hnum fuel (rpoNum.getD f1' 0) h2 (hfuel _ h2)
  refine ⟨m1, a2.mem h h2, le_of_le_of_eq b2 (hnum f1'), le_of_le_of_eq b1 (hnum f2),
    fun y => ⟨fun ⟨u, v⟩ => ⟨a1.trans u, a2.trans v⟩, fun ⟨u, v⟩ => ?_⟩⟩
  have hy1 : Anc idom root f1' y :=
    c1 y u (le_of_le_of_eq (Anc.num_le h h2 v).1 (hnum f2).symm)
  exact ⟨hy1, c2 y v (le_of_le_of_eq (Anc.num_le h m1 hy1).1 (hnum f1').symm)⟩

/-- With enough rounds, and the second finger no deeper than the first, the finger walk
`Dom.intersectGo` ends at a mapped node whose ancestors are exactly the common ancestors of the
two fingers. -/
private theorem intersectGo_spec (h : TreeOK idom root num) (hnum : ∀ x, rpoNum.getD x 0 = num x)
    (hfuel : ∀ x, idom.contains x = true → num x ≤ fuel) :
    ∀ (rounds : Nat) {f1 f2 : String}, idom.contains f1 = true → idom.contains f2 = true →
      num f2 ≤ num f1 → num f1 + 1 ≤ rounds →
      let c := Dom.intersectGo idom rpoNum fuel rounds f1 f2
      idom.contains c = true ∧
        ∀ y, Anc idom root c y ↔ Anc idom root f1 y ∧ Anc idom root f2 y := by
  intro rounds
  induction rounds with
  | zero => intro f1 f2 _ _ _ hr; omega
  | succ rounds ih =>
    intro f1 f2 h1 h2 h21 hr
    simp only [Dom.intersectGo]
    split
    · rename_i heq
      have : f1 = f2 := by simpa using heq
      subst this
      exact ⟨h1, fun y => ⟨fun hy => ⟨hy, hy⟩, fun hy => hy.1⟩⟩
    · rename_i hne
      have hne' : f1 ≠ f2 := by simpa using hne
      obtain ⟨m1, m2, l21, l12, hca⟩ := round_spec h hnum hfuel h1 h2
      have hlt : num f2 < num f1 := by
        rcases Nat.lt_or_eq_of_le h21 with hl | he
        · exact hl
        · exact absurd (h.inj _ _ h1 h2 he.symm) hne'
      obtain ⟨hc, hspec⟩ := ih m1 m2 l21 (by omega)
      exact ⟨hc, fun y => (hspec y).trans (hca y)⟩

/-- **The finger walk returns the nearest common ancestor**: the common ancestors of `a` and `b`
are exactly the ancestors of `idomIntersect … a b`. `fuel` must exceed every number by at least
two. -/
theorem idomIntersect_spec (h : TreeOK idom root num) (hnum : ∀ x, rpoNum.getD x 0 = num x)
    (hfuel : ∀ x, idom.contains x = true → num x + 1 < fuel) {a b : String}
    (ha : idom.contains a = true) (hb : idom.contains b = true) :
    let c := Dom.idomIntersect idom rpoNum fuel a b
    idom.contains c = true ∧
      ∀ y, Anc idom root c y ↔ Anc idom root a y ∧ Anc idom root b y := by
  have hfuel' : ∀ x, idom.contains x = true → num x ≤ fuel := fun x hx => by
    have := hfuel x hx; omega
  simp only [Dom.idomIntersect]
  match fuel, hfuel, hfuel' with
  | 0, hfuel, _ => have := hfuel a ha; omega
  | rounds + 1, hfuel, hfuel' =>
    simp only [Dom.intersectGo]
    split
    · rename_i heq
      have : a = b := by simpa using heq
      subst this
      exact ⟨ha, fun y => ⟨fun hy => ⟨hy, hy⟩, fun hy => hy.1⟩⟩
    · obtain ⟨m1, m2, l21, l12, hca⟩ := round_spec h hnum hfuel' ha hb
      have hb' := hfuel b hb
      obtain ⟨hc, hspec⟩ := intersectGo_spec h hnum hfuel' rounds m1 m2 l21 (by omega)
      exact ⟨hc, fun y => (hspec y).trans (hca y)⟩

end tree

/-! ## Natural loops -/

/-- **`naturalLoop` is closed under reachable predecessors**: it has the header, each source in
    `reachable`, and each predecessor in `reachable` of each of its blocks other than the
    header. -/
theorem naturalLoop_closed (preds : Std.HashMap String (List String))
    (reachable : Std.HashSet String) (h : String) (srcs : List String) :
    h ∈ naturalLoop preds reachable (predEdges preds) h srcs ∧
    (∀ p ∈ srcs, p ∈ reachable → p ∈ naturalLoop preds reachable (predEdges preds) h srcs) ∧
    (∀ y ∈ naturalLoop preds reachable (predEdges preds) h srcs, y ≠ h →
      ∀ x ∈ preds.getD y [], x ∈ reachable →
        x ∈ naturalLoop preds reachable (predEdges preds) h srcs) := by
  unfold naturalLoop predEdges
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine (fun H => ?_) (forIn_fuel
    (fun st : Std.HashSet String × List String => h ∈ st.1 ∧
      (∀ p ∈ srcs, p ∈ reachable → p ∈ st.1 ∨ p ∈ st.2) ∧
      (∀ y ∈ st.1, y ≠ h → ∀ x ∈ preds.getD y [], x ∈ reachable → x ∈ st.1 ∨ x ∈ st.2))
    (fun st => st.2 = []) (fun st => st.2.length + outLen List.length st.1 preds.toList)
    (fun (_ : Nat) (st : Std.HashSet String × List String) =>
      match st.2 with
      | [] => pure (ForInStep.done (st.1, st.2))
      | b :: rest =>
        if (!st.1.contains b && reachable.contains b) = true then
          pure (ForInStep.yield (st.1.insert b, preds.getD b [] ++ rest))
        else pure (ForInStep.yield (st.1, rest))) ?_
    (List.range' 0 (srcs.length + Std.HashMap.fold (fun n _ ps => n + ps.length) 1 preds))
    (Std.HashSet.emptyWithCapacity.insert h, srcs) ?_ ?_)
  · obtain ⟨⟨h1, h2, h3⟩, hd⟩ := H
    rw [hd] at h2 h3
    refine ⟨h1, fun p hp hr => ?_, fun y hy hyh x hx hr => ?_⟩
    · exact (h2 p hp hr).resolve_right List.not_mem_nil
    · exact (h3 y hy hyh x hx hr).resolve_right List.not_mem_nil
  · rintro _ ⟨loop, work⟩ ⟨i1, i2, i3⟩
    cases work with
    | nil =>
      refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
      · cases hb; exact ⟨⟨i1, i2, i3⟩, rfl⟩
      · cases hb
    | cons b rest =>
      refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
      · simp only at hb; split at hb <;> cases hb
      simp only at hb
      split at hb
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Std.HashSet.mem_iff_contains,
          Std.HashSet.contains_eq_false_iff_not_mem] at hc
        cases hb
        have hloop : ∀ z, z ∈ loop → z ∈ loop.insert b := fun z hz =>
          Std.HashSet.mem_insert.2 (.inr hz)
        have hb' : b ∈ loop.insert b := Std.HashSet.mem_insert.2 (.inl (by simp))
        have hmv : ∀ z, z ∈ loop ∨ z ∈ b :: rest →
            z ∈ loop.insert b ∨ z ∈ preds.getD b [] ++ rest := by
          intro z hz
          rcases hz with hz | hz
          · exact .inl (hloop z hz)
          rcases List.mem_cons.1 hz with rfl | hz
          · exact .inl hb'
          · exact .inr (List.mem_append_right _ hz)
        refine ⟨⟨hloop h i1, fun p hp hr => hmv p (i2 p hp hr), fun y hy hyh x hx hr => ?_⟩, ?_⟩
        · rcases Std.HashSet.mem_insert.1 hy with hy | hy
          · have : b = y := by simpa using hy
            subst this
            exact .inr (List.mem_append_left _ hx)
          · exact hmv x (i3 y hy hyh x hx hr)
        · simp only [List.length_append, List.length_cons]
          have hlen := outLen_insert List.length hc.1 (L := preds.toList) (by
            rw [Std.HashMap.map_fst_toList_eq_keys]; exact Std.HashMap.nodup_keys)
          rw [lookup_toList] at hlen
          split at hlen
          · simp only [Option.map_some, Option.getD_some] at hlen; omega
          · rename_i hnk
            simp only [Bool.not_eq_true] at hnk
            rw [Std.HashMap.getD_eq_fallback (by simpa using hnk)]
            simp only [Option.map_none, Option.getD_none] at hlen; simp; omega
      · rename_i hc
        cases hb
        have hmv : ∀ z, z ∈ reachable → z ∈ loop ∨ z ∈ b :: rest → z ∈ loop ∨ z ∈ rest := by
          intro z hr hz
          rcases hz with hz | hz
          · exact .inl hz
          rcases List.mem_cons.1 hz with rfl | hz
          · left
            rw [Std.HashSet.mem_iff_contains] at hr ⊢
            cases hcb : loop.contains z <;> simp_all
          · exact .inr hz
        refine ⟨⟨i1, fun p hp hr => hmv p hr (i2 p hp hr),
          fun y hy hyh x hx hr => hmv x hr (i3 y hy hyh x hx hr)⟩, ?_⟩
        simp only [List.length_cons]; omega
  · refine ⟨Std.HashSet.mem_insert.2 (.inl (by simp)), fun p hp _ => .inr hp, ?_⟩
    intro y hy hyh
    rcases Std.HashSet.mem_insert.1 hy with hy | hy
    · exact absurd (by simpa using hy) (Ne.symm hyh)
    · simp at hy
  · simp only [List.length_range', Std.HashMap.fold_eq_foldl_toList]
    have hle := outLen_le List.length (fun n kv => n + kv.2.length) (fun _ _ => Nat.le_refl _)
      (Std.HashSet.emptyWithCapacity.insert h) preds.toList 1
    omega

/-! ## A node's candidate -/

section chains
variable {idom : Std.HashMap String String} {root : String} {num : String → Nat}
  {rpoNum : Std.HashMap String Nat} {fuel : Nat}

/-- The candidate is the nearest common ancestor of the seed and of the mapped predecessors. -/
theorem candidate_spec (h : TreeOK idom root num) (hnum : ∀ x, rpoNum.getD x 0 = num x)
    (hfuel : ∀ x, idom.contains x = true → num x + 1 < fuel) :
    ∀ (ps : List String) (start : Option String),
      (∀ s, start = some s → idom.contains s = true) →
      match Dom.candidate idom rpoNum fuel start ps with
      | none => start = none ∧ ∀ p ∈ ps, idom.contains p = false
      | some c => idom.contains c = true ∧ ∀ y, Anc idom root c y ↔
          (∀ s, start = some s → Anc idom root s y) ∧
          (∀ p ∈ ps, idom.contains p = true → Anc idom root p y) := by
  intro ps
  induction ps with
  | nil =>
    intro start hs
    simp only [Dom.candidate, List.foldl_nil]
    cases start with
    | none => exact ⟨rfl, fun _ h => nomatch h⟩
    | some s =>
      exact ⟨hs s rfl, fun y => ⟨fun hy => ⟨fun s' e => by cases e; exact hy, fun _ h => nomatch h⟩,
        fun hy => hy.1 s rfl⟩⟩
  | cons p ps ih =>
    intro start hs
    simp only [Dom.candidate, List.foldl_cons] at ih ⊢
    by_cases hp : idom.contains p = true
    · simp only [hp, ↓reduceIte]
      -- The accumulator becomes `p`, or the meet of the old one and `p`.
      obtain ⟨acc', hacc'⟩ : ∃ a : Option String, a = some (Dom.meet idom rpoNum fuel start p) :=
        ⟨_, rfl⟩
      rw [← hacc']
      have hs' : ∀ s, acc' = some s → idom.contains s = true := by
        intro s e
        rw [hacc'] at e
        cases start with
        | none => cases e; exact hp
        | some cur => cases e; exact (idomIntersect_spec h hnum hfuel (hs cur rfl) hp).1
      have hstart : ∀ y, (∀ s, acc' = some s → Anc idom root s y) ↔
          (∀ s, start = some s → Anc idom root s y) ∧ Anc idom root p y := by
        intro y
        rw [hacc']
        cases start with
        | none => simp [Dom.meet]
        | some cur =>
          have := (idomIntersect_spec h hnum hfuel (hs cur rfl) hp).2 y
          simp only [Dom.meet, Option.some.injEq, forall_eq', this]
      have hih := ih acc' hs'
      split
      · rename_i heq
        rw [heq] at hih
        exact absurd hih.1 (by rw [hacc']; simp)
      · rename_i c heq
        rw [heq] at hih
        refine ⟨hih.1, fun y => (hih.2 y).trans ?_⟩
        rw [hstart]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun q hq hqc => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact h2
            · exact h3 q hq hqc⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, h3 p List.mem_cons_self hp⟩,
            fun q hq hqc => h3 q (List.mem_cons_of_mem _ hq) hqc⟩
    · have hp' : idom.contains p = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ↓reduceIte]
      have hih := ih start hs
      split
      · rename_i heq
        rw [heq] at hih
        exact ⟨hih.1, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp'
          · exact hih.2 q hq⟩
      · rename_i c heq
        rw [heq] at hih
        refine ⟨hih.1, fun y => (hih.2 y).trans ⟨fun ⟨h1, h3⟩ => ⟨h1, fun q hq hqc => ?_⟩,
          fun ⟨h1, h3⟩ => ⟨h1, fun q hq hqc => h3 q (List.mem_cons_of_mem _ hq) hqc⟩⟩⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [hp'] at hqc; cases hqc
        · exact h3 q hq hqc

/-! ## Walks and their retreating edges -/

/-- The number of retreating edges of a walk listed last first: steps `u → w` with
`num w ≤ num u`. -/
@[expose] def retreats (num : String → Nat) : List String → Nat
  | w :: u :: rest => (if num w ≤ num u then 1 else 0) + retreats num (u :: rest)
  | _ => 0

/-- Extending a walk by an edge adds one retreat or none. -/
theorem retreats_step (num : String → Nat) {u v : String} {rest : List String} :
    retreats num (v :: u :: rest) =
      (if num v ≤ num u then 1 else 0) + retreats num (u :: rest) := rfl

/-- A walk has fewer retreats than nodes. -/
private theorem retreats_lt_length (num : String → Nat) : ∀ ls : List String, ls ≠ [] →
    retreats num ls < ls.length
  | [], h => absurd rfl h
  | [_], _ => by simp [retreats]
  | w :: u :: rest, _ => by
    have hlt := retreats_lt_length num (u :: rest) (by simp)
    simp only [retreats, List.length_cons] at hlt ⊢
    split <;> omega

/-! ## Reverse-postorder numbers -/

/-- Folding inserts into a map leaves the lookup of a key that no inserted entry has unchanged. -/
private theorem foldl_insert_getD {L : List (String × Nat)} {x : String}
    (hx : ∀ e ∈ L, e.1 ≠ x) : ∀ (m : Std.HashMap String Nat),
    (L.foldl (fun m (e : String × Nat) => m.insert e.1 e.2) m).getD x 0 = m.getD x 0 := by
  induction L with
  | nil => intro m; rfl
  | cons e L ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih (fun e' he' => hx e' (List.mem_cons_of_mem _ he')), Std.HashMap.getD_insert]
    simp [hx e List.mem_cons_self]

/-- The map that `idomsFrom` builds from `zipIdx` gives each node of a list without
repeats its position. -/
theorem rpoNum_getD : ∀ (L : List String) (k : Nat), L.Nodup → ∀ (m : Std.HashMap String Nat)
    (x : String), x ∈ L →
    ((L.zipIdx k).foldl (fun m (e : String × Nat) => m.insert e.1 e.2) m).getD x 0 =
      k + L.idxOf x
  | [], _, _, _, _, hx => nomatch hx
  | a :: L, k, hnd, m, x, hx => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      rw [foldl_insert_getD (fun e he => by
        have hmem := (List.mem_zipIdx he).2.2
        intro e'
        exact hnd'.1 (by rw [← e', hmem]; exact List.getElem_mem _)),
        Std.HashMap.getD_insert]
      simp [List.idxOf_cons_self]
    · rw [rpoNum_getD L (k + 1) hnd'.2 _ x ((List.mem_cons.mp hx).resolve_left hxa)]
      rw [idxOf_cons_ne hxa]
      omega

end chains

/-! ## The correctness statement of `computeIdoms` -/

/-- `a` dominates `b` from `root` in the graph `succs`: every walk from `root` to `b` visits
`a`. -/
@[expose] def WalkDominates (succs : Std.HashMap String (List String)) (root a b : String) :
    Prop :=
  ∀ ls, Walk (Edge succs) root b ls → a ∈ ls

/-- `computeIdoms` is correct for `cfg`, if its labels are unique and its entry is a label.
Its first component is the reverse postorder from the entry: exactly the labels the entry reaches.
Its second maps each of those labels to its immediate dominator: the chain of `b` (`Anc`) lists
exactly the labels that dominate `b`; the entry maps to itself; every other label maps to one
listed before it. Unproved; theorems that need it take it as a hypothesis. -/
@[expose] def ComputeIdomsCorrectFor {P : PureExpr} {CmdT : Type}
    (cfg : CFG String (DetBlock String CmdT P)) : Prop :=
  cfg.labels.Nodup → cfg.entry ∈ cfg.labels →
    cfg.computeIdoms.1 = reversePostorderFrom cfg.succMap [cfg.entry] ∧
    (∀ b, b ∈ cfg.computeIdoms.1 ↔ b ∈ cfg.labels ∧ Reaches cfg.succMap cfg.entry b) ∧
    (∀ x, cfg.computeIdoms.2.contains x = true ↔ x ∈ cfg.computeIdoms.1) ∧
    (∀ b ∈ cfg.computeIdoms.1, ∀ a,
      Anc cfg.computeIdoms.2 cfg.entry b a ↔ WalkDominates cfg.succMap cfg.entry a b) ∧
    cfg.computeIdoms.2[cfg.entry]? = some cfg.entry ∧
    (∀ x ∈ cfg.computeIdoms.1, x ≠ cfg.entry →
      cfg.computeIdoms.2.getD x cfg.entry ∈ cfg.computeIdoms.1 ∧
      cfg.computeIdoms.1.idxOf (cfg.computeIdoms.2.getD x cfg.entry) <
        cfg.computeIdoms.1.idxOf x)

/-- `computeIdoms` is correct (`ComputeIdomsCorrectFor`) for every CFG whose blocks have
expressions `P` and commands `CmdT`. -/
@[expose] def ComputeIdomsCorrect (P : PureExpr) (CmdT : Type) : Prop :=
  ∀ cfg : CFG String (DetBlock String CmdT P), ComputeIdomsCorrectFor cfg

/-- A successor map built from blocks depends only on each block's label and successors. -/
theorem succMapWith_map_targets {B : Type} (s : B → List String) (bs : List (String × B)) :
    succMapWith s bs = succMapWith id (bs.map fun p => (p.1, s p.2)) := by
  simp only [succMapWith, List.foldl_map, id]

/-- A predecessor map built from blocks depends only on each block's label and successors. -/
theorem predMapWith_map_targets {B : Type} (s : B → List String) (bs : List (String × B)) :
    predMapWith s bs = predMapWith id (bs.map fun p => (p.1, s p.2)) := by
  simp only [predMapWith, List.forIn_map, id]

/-- `ComputeIdomsCorrectFor` carries over between two CFGs with the same entry and the same
block labels and branch targets, whatever their commands and expressions. -/
theorem ComputeIdomsCorrectFor.of_targets {P P' : PureExpr} {CmdT CmdT' : Type}
    {c : CFG String (DetBlock String CmdT P)} {c' : CFG String (DetBlock String CmdT' P')}
    (h : ComputeIdomsCorrectFor c) (he : c.entry = c'.entry)
    (hb : c.blocks.map (fun p => (p.1, p.2.transfer.targets)) =
      c'.blocks.map (fun p => (p.1, p.2.transfer.targets))) : ComputeIdomsCorrectFor c' := by
  have hl : c.labels = c'.labels := by
    simpa [List.map_map, Function.comp_def, CFG.labels] using congrArg (List.map Prod.fst) hb
  have hs : c.succMap = c'.succMap := by
    rw [succMap, succMap, succMapWith_map_targets, succMapWith_map_targets (bs := c'.blocks), hb]
  have hp : c.predMap = c'.predMap := by
    rw [predMap, predMap, predMapWith_map_targets, predMapWith_map_targets (bs := c'.blocks), hb]
  have hi : c.computeIdoms = c'.computeIdoms := by rw [computeIdoms, computeIdoms, hs, hp, he]
  unfold ComputeIdomsCorrectFor at h ⊢
  rw [← hl, ← hs, ← hi, ← he]
  exact h

end -- public section

end CFG
end Imperative
