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
import Strata.Util.HashMapProps
import Strata.DL.Imperative.CFGReachProps

/-! # Correctness of the dominator analysis

The goal: provided the root is a key of `succs` and `preds` lists exactly the predecessors of each
node under `succs`, `idomsFrom`, the Cooper-Harvey-Kennedy fixpoint behind `computeDominators`,
computes dominance exactly: for a key `b` of `succs` reachable from the root, the
immediate-dominator chain of `b` lists the nodes that every walk from the root to `b` visits.
Without the condition on `preds`, step 1 below fails: a parent can get a larger number than its
child. For a CFG with unique labels and the entry a label, where `predMap` lists exactly the
predecessors under `succMap`, `computeDominators_correct` (in
`Strata.DL.Imperative.CFGDominatorsCorrect`) builds on it: `dominates computeDominators a b = true`
(through `dominatorsOfIdoms`, which numbers the dominator tree depth first) holds exactly when every
walk from the entry to `b` visits `a`. That
`computePostIdoms`, the same fixpoint on the reversed graph from one added exit node, computes
post-dominance is not proved.

The proof follows the run of the fixpoint. It cannot start from the final state alone, because
the update leaves some wrong trees unchanged. Take root `0` and edges `0 → 1`, `1 → 2`, `1 → 1`,
`2 → 2`, and give both `1` and `2` the parent `0`. The predecessors of `2` are `1` and `2`, whose
nearest common ancestor is `0`, so the update keeps `0` as the parent of `2`; yet every walk to
`2` visits `1`. The run never reaches such a tree: its chains always contain every dominator.

Number the nodes by their position in the reverse postorder; the chain of `v` is
`v, idom v, idom (idom v), …, root`. The proof has three steps.

1. Every update keeps four invariants: the map is a tree (the root maps to itself; each parent
  has a smaller number than its child); the mapped nodes are in the reverse postorder; each chain
  contains every dominator of its node; and a dominator of `v` that lies on the chain of some `y`
  on `v`'s chain dominates `y`.
  Because an update starts from the node's current parent, chains only shrink.
2. After pass `k`, the chain of `v` lies on every walk from the root to `v` with fewer than `k`
  retreating edges (edges `u → w` where `w`'s number is at most `u`'s).
3. Every walk contains a walk with the same ends that repeats no node and has fewer retreating
  edges than there are nodes. So after as many passes as nodes, each chain is exactly the
  dominators of its node; a run that stops earlier has reached a state that a further pass leaves
  unchanged.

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
* `WalkDominates`, `ComputeIdomsCorrectFor`, `ComputeIdomsCorrect` (definitions, proved by
  `computeIdomsCorrect_holds`):
  dominance by walks; `computeIdoms` returns the reachable labels in reverse postorder with their
  immediate dominators, for one CFG and for all CFGs.
* `ComputeIdomsCorrectFor.of_targets`: the statement depends only on the entry and on each block's
  label and branch targets (`succMapWith_map_targets`, `predMapWith_map_targets`).
* `IdomInv.update`: one update keeps the four invariants and only shrinks chains.
* `PassInv.fold`: a pass keeps the invariants and bounds the chains by walks with few retreating
  edges.
* `idomInv_init`, `passes_iter`: the initial map meets the invariants; the early stop returns a
  state that is the last one allowed or that a further pass leaves unchanged.
* `stateAt_spec`, `stateAt_exact`: after `j` passes the chains lie on every walk with fewer than
  `j` retreating edges; after as many passes as nodes they are exact.
* `idomsFrom_correct`: the order lists exactly the reachable keys, the map is a tree over them,
  and each node's chain is exactly its dominators.
* `computeIdoms_correct`: the same for a CFG's `computeIdoms`, with each label's parent earlier
  in the order; `computeIdomsCorrect_holds`: so `ComputeIdomsCorrect` holds;
  `computeIdoms_mem_iff_labels_reachableLabels`,
  `computeIdoms_mem_iff_reachableLabels`: the order holds exactly the labels `reachableLabels`
  holds, so, when every target is a label, the two hold the same strings.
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
  intro m
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem? (m := m),
    Std.HashMap.getElem?_foldl_insert_of_not_mem (fun _ v => v) m (fun hmem => by
      obtain ⟨e, he, hex⟩ := List.mem_map.mp hmem
      exact hx e he hex)]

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
exactly the labels that dominate `b`, and every label other than the entry maps to one listed
before it. Proved by `computeIdomsCorrect_holds`. -/
@[expose] def ComputeIdomsCorrectFor {P : PureExpr} {CmdT : Type}
    (cfg : CFG String (BasicBlock String CmdT P)) : Prop :=
  cfg.labels.Nodup → cfg.entry ∈ cfg.labels →
    cfg.computeIdoms.1 = reversePostorderFrom cfg.succMap [cfg.entry] ∧
    (∀ b, b ∈ cfg.computeIdoms.1 ↔ b ∈ cfg.labels ∧ Reaches cfg.succMap cfg.entry b) ∧
    (∀ x, cfg.computeIdoms.2.contains x = true ↔ x ∈ cfg.computeIdoms.1) ∧
    (∀ b ∈ cfg.computeIdoms.1, ∀ a,
      Anc cfg.computeIdoms.2 cfg.entry b a ↔ WalkDominates cfg.succMap cfg.entry a b) ∧
    (∀ x ∈ cfg.computeIdoms.1, x ≠ cfg.entry →
      cfg.computeIdoms.2.getD x cfg.entry ∈ cfg.computeIdoms.1 ∧
      cfg.computeIdoms.1.idxOf (cfg.computeIdoms.2.getD x cfg.entry) <
        cfg.computeIdoms.1.idxOf x)

/-- `computeIdoms` is correct (`ComputeIdomsCorrectFor`) for every CFG whose blocks have
expressions `P` and commands `CmdT`. -/
@[expose] def ComputeIdomsCorrect (P : PureExpr) (CmdT : Type) : Prop :=
  ∀ cfg : CFG String (BasicBlock String CmdT P), ComputeIdomsCorrectFor cfg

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
    {c : CFG String (BasicBlock String CmdT P)} {c' : CFG String (BasicBlock String CmdT' P')}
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

/-! ## Changing one parent -/

section insert
variable {idom : Std.HashMap String String} {root : String} {num : String → Nat}
  {v n : String}

/-- Looking up `x` (defaulting to `x` itself) after setting `v`'s parent to `n` gives `n` if
`v = x`, and the old lookup otherwise. -/
private theorem parent_insert (x : String) :
    (idom.insert v n).getD x x = if v = x then n else idom.getD x x := by
  rw [Std.HashMap.getD_insert]; simp

/-- After setting `v`'s parent, the map holds `x` exactly when `x` is `v` or the old map
held `x`. -/
private theorem contains_insert_iff (x : String) :
    (idom.insert v n).contains x = true ↔ v = x ∨ idom.contains x = true := by
  rw [Std.HashMap.contains_insert]; simp

/-- A chain that does not reach `v` does not change. -/
private theorem Anc.insert_avoid (h : TreeOK idom root num) {x y : String}
    (hx : idom.contains x = true) (hnv : ¬ Anc idom root x v) :
    Anc (idom.insert v n) root x y ↔ Anc idom root x y := by
  constructor
  · intro hxy
    induction hxy with
    | refl => exact .refl _
    | @up x y hne _ ih =>
      have hxv : v ≠ x := fun e => hnv (e ▸ .refl _)
      rw [parent_insert] at ih; simp only [hxv, ↓reduceIte] at ih
      exact .up hne (ih (h.parent x hx hne).1 fun hpv => hnv (.up hne hpv))
  · intro hxy
    induction hxy with
    | refl => exact .refl _
    | @up x y hne _ ih =>
      have hxv : v ≠ x := fun e => hnv (e ▸ .refl _)
      refine .up hne ?_
      rw [parent_insert]; simp only [hxv, ↓reduceIte]
      exact ih (h.parent x hx hne).1 fun hpv => hnv (.up hne hpv)

/-- The part of a chain below `v` does not change. -/
private theorem Anc.insert_seg (h : TreeOK idom root num) {x y : String}
    (hx : idom.contains x = true) (hxy : Anc idom root x y) (hyv : Anc idom root y v) :
    Anc (idom.insert v n) root x y := by
  induction hxy with
  | refl => exact .refl _
  | @up x y hne hrest ih =>
    have hp := (h.parent x hx hne)
    have hxv : v ≠ x := by
      rintro rfl
      have := Anc.num_le h hp.1 (hrest.trans hyv)
      omega
    refine .up hne ?_
    rw [parent_insert]; simp only [hxv, ↓reduceIte]
    exact ih hp.1 hyv

/-- If the new parent is an ancestor of the old one, chains only shrink. -/
private theorem Anc.insert_shrink (h : TreeOK idom root num) (hn : idom.contains n = true)
    (hup : idom.contains v = true → Anc idom root (idom.getD v v) n) {x y : String}
    (hx : idom.contains x = true) (hxy : Anc (idom.insert v n) root x y) : Anc idom root x y := by
  induction hxy with
  | refl => exact .refl _
  | @up x y hne _ ih =>
    by_cases hxv : v = x
    · subst hxv
      rw [parent_insert] at ih; simp only [↓reduceIte] at ih
      exact .up hne ((hup hx).trans (ih hn))
    · rw [parent_insert] at ih; simp only [hxv, ↓reduceIte] at ih
      exact .up hne (ih (h.parent x hx hne).1)

end insert

/-! ## The invariants of the fixpoint -/

/-- `a` dominates `b` in the graph `succs` rooted at `root` (`WalkDominates`): every walk from
`root` to `b` visits `a`. If no walk reaches `b`, every node dominates it. -/
abbrev Dominates (succs : Std.HashMap String (List String)) (root a b : String) : Prop :=
  WalkDominates succs root a b

/-- A dominator of `v` other than `v` dominates each predecessor of `v`. -/
private theorem Dominates.pred {succs : Std.HashMap String (List String)} {root a v p : String}
    (h : Dominates succs root a v) (hav : a ≠ v) (hp : Edge succs p v) :
    Dominates succs root a p := by
  intro ls hw
  have := h _ (.step hw hp)
  rcases List.mem_cons.mp this with e | e
  · exact absurd e hav
  · exact e

/-- What holds of the immediate-dominator map after every update (step 1 in the module docstring):
the map is a tree; its nodes are in `rpo`; every chain contains all dominators of its node;
and the dominators of `x` above an ancestor `y` of `x` dominate `y`. -/
structure IdomInv (succs : Std.HashMap String (List String)) (root : String)
    (num : String → Nat) (rpo : List String) (idom : Std.HashMap String String) : Prop where
  tree : TreeOK idom root num
  sub : ∀ x, idom.contains x = true → x ∈ rpo
  over : ∀ x, idom.contains x = true → ∀ a, Dominates succs root a x → Anc idom root x a
  above : ∀ x, idom.contains x = true → ∀ y, Anc idom root x y → ∀ a,
    Dominates succs root a x → Anc idom root y a → Dominates succs root a y

section update
variable {succs preds : Std.HashMap String (List String)} {root : String}
  {num : String → Nat} {rpo : List String} {idom : Std.HashMap String String}
  {rpoNum : Std.HashMap String Nat} {fuel : Nat} {v n : String}

/-- **One update.** Updating `v` to its candidate `n` keeps the invariants; chains only shrink; and
the new chain of `v` is `v`, then the old chain of `n` (which `candidate_spec` makes the common
ancestors of the seed and the mapped predecessors). -/
theorem IdomInv.update (hI : IdomInv succs root num rpo idom)
    (hnum : ∀ x, rpoNum.getD x 0 = num x)
    (hfuel : ∀ x, idom.contains x = true → num x + 1 < fuel)
    (hinj : ∀ x y, x ∈ rpo → y ∈ rpo → num x = num y → x = y)
    (hpreds : ∀ p, p ∈ preds.getD v [] → Edge succs p v)
    (hv : v ∈ rpo) (hvr : v ≠ root)
    (hcond : idom.contains v = true ∨
      ∀ p ∈ preds.getD v [], idom.contains p = true → num p < num v)
    (hc : Dom.candidate idom rpoNum fuel idom[v]? (preds.getD v []) = some n) :
    IdomInv succs root num rpo (idom.insert v n) ∧
    (∀ x y, idom.contains x = true → Anc (idom.insert v n) root x y → Anc idom root x y) ∧
    (∀ y, Anc (idom.insert v n) root v y ↔ y = v ∨ Anc idom root n y) := by
  have ht := hI.tree
  -- The seed, when `v` is mapped, is its current parent.
  have hseed : ∀ s, idom[v]? = some s → s = idom.getD v v := fun s e => by
    rw [Std.HashMap.getD_eq_getD_getElem?, e]; rfl
  have hcv_of : ∀ s, idom[v]? = some s → idom.contains v = true := fun s e => by
    rw [Std.HashMap.contains_eq_isSome_getElem?, e]; rfl
  have hspec := candidate_spec ht hnum hfuel (preds.getD v []) idom[v]? (fun s e => by
    rw [hseed s e]; exact (ht.parent v (hcv_of s e) hvr).1)
  rw [hc] at hspec
  obtain ⟨hn, hanc⟩ := hspec
  have hstart_of : idom.contains v = true → idom[v]? = some (idom.getD v v) := fun hcv => by
    rw [Std.HashMap.getD_eq_getD_getElem?]
    rw [Std.HashMap.contains_eq_isSome_getElem?] at hcv
    cases e : idom[v]? with
    | none => rw [e] at hcv; cases hcv
    | some _ => rfl
  -- Is some predecessor processed, when `v` is not?
  have hpred_ex : idom.contains v = false →
      ∃ p ∈ preds.getD v [], idom.contains p = true := by
    intro hcv
    refine Classical.byContradiction fun hno => ?_
    have hnv : Anc idom root n v := (hanc v).mpr
      ⟨(fun s e => by have := hcv_of s e; rw [hcv] at this; cases this),
       (fun p hp hpc => absurd ⟨p, hp, hpc⟩ hno)⟩
    have := hnv.mem ht hn
    rw [hcv] at this; cases this
  have hnn := (hanc n).mp (.refl n)
  have hn_num : num n < num v := by
    by_cases hcv : idom.contains v = true
    · have := hnn.1 _ (hstart_of hcv)
      have h1 := (Anc.num_le ht (ht.parent v hcv hvr).1 this).1
      have h2 := (ht.parent v hcv hvr).2
      omega
    · have hcv' : idom.contains v = false := by simpa using hcv
      obtain ⟨p, hp, hpc⟩ := hpred_ex hcv'
      have h1 := (Anc.num_le ht hpc (hnn.2 p hp hpc)).1
      have h2 := hcond.resolve_left hcv p hp hpc
      omega
  have hup : idom.contains v = true → Anc idom root (idom.getD v v) n := fun hcv =>
    hnn.1 _ (hstart_of hcv)
  have hnv : ¬ Anc idom root n v := fun h' => by
    have := (Anc.num_le ht hn h').1; omega
  -- The new tree.
  have ht' : TreeOK (idom.insert v n) root num := by
    refine ⟨?_, ht.root_num, fun x hx hxr => ?_, fun x y hx hy hxy => ?_⟩
    · rw [Std.HashMap.getElem?_insert]
      simp only [beq_iff_eq, hvr, ↓reduceIte, ht.root_self]
    · rw [contains_insert_iff] at hx
      rw [parent_insert]
      by_cases hxv : v = x
      · subst hxv; simp only [↓reduceIte]
        exact ⟨(contains_insert_iff n).mpr (.inr hn), hn_num⟩
      · simp only [hxv, ↓reduceIte]
        have hx' := hx.resolve_left hxv
        exact ⟨(contains_insert_iff _).mpr (.inr (ht.parent x hx' hxr).1), (ht.parent x hx' hxr).2⟩
    · rw [contains_insert_iff] at hx hy
      have hxr : x ∈ rpo := hx.elim (fun e => e ▸ hv) (hI.sub x)
      have hyr : y ∈ rpo := hy.elim (fun e => e ▸ hv) (hI.sub y)
      exact hinj x y hxr hyr hxy
  have hshrink : ∀ x y, idom.contains x = true → Anc (idom.insert v n) root x y →
      Anc idom root x y := fun x y hx hxy => Anc.insert_shrink ht hn hup hx hxy
  have hvchain : ∀ y, Anc (idom.insert v n) root v y ↔ y = v ∨ Anc idom root n y := by
    intro y
    constructor
    · intro hy
      cases hy with
      | refl => exact .inl rfl
      | up _ h' =>
        rw [parent_insert] at h'; simp only [↓reduceIte] at h'
        exact .inr ((Anc.insert_avoid ht hn hnv).mp h')
    · rintro (rfl | hy)
      · exact .refl _
      · refine .up hvr ?_
        rw [parent_insert]; simp only [↓reduceIte]
        exact (Anc.insert_avoid ht hn hnv).mpr hy
  -- Over-approximation at `v`.
  have hover_v : ∀ a, Dominates succs root a v → Anc (idom.insert v n) root v a := by
    intro a ha
    rw [hvchain]
    by_cases hav : a = v
    · exact .inl hav
    · refine .inr ((hanc a).mpr ⟨fun s e => ?_, fun p hp hpc => ?_⟩)
      · rw [hseed s e]
        exact (hI.over v (hcv_of s e) a ha).of_ne hav
      · exact hI.over p hpc a (ha.pred hav (hpreds p hp))
  refine ⟨⟨ht', fun x hx => ?_, fun x hx a ha => ?_, fun x hx y hxy a ha hya => ?_⟩,
    hshrink, hvchain⟩
  · rw [contains_insert_iff] at hx
    exact hx.elim (fun e => e ▸ hv) (hI.sub x)
  · rw [contains_insert_iff] at hx
    by_cases hxv : v = x
    · subst hxv; exact hover_v a ha
    · have hx' := hx.resolve_left hxv
      have hold := hI.over x hx' a ha
      by_cases hxv' : Anc idom root x v
      · rcases Nat.le_total (num v) (num a) with hle | hle
        · exact Anc.insert_seg ht hx' hold (Anc.linear ht hx' hxv' hold hle)
        · have hva : Anc idom root v a := Anc.linear ht hx' hold hxv' hle
          have hdv : Dominates succs root a v := hI.above x hx' v hxv' a ha hva
          exact (Anc.insert_seg ht hx' hxv' (.refl v)).trans (hover_v a hdv)
      · exact (Anc.insert_avoid ht hx' hxv').mpr hold
  · rw [contains_insert_iff] at hx
    by_cases hxv : v = x
    · subst hxv
      rcases (hvchain y).mp hxy with rfl | hny
      · exact ha
      · have hy := hny.mem ht hn
        have hyv : ¬ Anc idom root y v := fun h' => hnv (hny.trans h')
        have hya' := (Anc.insert_avoid ht hy hyv).mp hya
        by_cases hcv : idom.contains v = true
        · have hvy : Anc idom root v y := .up hvr ((hup hcv).trans hny)
          exact hI.above v hcv y hvy a ha hya'
        · obtain ⟨p, hp, hpc⟩ := hpred_ex (by simpa using hcv)
          have hpy : Anc idom root p y := (hnn.2 p hp hpc).trans hny
          have hav : a ≠ v := by
            rintro rfl
            exact hyv hya'
          exact hI.above p hpc y hpy a (ha.pred hav (hpreds p hp)) hya'
    · have hx' := hx.resolve_left hxv
      have hxy' := hshrink x y hx' hxy
      have hy := hxy'.mem ht hx'
      exact hI.above x hx' y hxy' a ha (hshrink y a hy hya)

end update

/-! ## One pass -/

section pass
variable {succs preds : Std.HashMap String (List String)} {root : String}
  {num : String → Nat} {rpo : List String} {rpoNum : Std.HashMap String Nat} {fuel : Nat}

/-- `Bound k σ v`: if a walk from the root to `v` has fewer than `k` retreating edges, then `v` is
mapped and the walk contains `v`'s chain (step 2 in the module docstring). -/
@[expose] def Bound (succs : Std.HashMap String (List String)) (root : String)
    (num : String → Nat) (k : Nat) (idom : Std.HashMap String String) (v : String) : Prop :=
  ∀ ls, Walk (Edge succs) root v ls → retreats num ls < k →
    idom.contains v = true ∧ ∀ y, Anc idom root v y → y ∈ ls

/-- `Bound` survives chains that only shrink over a growing map. -/
private theorem Bound.mono {k : Nat} {σ σ' : Std.HashMap String String} {v : String}
    (h : Bound succs root num k σ v) (hdom : ∀ x, σ.contains x = true → σ'.contains x = true)
    (hshr : ∀ x y, σ.contains x = true → Anc σ' root x y → Anc σ root x y) :
    Bound succs root num k σ' v := fun ls hw hr => by
  obtain ⟨hc, hch⟩ := h ls hw hr
  exact ⟨hdom v hc, fun y hy => hch y (hshr v y hc hy)⟩

/-- The setting of a pass: `rpo` is a list without repeats that contains every key a walk from
the root reaches (any order: the order matters only for the first pass, `zero_walk`); `num`
gives positions in it; `preds` the reversed edges; and `fuel` exceeds every position by more
than one. -/
structure PassSetting (succs preds : Std.HashMap String (List String)) (root : String)
    (num : String → Nat) (rpo : List String) (rpoNum : Std.HashMap String Nat)
    (fuel : Nat) : Prop where
  nodup : rpo.Nodup
  num_eq : ∀ x, rpoNum.getD x 0 = num x
  num_idx : ∀ x ∈ rpo, num x = rpo.idxOf x
  fuel_gt : ∀ x ∈ rpo, num x + 1 < fuel
  preds_iff : ∀ p v, p ∈ preds.getD v [] ↔ Edge succs p v
  reach : ∀ v ls, Walk (Edge succs) root v ls → succs.contains v = true → v ∈ rpo

/-- Numbers are injective on the order. -/
private theorem PassSetting.inj (hs : PassSetting succs preds root num rpo rpoNum fuel) :
    ∀ x y, x ∈ rpo → y ∈ rpo → num x = num y → x = y := by
  intro x y hx hy hxy
  rw [hs.num_idx x hx, hs.num_idx y hy] at hxy
  have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  simp only [hxy] at e1
  exact e1.symm.trans e2

/-- In a list `done ++ v :: todo` with no duplicates, `x` is in `done` exactly when `x` is in
the list and comes before `v`. -/
private theorem idx_split {done todo : List String} {v x : String}
    (hnd : (done ++ v :: todo).Nodup) :
    (x ∈ done ↔ x ∈ done ++ v :: todo ∧ (done ++ v :: todo).idxOf x <
      (done ++ v :: todo).idxOf v) := by
  have hv : v ∉ done := fun h => by
    have := (List.nodup_append.mp hnd).2.2 v h v List.mem_cons_self; exact this rfl
  simp only [List.idxOf_append, hv, ↓reduceIte, List.idxOf_cons_self, Nat.zero_add]
  constructor
  · intro hx
    simp only [hx, ↓reduceIte]
    exact ⟨List.mem_append_left _ hx, List.idxOf_lt_length_of_mem hx⟩
  · rintro ⟨-, hlt⟩
    by_cases hx : x ∈ done
    · exact hx
    · simp only [hx, ↓reduceIte] at hlt; omega

/-- The invariant of a pass from `σ₀`, after the prefix `done` of `rpo`. -/
structure PassInv (succs preds : Std.HashMap String (List String)) (root : String)
    (num : String → Nat) (rpo : List String) (k : Nat) (σ₀ : Std.HashMap String String)
    (done : List String) (st : Std.HashMap String String × Bool) : Prop where
  inv : IdomInv succs root num rpo st.1
  shrink : ∀ x y, σ₀.contains x = true → Anc st.1 root x y → Anc σ₀ root x y
  grow : ∀ x, σ₀.contains x = true → st.1.contains x = true
  new : ∀ x, st.1.contains x = true → σ₀.contains x = true ∨ x ∈ done
  done_bound : ∀ v ∈ done, Bound succs root num k st.1 v
  prev_bound : ∀ v ∈ rpo, Bound succs root num (k - 1) st.1 v
  same : st.2 = false → st.1 = σ₀

/-- **One step of a pass.** Processing the next node of `rpo` keeps the pass invariant, and
gives that node `Bound` at `k`: if a walk from the root to it has fewer than `k` retreating
edges, it is mapped and the walk contains its whole chain. -/
private theorem PassInv.step (hs : PassSetting succs preds root num rpo rpoNum fuel) {k : Nat}
    {σ₀ : Std.HashMap String String} {done todo : List String} {v : String}
    {st : Std.HashMap String String × Bool}
    (hsplit : rpo = done ++ v :: todo)
    (hfirst : ∀ w ∈ rpo, σ₀.contains w = false → ∀ x, σ₀.contains x = true → num x < num w)
    (h : PassInv succs preds root num rpo k σ₀ done st) :
    PassInv succs preds root num rpo k σ₀ (done ++ [v])
      (Dom.passStep preds root rpoNum fuel st v) := by
  have hv : v ∈ rpo := by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
  have hnd : (done ++ v :: todo).Nodup := hsplit ▸ hs.nodup
  have hdone : ∀ x, x ∈ done ↔ x ∈ rpo ∧ num x < num v := by
    intro x
    rw [idx_split hnd, ← hsplit]
    constructor
    · rintro ⟨hx, hlt⟩; exact ⟨hx, by rw [hs.num_idx x hx, hs.num_idx v hv]; exact hlt⟩
    · rintro ⟨hx, hlt⟩; exact ⟨hx, by rw [hs.num_idx x hx, hs.num_idx v hv] at hlt; exact hlt⟩
  have ht := h.inv.tree
  have hfuel : ∀ x, st.1.contains x = true → num x + 1 < fuel := fun x hx =>
    hs.fuel_gt x (h.inv.sub x hx)
  -- For a walk to `v` with fewer than `k` retreats, its last predecessor is processed and its
  -- chain lies on the walk.
  have hlast : ∀ ls, Walk (Edge succs) root v ls → retreats num ls < k → v ≠ root →
      ∃ u ls', ls = v :: ls' ∧ Edge succs u v ∧ st.1.contains u = true ∧
        ∀ y, Anc st.1 root u y → y ∈ ls' := by
    intro ls hw hr hvr
    cases hw with
    | refl => exact absurd rfl hvr
    | @step u _ ls' hw' he =>
      obtain ⟨rest, rfl⟩ := hw'.head
      have hu : u ∈ rpo := hs.reach u _ hw' (contains_of_edge he)
      rw [retreats_step] at hr
      by_cases hle : num v ≤ num u
      · simp only [hle, ↓reduceIte] at hr
        obtain ⟨hc, hch⟩ := h.prev_bound u hu _ hw' (by omega)
        exact ⟨u, _, rfl, he, hc, hch⟩
      · simp only [hle, ↓reduceIte, Nat.zero_add] at hr
        obtain ⟨hc, hch⟩ := h.done_bound u ((hdone u).mpr ⟨hu, by omega⟩) _ hw' hr
        exact ⟨u, _, rfl, he, hc, hch⟩
  have hrootB : Bound succs root num k st.1 root := fun ls hw _ =>
    ⟨ht.root_mem, fun y hy => by rw [hy.root_eq]; exact hw.start_mem⟩
  -- The pieces that do not change when the state does not.
  have keep : ∀ (hvb : Bound succs root num k st.1 v),
      PassInv succs preds root num rpo k σ₀ (done ++ [v]) st := fun hvb =>
    ⟨h.inv, h.shrink, h.grow, fun x hx => (h.new x hx).imp_right (List.mem_append_left _),
      fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact h.done_bound w hw
        · rw [List.mem_singleton.mp hw]; exact hvb,
      h.prev_bound, h.same⟩
  unfold Dom.passStep
  by_cases hvr : v = root
  · subst hvr; simp only [beq_self_eq_true, ↓reduceIte]; exact keep hrootB
  · have hvr' : (v == root) = false := by simpa using hvr
    simp only [hvr', Bool.false_eq_true, ↓reduceIte]
    have hseed : ∀ s, st.1[v]? = some s → st.1.contains s = true := fun s e => by
      have hcv : st.1.contains v = true := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, e]; rfl
      have : s = st.1.getD v v := by rw [Std.HashMap.getD_eq_getD_getElem?, e]; rfl
      rw [this]; exact (ht.parent v hcv hvr).1
    have hspec := candidate_spec ht hs.num_eq hfuel (preds.getD v []) st.1[v]? hseed
    split
    · -- No candidate: no walk with few retreats reaches `v`.
      rename_i hnone
      rw [hnone] at hspec
      refine keep fun ls hw hr => ?_
      obtain ⟨u, -, -, he, hc, -⟩ := hlast ls hw hr hvr
      have := hspec.2 u ((hs.preds_iff u v).mpr he)
      rw [hc] at this; cases this
    · rename_i n hn
      rw [hn] at hspec
      obtain ⟨hnc, hanc⟩ := hspec
      -- From a walk's last predecessor, the candidate's chain lies on the walk.
      have hnchain : ∀ ls, Walk (Edge succs) root v ls → retreats num ls < k →
          ∃ ls', ls = v :: ls' ∧ ∀ y, Anc st.1 root n y → y ∈ ls' := by
        intro ls hw hr
        obtain ⟨u, ls', e, he, hc, hch⟩ := hlast ls hw hr hvr
        exact ⟨ls', e, fun y hy => hch y (((hanc y).mp hy).2 u ((hs.preds_iff u v).mpr he) hc)⟩
      split
      · -- The candidate is the current parent.
        rename_i heq
        have heq' : st.1[v]? = some n := by simpa using heq
        refine keep fun ls hw hr => ?_
        obtain ⟨ls', e, hch⟩ := hnchain ls hw hr
        have hcv : st.1.contains v = true := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, heq']; rfl
        refine ⟨hcv, fun y hy => ?_⟩
        rw [e]
        cases hy with
        | refl => exact List.mem_cons_self
        | up _ h' =>
          have : st.1.getD v v = n := by rw [Std.HashMap.getD_eq_getD_getElem?, heq']; rfl
          rw [this] at h'
          exact List.mem_cons_of_mem _ (hch y h')
      · -- An update.
        have hcond : st.1.contains v = true ∨
            ∀ p ∈ preds.getD v [], st.1.contains p = true → num p < num v := by
          by_cases hcv : st.1.contains v = true
          · exact .inl hcv
          · right
            intro p hp hpc
            have hcv0 : σ₀.contains v = false := by
              cases e : σ₀.contains v
              · rfl
              · exact absurd (h.grow v e) hcv
            rcases h.new p hpc with h0 | hd
            · exact hfirst v hv hcv0 p h0
            · exact ((hdone p).mp hd).2
        obtain ⟨hI', hshr, hvch⟩ := IdomInv.update h.inv hs.num_eq hfuel hs.inj
          (fun p hp => (hs.preds_iff p v).mp hp) hv hvr hcond hn
        have hgrow : ∀ x, st.1.contains x = true → (st.1.insert v n).contains x = true :=
          fun x hx => by rw [Std.HashMap.contains_insert]; simp [hx]
        refine ⟨hI', fun x y hx hy => h.shrink x y hx (hshr x y (h.grow x hx) hy),
          fun x hx => hgrow x (h.grow x hx), fun x hx => ?_, fun w hw => ?_,
          fun w hw => (h.prev_bound w hw).mono hgrow hshr, fun e => by cases e⟩
        · rw [Std.HashMap.contains_insert] at hx
          simp only [Bool.or_eq_true, beq_iff_eq] at hx
          rcases hx with rfl | hx
          · exact .inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          · exact (h.new x hx).imp_right (List.mem_append_left _)
        · rcases List.mem_append.mp hw with hw | hw
          · exact (h.done_bound w hw).mono hgrow hshr
          · rw [List.mem_singleton.mp hw]
            intro ls hwk hr
            obtain ⟨ls', e, hch⟩ := hnchain ls hwk hr
            refine ⟨by rw [Std.HashMap.contains_insert]; simp, fun y hy => ?_⟩
            rw [e]
            rcases (hvch y).mp hy with rfl | hy
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hch y hy)

/-- A whole pass keeps the invariant and gives every node of `rpo` `Bound` at `k`: if a walk
from the root to the node has fewer than `k` retreating edges, the node is mapped and the walk
contains its whole chain. -/
theorem PassInv.fold (hs : PassSetting succs preds root num rpo rpoNum fuel) {k : Nat}
    {σ₀ : Std.HashMap String String}
    (hfirst : ∀ w ∈ rpo, σ₀.contains w = false → ∀ x, σ₀.contains x = true → num x < num w) :
    ∀ (todo done : List String) (st : Std.HashMap String String × Bool), rpo = done ++ todo →
      PassInv succs preds root num rpo k σ₀ done st →
      PassInv succs preds root num rpo k σ₀ rpo
        (todo.foldl (Dom.passStep preds root rpoNum fuel) st) := by
  intro todo
  induction todo with
  | nil => intro done st e h; rw [List.foldl_nil]; rw [List.append_nil] at e; rw [e]; exact e ▸ h
  | cons v todo ih =>
    intro done st e h
    rw [List.foldl_cons]
    exact ih (done ++ [v]) _ (by rw [e]; simp) (h.step hs e hfirst)

end pass

/-! ## Repeated passes -/

section iterate
variable {preds : Std.HashMap String (List String)} {root : String}
  {rpo : List String} {rpoNum : Std.HashMap String Nat} {fuel : Nat}

/-- The passes, applied without the early stop. -/
@[expose] def iterPass (preds : Std.HashMap String (List String)) (root : String)
    (rpoNum : Std.HashMap String Nat) (fuel : Nat) (rpo : List String) :
    Nat → Std.HashMap String String → Std.HashMap String String
  | 0, σ => σ
  | j + 1, σ => iterPass preds root rpoNum fuel rpo j (Dom.pass preds root rpoNum fuel rpo σ).1

/-- `a + b` passes are `a` passes, then `b`. -/
theorem iterPass_add (a b : Nat) (σ : Std.HashMap String String) :
    iterPass preds root rpoNum fuel rpo (a + b) σ =
      iterPass preds root rpoNum fuel rpo b (iterPass preds root rpoNum fuel rpo a σ) := by
  induction a generalizing σ with
  | zero => simp [iterPass]
  | succ a ih => rw [Nat.add_right_comm, iterPass, iterPass, ih]

/-- A state that a pass leaves unchanged stays unchanged. -/
theorem iterPass_fix {σ : Std.HashMap String String}
    (hfix : (Dom.pass preds root rpoNum fuel rpo σ).1 = σ) :
    ∀ j, iterPass preds root rpoNum fuel rpo j σ = σ := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [iterPass, hfix, ih]

/-- If a fold of `passStep` ends with its change flag `false`, the flag was `false` at the start
and the fold left the map as it was. -/
private theorem passStep_flag (preds : Std.HashMap String (List String)) (root : String)
    (rpoNum : Std.HashMap String Nat) (fuel : Nat) :
    ∀ (L : List String) (st : Std.HashMap String String × Bool),
      (L.foldl (Dom.passStep preds root rpoNum fuel) st).2 = false →
        st.2 = false ∧ (L.foldl (Dom.passStep preds root rpoNum fuel) st).1 = st.1 := by
  intro L
  induction L with
  | nil => intro st h; exact ⟨h, rfl⟩
  | cons l L ih =>
    intro st h
    rw [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2⟩ := ih _ h
    rw [h2]
    unfold Dom.passStep at h1 ⊢
    split
    · exact ⟨by simpa [*] using h1, rfl⟩
    · split
      · exact ⟨by simpa [*] using h1, rfl⟩
      · split
        · exact ⟨by simpa [*] using h1, rfl⟩
        · rename_i hne; simp only [*] at h1; cases h1

/-- `Dom.passes` ends at some iterate that is the last one allowed or a fixpoint. -/
theorem passes_iter : ∀ (j : Nat) (σ : Std.HashMap String String), ∃ m,
    Dom.passes preds root rpoNum fuel rpo j σ = iterPass preds root rpoNum fuel rpo m σ ∧
    (m = j ∨ (Dom.pass preds root rpoNum fuel rpo
      (iterPass preds root rpoNum fuel rpo m σ)).1 = iterPass preds root rpoNum fuel rpo m σ) := by
  intro j
  induction j with
  | zero => intro σ; exact ⟨0, rfl, .inl rfl⟩
  | succ j ih =>
    intro σ
    simp only [Dom.passes]
    cases hch : (Dom.pass preds root rpoNum fuel rpo σ).2 with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨m, e, hm⟩ := ih (Dom.pass preds root rpoNum fuel rpo σ).1
      refine ⟨m + 1, by rw [e]; rfl, ?_⟩
      rcases hm with rfl | hm
      · exact .inl rfl
      · right; rw [iterPass]; exact hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsame := (passStep_flag preds root rpoNum fuel rpo (σ, false) hch).2
      refine ⟨0, hsame, .inr ?_⟩
      exact hsame

end iterate

/-! ## The whole fixpoint -/

section final
variable {succs preds : Std.HashMap String (List String)} {root : String}

/-- A node of a walk other than its last has an outgoing edge. -/
theorem Walk.mem_edge {R : String → String → Prop} {a b : String} {ls : List String}
    (h : Walk R a b ls) {x : String} (hx : x ∈ ls) (hxb : x ≠ b) : ∃ y, R x y := by
  induction h with
  | refl => exact absurd (List.mem_singleton.mp hx) hxb
  | @step u w ls hw hr ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd rfl hxb
    · by_cases hxu : x = u
      · subst hxu; exact ⟨_, hr⟩
      · exact ih hx hxu

/-- The positions of `idomsFrom`'s order, as a function. -/
@[expose] def rpoNumOf (succs : Std.HashMap String (List String)) (root : String) :
    Std.HashMap String Nat :=
  (reversePostorderFrom succs [root]).zipIdx.foldl (fun m (l, i) => m.insert l i) {}

/-- `idomsFrom` runs its passes in a `PassSetting`: if the root is a key of `succs` and `preds`
lists exactly the predecessors of each node, then the reverse postorder from the root, numbered by
its positions, with fuel one more than its length, is the setting of every pass. -/
theorem passSetting (hroot : succs.contains root = true)
    (hpreds : ∀ p v, p ∈ preds.getD v [] ↔ Edge succs p v) :
    PassSetting succs preds root (fun x => (rpoNumOf succs root).getD x 0)
      (reversePostorderFrom succs [root]) (rpoNumOf succs root)
      ((reversePostorderFrom succs [root]).length + 1) := by
  have hnd := reversePostorderFrom_nodup hroot
  have hidx : ∀ x ∈ reversePostorderFrom succs [root],
      (rpoNumOf succs root).getD x 0 = (reversePostorderFrom succs [root]).idxOf x := by
    intro x hx
    have := rpoNum_getD _ 0 hnd {} x hx
    rw [Nat.zero_add] at this
    exact this
  refine ⟨hnd, fun _ => rfl, hidx, fun x hx => ?_, hpreds, fun v ls hw hv => ?_⟩
  · rw [hidx x hx]; have := List.idxOf_lt_length_of_mem hx; omega
  · exact (reversePostorderFrom_mem_iff hroot v).mpr ⟨hv, ls, hw⟩

/-- Every node of the order is reached by a walk without retreating edges. -/
theorem zero_walk (hroot : succs.contains root = true) {num : String → Nat}
    (hnum : ∀ x ∈ reversePostorderFrom succs [root],
      num x = (reversePostorderFrom succs [root]).idxOf x) :
    ∀ v ∈ reversePostorderFrom succs [root], ∃ ls, Walk (Edge succs) root v ls ∧
      retreats num ls = 0 := by
  intro v hv
  induction h : (reversePostorderFrom succs [root]).idxOf v using Nat.strongRecOn generalizing v
  rename_i i ih
  by_cases hvr : v = root
  · subst hvr; exact ⟨_, .refl _, rfl⟩
  · obtain ⟨p, hp, he, hlt⟩ := reversePostorderFrom_parent hroot hv hvr
    obtain ⟨ls, hw, hr⟩ := ih _ (h ▸ hlt) p hp rfl
    obtain ⟨rest, rfl⟩ := hw.head
    refine ⟨_, .step hw he, ?_⟩
    rw [retreats_step, hr, hnum v hv, hnum p hp]
    simp only [Nat.add_zero, ite_eq_right_iff, Nat.one_ne_zero, imp_false, Nat.not_le]
    exact hlt

/-- The fixpoint's first state: the map `{root ↦ root}` satisfies `IdomInv`, if the root is a key
of `succs` and has number 0. -/
theorem idomInv_init (hroot : succs.contains root = true) {num : String → Nat}
    (hnum0 : num root = 0) :
    IdomInv succs root num (reversePostorderFrom succs [root])
      (Std.HashMap.emptyWithCapacity.insert root root) := by
  have hc : ∀ x, (Std.HashMap.emptyWithCapacity.insert root root :
      Std.HashMap String String).contains x = true ↔ x = root := by
    intro x
    rw [Std.HashMap.contains_insert, Std.HashMap.contains_emptyWithCapacity]
    simp only [Bool.or_false, beq_iff_eq]
    exact eq_comm
  have hanc : ∀ y, Anc (Std.HashMap.emptyWithCapacity.insert root root) root root y → y = root :=
    fun y h => h.root_eq
  refine ⟨⟨by simp, hnum0, fun x hx hxr => absurd ((hc x).mp hx) hxr,
    fun x y hx hy _ => ((hc x).mp hx).trans ((hc y).mp hy).symm⟩, fun x hx => ?_,
    fun x hx a ha => ?_, fun x hx y hxy a ha hya => ?_⟩
  · rw [(hc x).mp hx]
    exact (reversePostorderFrom_mem_iff hroot root).mpr ⟨hroot, _, .refl root⟩
  · rw [(hc x).mp hx] at ha ⊢
    have := ha _ (.refl root)
    rw [List.mem_singleton.mp this]; exact .refl _
  · rw [(hc x).mp hx] at hxy ha
    have hy := hanc y hxy
    rw [hy] at hya ⊢
    have ha' := hanc a hya
    rw [ha'] at ha ⊢
    exact ha

end final

section main
variable {succs preds : Std.HashMap String (List String)} {root : String}

/-- A tree stays a tree under a numbering that agrees on the mapped nodes. -/
private theorem TreeOK.congr {idom : Std.HashMap String String} {num num' : String → Nat}
    (h : TreeOK idom root num) (hn : ∀ x, idom.contains x = true → num x = num' x) :
    TreeOK idom root num' where
  root_self := h.root_self
  root_num := by rw [← hn root h.root_mem]; exact h.root_num
  parent x hx hr := by
    obtain ⟨h1, h2⟩ := h.parent x hx hr
    exact ⟨h1, by rw [← hn _ h1, ← hn _ hx]; exact h2⟩
  inj x y hx hy e := h.inj x y hx hy (by rw [hn x hx, hn y hy]; exact e)

/-- The `j`-th state of the fixpoint, without the early stop. -/
@[expose] def stateAt (succs preds : Std.HashMap String (List String)) (root : String)
    (j : Nat) : Std.HashMap String String :=
  iterPass preds root (rpoNumOf succs root) ((reversePostorderFrom succs [root]).length + 1)
    (reversePostorderFrom succs [root]) j (Std.HashMap.emptyWithCapacity.insert root root)

/-- **Every pass.** After `j` passes the invariants hold, every walk with fewer than
`j` retreating edges contains its end's chain, and from pass 1 on every node of the order is
mapped. -/
theorem stateAt_spec (hroot : succs.contains root = true)
    (hpreds : ∀ p v, p ∈ preds.getD v [] ↔ Edge succs p v) :
    ∀ j, IdomInv succs root (fun x => (rpoNumOf succs root).getD x 0)
        (reversePostorderFrom succs [root]) (stateAt succs preds root j) ∧
      (∀ v ∈ reversePostorderFrom succs [root],
        Bound succs root (fun x => (rpoNumOf succs root).getD x 0) j
          (stateAt succs preds root j) v) ∧
      (1 ≤ j → ∀ v ∈ reversePostorderFrom succs [root],
        (stateAt succs preds root j).contains v = true) := by
  have hs := passSetting hroot hpreds (preds := preds)
  have hnum0 : (rpoNumOf succs root).getD root 0 = 0 := by
    rw [hs.num_idx root ((reversePostorderFrom_mem_iff hroot root).mpr ⟨hroot, _, .refl _⟩),
      reversePostorderFrom_idxOf_root hroot]
  intro j
  induction j with
  | zero =>
    exact ⟨idomInv_init hroot hnum0, fun v _ ls _ hr => absurd hr (Nat.not_lt_zero _),
      fun h => absurd h (by omega)⟩
  | succ j ih =>
    obtain ⟨hI, hB, hall⟩ := ih
    have hstep : stateAt succs preds root (j + 1) =
        (Dom.pass preds root (rpoNumOf succs root) ((reversePostorderFrom succs [root]).length + 1)
          (reversePostorderFrom succs [root]) (stateAt succs preds root j)).1 := by
      unfold stateAt; rw [iterPass_add]; rfl
    have hfirst : ∀ w ∈ reversePostorderFrom succs [root],
        (stateAt succs preds root j).contains w = false → ∀ x,
          (stateAt succs preds root j).contains x = true →
          (rpoNumOf succs root).getD x 0 < (rpoNumOf succs root).getD w 0 := by
      intro w hw hwc x hx
      cases j with
      | zero =>
        have hxr : x = root := by
          have := hx
          simp only [stateAt, iterPass, Std.HashMap.contains_insert,
            Std.HashMap.contains_emptyWithCapacity, Bool.or_false, beq_iff_eq] at this
          exact this.symm
        have hwr : w ≠ root := by
          rintro rfl
          simp [stateAt, iterPass, Std.HashMap.contains_insert] at hwc
        rw [hxr, hnum0]
        rcases Nat.eq_zero_or_pos ((rpoNumOf succs root).getD w 0) with h0 | h0
        · exact absurd (hs.inj w root hw ((reversePostorderFrom_mem_iff hroot root).mpr
            ⟨hroot, _, .refl _⟩) (by rw [h0, hnum0])) hwr
        · exact h0
      | succ j => rw [hall (by omega) w hw] at hwc; cases hwc
    have hfold := PassInv.fold hs hfirst (k := j + 1) (reversePostorderFrom succs [root]) []
      (stateAt succs preds root j, false) (by simp)
      ⟨hI, fun _ _ _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h => (nomatch h),
        fun v hv => hB v hv, fun _ => rfl⟩
    rw [hstep]
    refine ⟨hfold.inv, fun v hv => hfold.done_bound v hv, fun _ v hv => ?_⟩
    obtain ⟨ls, hw, hr⟩ := zero_walk hroot hs.num_idx v hv
    exact (hfold.done_bound v hv ls hw (by omega)).1

/-- **Exactness.** From pass `|rpo|` on, a node's chain is exactly its dominators. -/
theorem stateAt_exact (hroot : succs.contains root = true)
    (hpreds : ∀ p v, p ∈ preds.getD v [] ↔ Edge succs p v) {m : Nat}
    (hm : (reversePostorderFrom succs [root]).length ≤ m) :
    ∀ v ∈ reversePostorderFrom succs [root], ∀ a,
      Anc (stateAt succs preds root m) root v a ↔ Dominates succs root a v := by
  have hs := passSetting hroot hpreds (preds := preds)
  obtain ⟨hI, hB, hall⟩ := stateAt_spec hroot hpreds m
  have hpos : 1 ≤ m := by
    have := List.length_pos_of_mem
      ((reversePostorderFrom_mem_iff hroot root).mpr ⟨hroot, _, .refl root⟩)
    omega
  intro v hv a
  refine ⟨fun hva ls hw => ?_, hI.over v (hall hpos v hv) a⟩
  obtain ⟨ls', hw', hnd, hsub⟩ := hw.exists_nodup
  have hin : ∀ x ∈ ls', x ∈ reversePostorderFrom succs [root] := by
    intro x hx
    by_cases hxv : x = v
    · exact hxv ▸ hv
    · obtain ⟨y, hy⟩ := hw'.mem_edge hx hxv
      obtain ⟨ls'', hw'', -⟩ := hw'.cut hx
      exact hs.reach x _ hw'' (contains_of_edge hy)
  have hlen := hnd.length_le_of_subset hin
  obtain ⟨rest, rfl⟩ := hw'.head
  have hr := retreats_lt_length (fun x => (rpoNumOf succs root).getD x 0) (v :: rest) (by simp)
  exact hsub a ((hB v hv _ hw' (by omega)).2 a hva)

/-- **`idomsFrom` is correct.** Its order is `reversePostorderFrom succs [root]`, which lists
exactly the reachable keys; its map is a tree over them; and each
node's chain is exactly its dominators. -/
theorem idomsFrom_correct (hroot : succs.contains root = true)
    (hpreds : ∀ p v, p ∈ preds.getD v [] ↔ Edge succs p v) :
    (idomsFrom succs preds root).1 = reversePostorderFrom succs [root] ∧
    TreeOK (idomsFrom succs preds root).2 root
      (fun x => (reversePostorderFrom succs [root]).idxOf x) ∧
    (∀ x, (idomsFrom succs preds root).2.contains x = true ↔
      x ∈ reversePostorderFrom succs [root]) ∧
    ∀ v ∈ reversePostorderFrom succs [root], ∀ a,
      Anc (idomsFrom succs preds root).2 root v a ↔ Dominates succs root a v := by
  -- The result is the state after some number of passes at least `|rpo|`.
  obtain ⟨m, e, hm⟩ := passes_iter (preds := preds) (root := root) (rpoNum := rpoNumOf succs root)
    (fuel := (reversePostorderFrom succs [root]).length + 1)
    (rpo := reversePostorderFrom succs [root]) ((reversePostorderFrom succs [root]).length + 1)
    (Std.HashMap.emptyWithCapacity.insert root root)
  have hfin : ∃ m', (reversePostorderFrom succs [root]).length ≤ m' ∧
      (idomsFrom succs preds root).2 = stateAt succs preds root m' := by
    rcases hm with rfl | hfix
    · exact ⟨_, by omega, e⟩
    · refine ⟨m + (reversePostorderFrom succs [root]).length, by omega, ?_⟩
      refine e.trans ?_
      unfold stateAt
      rw [iterPass_add, iterPass_fix hfix]
  obtain ⟨m', hm', he⟩ := hfin
  obtain ⟨hI, -, hall⟩ := stateAt_spec hroot hpreds m'
  have hpos : 1 ≤ m' := by
    have := List.length_pos_of_mem
      ((reversePostorderFrom_mem_iff hroot root).mpr ⟨hroot, _, .refl root⟩)
    omega
  have hs := passSetting hroot hpreds (preds := preds)
  have htree := (he ▸ hI.tree).congr (num' := fun x => (reversePostorderFrom succs [root]).idxOf x)
    (fun x hx => hs.num_idx x (hI.sub x (he ▸ hx)))
  refine ⟨rfl, htree, fun x => ⟨fun hx => hI.sub x (he ▸ hx), fun hx => he ▸ hall hpos x hx⟩,
    fun v hv a => he ▸ stateAt_exact hroot hpreds hm' v hv a⟩

end main

/-! ## A CFG's immediate dominators

`computeIdoms` runs `idomsFrom` on the CFG's successor and predecessor maps from its entry.
For a CFG whose labels are unique and include the entry (the type checker checks both before it
calls `computeIdoms`), `idomsFrom_correct` then speaks of `computeIdoms` itself. -/

section computeIdoms
variable {P : PureExpr} {CmdT : Type}

/-- **`computeIdoms` is correct.** In a CFG whose labels are unique and include the entry,
`cfg.computeIdoms` returns `(rpo, idom)` where `rpo` is the reverse postorder from the entry,
listing exactly the labels reachable from the entry; `idom` maps exactly those labels; for every
`b` in `rpo`, `b`'s idom chain is exactly `b`'s dominators; the entry maps to itself; and every
other `x` in `rpo` has its idom in `rpo`, earlier than `x`. -/
theorem computeIdoms_correct (cfg : CFG String (BasicBlock String CmdT P))
    (hnd : cfg.labels.Nodup) (hentry : cfg.entry ∈ cfg.labels) :
    cfg.computeIdoms.1 = reversePostorderFrom cfg.succMap [cfg.entry] ∧
    (∀ b, b ∈ cfg.computeIdoms.1 ↔ b ∈ cfg.labels ∧ Reaches cfg.succMap cfg.entry b) ∧
    (∀ x, cfg.computeIdoms.2.contains x = true ↔ x ∈ cfg.computeIdoms.1) ∧
    (∀ b ∈ cfg.computeIdoms.1, ∀ a,
      Anc cfg.computeIdoms.2 cfg.entry b a ↔ Dominates cfg.succMap cfg.entry a b) ∧
    cfg.computeIdoms.2[cfg.entry]? = some cfg.entry ∧
    (∀ x ∈ cfg.computeIdoms.1, x ≠ cfg.entry →
      cfg.computeIdoms.2.getD x cfg.entry ∈ cfg.computeIdoms.1 ∧
      cfg.computeIdoms.1.idxOf (cfg.computeIdoms.2.getD x cfg.entry) <
        cfg.computeIdoms.1.idxOf x) := by
  have hroot := (succMap_contains_iff cfg cfg.entry).mpr hentry
  obtain ⟨h1, ht, hcon, hexact⟩ :=
    idomsFrom_correct hroot (predMap_iff cfg hnd) (preds := cfg.predMap)
  have hci : cfg.computeIdoms = idomsFrom cfg.succMap cfg.predMap cfg.entry := rfl
  rw [hci]
  generalize idomsFrom cfg.succMap cfg.predMap cfg.entry = R at h1 ht hcon hexact
  obtain ⟨rpo, idom⟩ := R
  simp only at h1 ht hcon hexact ⊢
  subst h1
  -- For a mapped label, the default of `getD` does not matter.
  have hgetD : ∀ x, idom.contains x = true → idom.getD x cfg.entry = idom.getD x x := by
    intro x hx
    rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem?,
      (Std.HashMap.getElem?_eq_some_getD_of_contains hx : idom[x]? = some (idom.getD x x))]
    simp
  refine ⟨rfl, fun b => ?_, hcon, hexact, ht.root_self, fun x hx hne => ?_⟩
  · rw [reversePostorderFrom_mem_iff hroot, succMap_contains_iff]
  · have hxc := (hcon x).mpr hx
    obtain ⟨hp, hlt⟩ := ht.parent x hxc hne
    rw [hgetD x hxc]
    exact ⟨(hcon _).mp hp, hlt⟩

/-- `computeIdoms_correct` as `ComputeIdomsCorrect`: `computeIdoms` is correct for every CFG. -/
theorem computeIdomsCorrect_holds (P : PureExpr) (CmdT : Type) : ComputeIdomsCorrect P CmdT :=
  fun cfg hnd hentry =>
    have ⟨h1, h2, h3, h4, _, h6⟩ := computeIdoms_correct cfg hnd hentry
    ⟨h1, h2, h3, h4, h6⟩

/-- With unique labels and the entry a label, a string is in `cfg.computeIdoms.1` exactly when it
is a label and `cfg.reachableLabels` holds it. -/
theorem computeIdoms_mem_iff_labels_reachableLabels (cfg : CFG String (BasicBlock String CmdT P))
    (hnd : cfg.labels.Nodup) (hentry : cfg.entry ∈ cfg.labels) (b : String) :
    b ∈ cfg.computeIdoms.1 ↔ b ∈ cfg.labels ∧ cfg.reachableLabels.contains b = true := by
  rw [(computeIdoms_correct cfg hnd hentry).2.1 b]
  constructor
  · rintro ⟨hb, ls, hw⟩
    exact ⟨hb, reachableLabels_contains_of_reflTrans hnd (Walk.reflTrans hw)⟩
  · rintro ⟨hb, h⟩
    obtain ⟨w, hw⟩ := Walk.of_reflTrans (reflTrans_of_reachableLabels_contains hnd h) _
      (Walk.refl cfg.entry)
    exact ⟨hb, w, hw⟩

/-- With unique labels, the entry a label and every target a label, `cfg.computeIdoms.1` and
`cfg.reachableLabels` hold the same strings. Without the last hypothesis it fails: if the entry
`e` jumps to a missing label `z`, then `reachableLabels` holds `z` but the order does not. -/
theorem computeIdoms_mem_iff_reachableLabels (cfg : CFG String (BasicBlock String CmdT P))
    (hnd : cfg.labels.Nodup) (hentry : cfg.entry ∈ cfg.labels)
    (htgt : ∀ l blk, (l, blk) ∈ cfg.blocks → ∀ t ∈ blk.transfer.targets, t ∈ cfg.labels)
    (b : String) :
    b ∈ cfg.computeIdoms.1 ↔ cfg.reachableLabels.contains b = true := by
  rw [computeIdoms_mem_iff_labels_reachableLabels cfg hnd hentry b]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  -- A string the search reaches is the entry or the target of an edge, so it is a label.
  obtain ⟨w, hw⟩ := Walk.of_reflTrans (reflTrans_of_reachableLabels_contains hnd h) _
    (Walk.refl cfg.entry)
  cases hw with
  | refl => exact hentry
  | step _ he =>
    obtain ⟨blk, hlk, ht⟩ := Edge.block hnd he
    exact htgt _ blk (List.mem_of_lookup_eq_some hlk) b ht

end computeIdoms

end -- public section

end CFG
end Imperative
