/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFG
public import Strata.DL.Imperative.BasicBlockProps
import all Strata.DL.Imperative.CFG
import Strata.Util.ListUtilsProps
import Strata.Util.HashMapProps

/-! # Walks, and the traversals of a CFG

Walks along a relation (`Walk`), the edges and reachability of a successor map (`Edge`, `Reaches`),
and what the depth-first search from one root `r`, `reversePostorderFrom succs [r]` (in
`Strata.DL.Imperative.CFG`), computes. The dominator analysis (`computeIdoms`) numbers nodes by
that search's reverse postorder, and its correctness rests on these facts.
Also: the successor and predecessor maps of a CFG have its edges.

## Main results

* `Walk.exists_nodup`: every walk contains a walk with the same ends that repeats no node.
* `DFSInv.init`, `DFSInv.finish`, `DFSInv.skip`, `DFSInv.expand`: the invariant of the
  depth-first search holds at its start, and each step keeps it.
* `reversePostorderFrom_idxOf_root`: the root comes first.
* `reversePostorderFrom_nodup`, `reversePostorderFrom_mem_iff`: no repeats; exactly the reachable
  keys.
* `reversePostorderFrom_parent`: every node other than the root `r` has a predecessor earlier in
  the order.
* `mem_reachableFrom`: `reachableFrom` is reachability by walks.
* `reversePostorderFrom_of_not_contains`: from a root that is not a key, the order is empty.
* `reachableFrom_of_not_contains`: from a start that is not a key, `reachableFrom` is the start
  alone.
* `succMap_getD`, `succMap_contains`: the successor map gives each block's targets when the
  labels are distinct, and its keys are the labels of the blocks.
* `predMap_complete'`: the predecessor map has every edge.
* `succMap_getD_of_mem`, `succMap_contains_iff`: the same, by a block's membership and as an iff
  with `labels`; `predMap_iff`: with unique labels, `predMap` is the reverse of `succMap`.
* `mem_predMap`: `predMap` lists, for each label, the labels of the blocks that jump to it;
  `targets_mem`, its step: one block's insertions add its label to exactly its targets' lists.
* `predMap_contains_of_mem`: every label of the graph is a key of the predecessor map.

A loop over a list ends with its invariant when each step keeps the invariant and lowers a
measure that starts below the list's length (`forIn_fuel`). The measures weigh the entries of a
map outside a visited set (`outLen`, `outLen_le`, `outLen_insert`), and a lookup in the entries
of a map agrees with the map (`lookup_toList`). They bound the fuel of the search of
`naturalLoop` in `Imperative.CFGDominatorsProps`.
* `reachableSet_closed`, `reachableLabels_closed`, `entry_mem_reachableLabels`: the breadth-first
  search of `reachableLabels` reaches the entry and every successor of a node it reaches.
-/

namespace Imperative
namespace CFG

public section

/-- `Walk R a b ls`: a walk from `a` to `b` along the relation `R`; `ls` lists
the nodes it visits, the last first. -/
inductive Walk (R : String → String → Prop) : String → String → List String → Prop
  | refl (a : String) : Walk R a a [a]
  | step {a u v : String} {ls : List String} :
      Walk R a u ls → R u v → Walk R a v (v :: ls)

/-- `Edge succs u v`: the graph `succs` lists `v` as a successor of `u`. -/
@[expose] def Edge (succs : Std.HashMap String (List String)) (u v : String) : Prop :=
  v ∈ succs.getD u []

/-- Some walk along `succs` goes from `a` to `b` (possibly with no steps, if `a = b`). -/
@[expose] def Reaches (succs : Std.HashMap String (List String)) (a b : String) : Prop :=
  ∃ ls, Walk (Edge succs) a b ls

/-- A walk lists its last node first. -/
theorem Walk.head {R : String → String → Prop} {a b : String} {ls : List String}
    (h : Walk R a b ls) : ∃ rest, ls = b :: rest := by
  cases h with
  | refl => exact ⟨[], rfl⟩
  | step _ _ => exact ⟨_, rfl⟩

/-- A walk visits its first node. -/
theorem Walk.start_mem {R : String → String → Prop} {a b : String} {ls : List String}
    (h : Walk R a b ls) : a ∈ ls := by
  induction h with
  | refl => exact List.mem_singleton.mpr rfl
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- A walk from `a` can be cut at any node `v` it visits: its part from `a` to `v` is a walk, whose
node list is a suffix of the original's (lists are last first). -/
theorem Walk.cut {R : String → String → Prop} {a b : String} {ls : List String}
    (h : Walk R a b ls) {v : String} (hv : v ∈ ls) :
    ∃ ls', Walk R a v ls' ∧ ∃ pre, ls = pre ++ ls' := by
  induction h with
  | refl => exact ⟨_, by rw [List.mem_singleton.mp hv]; exact .refl _, [], rfl⟩
  | @step u w ls hw hr ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_, .step hw hr, [], rfl⟩
    · obtain ⟨ls', h', pre, e⟩ := ih hv
      exact ⟨ls', h', w :: pre, by rw [e]; rfl⟩

/-- Every walk contains a walk with the same ends that repeats no node. -/
theorem Walk.exists_nodup {R : String → String → Prop} {a b : String} {ls : List String}
    (h : Walk R a b ls) : ∃ ls', Walk R a b ls' ∧ ls'.Nodup ∧ ∀ x ∈ ls', x ∈ ls := by
  induction h with
  | refl => exact ⟨_, .refl _, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx => hx⟩
  | @step u w ls hw hr ih =>
    obtain ⟨ls', h', hnd, hsub⟩ := ih
    by_cases hwl : w ∈ ls'
    · obtain ⟨ls'', h'', pre, e⟩ := h'.cut hwl
      refine ⟨ls'', h'', ?_, fun x hx => List.mem_cons_of_mem _ (hsub x (e ▸ by simp [hx]))⟩
      rw [e] at hnd
      exact (List.nodup_append.mp hnd).2.1
    · exact ⟨w :: ls', .step h' hr, List.nodup_cons.mpr ⟨hwl, hnd⟩, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub x hx)⟩

/-- In the graph `succs`, a node with an outgoing edge is a key of `succs`. -/
private theorem contains_of_edge {succs : Std.HashMap String (List String)} {u v : String}
    (h : Edge succs u v) : succs.contains u = true := by
  unfold Edge at h
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hu : succs[u]? with
  | none => simp [hu] at h
  | some _ => rw [Std.HashMap.contains_eq_isSome_getElem?, hu]; rfl

/-! ## The invariant of the search

A stack entry `(l, false)` is a pending visit; `(l, true)` is `l`'s finish marker, present while
`l` is active (visited, not finished). -/

/-- `P e t` holds for every entry `e` of the list and the part `t` below it. -/
@[expose] def AllBelow {α : Type} (P : α → List α → Prop) : List α → Prop
  | [] => True
  | e :: t => P e t ∧ AllBelow P t

/-- `AllBelow P` holds of `l₁ ++ l₂` exactly when it holds of `l₂` and, for each entry of `l₁`,
`P` holds with the part below it extended by `l₂`. -/
private theorem AllBelow.append {α : Type} {P : α → List α → Prop} :
    ∀ {l₁ l₂ : List α}, AllBelow P (l₁ ++ l₂) ↔
      AllBelow (fun e t => P e (t ++ l₂)) l₁ ∧ AllBelow P l₂
  | [], _ => by simp [AllBelow]
  | e :: l₁, l₂ => by
    simp only [List.cons_append, AllBelow]
    rw [AllBelow.append]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- The finish markers of a stack. -/
@[expose] def markers (st : List (String × Bool)) : List String :=
  st.filterMap fun e => if e.2 then some e.1 else none

/-- The invariant of the depth-first search of `reversePostorderGo` from the root `r`: what holds
of its stack `st`, visited set `visited` and result `rpo` after every step. It says which nodes
`rpo` lists, not in what order: the order of components is a separate, stronger invariant. -/
structure DFSInv (succs : Std.HashMap String (List String)) (r : String)
    (st : List (String × Bool)) (visited : Std.HashSet String) (rpo : List String) : Prop where
  /-- Visited nodes are the finished and the active ones. -/
  visited_iff : ∀ x, visited.contains x = true ↔ x ∈ rpo ∨ (x, true) ∈ st
  /-- No node is finished twice, active twice, or both finished and active. -/
  nodup : (rpo ++ markers st).Nodup
  /-- Every stack entry is a key reachable from `r`. -/
  stack_ok : ∀ e ∈ st, succs.contains e.1 = true ∧ Reaches succs r e.1
  /-- Every finished node is a key reachable from `r`. -/
  rpo_ok : ∀ x ∈ rpo, succs.contains x = true ∧ Reaches succs r x
  /-- Every entry other than `r`'s has, below it, the marker of a predecessor. -/
  below : AllBelow (fun e t => e.1 = r ∨ ∃ p, (p, true) ∈ t ∧ Edge succs p e.1) st
  /-- A finished node other than `r` has a predecessor that is active or finished later. -/
  parent : ∀ v ∈ rpo, v ≠ r → ∃ p, Edge succs p v ∧
    ((p, true) ∈ st ∨ (p ∈ rpo ∧ rpo.idxOf p < rpo.idxOf v))
  /-- Every key successor of a visited node is visited or pending. -/
  closed : ∀ v, visited.contains v = true → ∀ s, Edge succs v s → succs.contains s = true →
    visited.contains s = true ∨ (s, false) ∈ st
  /-- The root is visited or pending. -/
  root : visited.contains r = true ∨ (r, false) ∈ st

/-- The invariant holds at the start of the search from a key `r`: the stack holds only `r`'s
pending visit, and nothing is visited or finished. -/
theorem DFSInv.init {succs : Std.HashMap String (List String)} {r : String}
    (hr : succs.contains r = true) : DFSInv succs r [(r, false)] {} [] := by
  refine ⟨fun x => ?_, by simp [markers], ?_, by simp, ⟨.inl rfl, trivial⟩, by simp, ?_, ?_⟩
  · simp [Std.HashSet.contains_empty]
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨hr, _, .refl r⟩
  · intro v hv; simp [Std.HashSet.contains_empty] at hv
  · exact .inr (List.mem_singleton.mpr rfl)

/-- If `P e t` holds for every entry `e` of `l` and every list `t`, then `AllBelow P l` holds. -/
private theorem AllBelow.of_forall {α : Type} {P : α → List α → Prop} :
    ∀ {l : List α}, (∀ e ∈ l, ∀ t, P e t) → AllBelow P l
  | [], _ => trivial
  | e :: _, h => ⟨h e List.mem_cons_self _, AllBelow.of_forall fun x hx t =>
      h x (List.mem_cons_of_mem _ hx) t⟩

/-- For `x ≠ v`, the index of `x` in `v :: l` is one more than its index in `l`. -/
theorem idxOf_cons_ne {α : Type} [BEq α] [LawfulBEq α] {v x : α} {l : List α}
    (h : x ≠ v) :
    (v :: l).idxOf x = l.idxOf x + 1 := by
  simp [List.idxOf_cons, beq_iff_eq, Ne.symm h]

section steps
variable {succs : Std.HashMap String (List String)} {r : String}

/-- In the depth-first search of `reversePostorderGo` from the root `r`, finishing the node whose
marker is on top of the stack (prepending it to the result) keeps the invariant `DFSInv`. -/
theorem DFSInv.finish {v : String} {rest : List (String × Bool)} {visited : Std.HashSet String}
    {rpo : List String} (h : DFSInv succs r ((v, true) :: rest) visited rpo) :
    DFSInv succs r rest visited (v :: rpo) := by
  have hm : markers ((v, true) :: rest) = v :: markers rest := by simp [markers]
  have hnd := h.nodup
  rw [hm, List.perm_middle.nodup_iff] at hnd
  have hv : v ∉ rpo := fun hv => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ hv)
  refine ⟨fun x => ?_, ?_, fun e he => h.stack_ok e (List.mem_cons_of_mem _ he), ?_, h.below.2,
    ?_, ?_, ?_⟩
  · rw [h.visited_iff]
    simp only [List.mem_cons, Prod.mk.injEq, and_true]
    rw [or_assoc]; exact or_left_comm
  · rw [List.cons_append]; exact hnd
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.stack_ok _ List.mem_cons_self
    · exact h.rpo_ok x hx
  · intro u hu hur
    rcases List.mem_cons.mp hu with rfl | hu
    · rcases h.below.1 with h1 | ⟨p, hp, hpe⟩
      · exact absurd h1 hur
      · exact ⟨p, hpe, .inl hp⟩
    · have huv : u ≠ v := fun e => hv (e ▸ hu)
      obtain ⟨p, hpe, hp⟩ := h.parent u hu hur
      refine ⟨p, hpe, ?_⟩
      rcases hp with hp | ⟨hpr, hlt⟩
      · rcases List.mem_cons.mp hp with hpv | hp
        · cases hpv
          right
          refine ⟨List.mem_cons_self, ?_⟩
          rw [idxOf_cons_ne huv]; simp
        · exact .inl hp
      · have hpv : p ≠ v := fun e => hv (e ▸ hpr)
        right
        refine ⟨List.mem_cons_of_mem _ hpr, ?_⟩
        rw [idxOf_cons_ne huv, idxOf_cons_ne hpv]; omega
  · intro w hw t ht htk
    rcases h.closed w hw t ht htk with h1 | h1
    · exact .inl h1
    · right
      rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2
      · exact h2
  · rcases h.root with h1 | h1
    · exact .inl h1
    · right
      rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2
      · exact h2

/-- In the depth-first search of `reversePostorderGo` from the root `r`, popping a pending node
that is already visited keeps the invariant `DFSInv`. -/
theorem DFSInv.skip {l : String} {rest : List (String × Bool)} {visited : Std.HashSet String}
    {rpo : List String} (h : DFSInv succs r ((l, false) :: rest) visited rpo)
    (hl : visited.contains l = true) :
    DFSInv succs r rest visited rpo := by
  have hm : markers ((l, false) :: rest) = markers rest := by simp [markers]
  refine ⟨fun x => ?_, hm ▸ h.nodup, fun e he => h.stack_ok e (List.mem_cons_of_mem _ he),
    h.rpo_ok, h.below.2, ?_, ?_, ?_⟩
  · rw [h.visited_iff]
    simp
  · intro u hu hur
    obtain ⟨p, hpe, hp⟩ := h.parent u hu hur
    refine ⟨p, hpe, ?_⟩
    rcases hp with hp | hp
    · left
      rcases List.mem_cons.mp hp with h2 | h2
      · cases h2
      · exact h2
    · exact .inr hp
  · intro w hw t ht htk
    rcases h.closed w hw t ht htk with h1 | h1
    · exact .inl h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2; exact .inl hl
      · exact .inr h2
  · rcases h.root with h1 | h1
    · exact .inl h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2; exact .inl hl
      · exact .inr h2

/-- The kids pushed when `l` is expanded: its successors that are keys, other than `l`, and not in
`visited`. -/
@[expose] def dfsKids (succs : Std.HashMap String (List String)) (visited : Std.HashSet String)
    (l : String) : List String :=
  (succs.getD l []).filter fun s => succs.contains s && !(visited.insert l).contains s

/-- In the depth-first search of `reversePostorderGo` from the root `r`, expanding a pending node
that is not yet visited (marking it visited and pushing its unvisited key successors above its
marker) keeps the invariant `DFSInv`. -/
theorem DFSInv.expand {l : String} {rest : List (String × Bool)} {visited : Std.HashSet String}
    {rpo : List String} (h : DFSInv succs r ((l, false) :: rest) visited rpo)
    (hl : visited.contains l = false) :
    DFSInv succs r ((dfsKids succs visited l).map (·, false) ++ (l, true) :: rest)
      (visited.insert l) rpo := by
  have hm : markers ((dfsKids succs visited l).map (·, false) ++ (l, true) :: rest) =
      l :: markers rest := by
    simp [markers, List.filterMap_append, List.filterMap_map]
  have hm0 : markers ((l, false) :: rest) = markers rest := by simp [markers]
  have hlr : l ∉ rpo ∧ (l, true) ∉ (l, false) :: rest := by
    refine not_or.mp fun h' => ?_
    have hvl := (h.visited_iff l).mpr h'
    rw [hl] at hvl; cases hvl
  have hlrest : (l, true) ∉ rest := fun e => hlr.2 (List.mem_cons_of_mem _ e)
  have hlm : l ∉ markers rest := by simpa [markers] using hlrest
  have hkid : ∀ s ∈ dfsKids succs visited l, Edge succs l s ∧ succs.contains s = true := by
    intro s hs
    simp only [dfsKids, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact ⟨hs.1, hs.2.1⟩
  have hl0 := h.stack_ok _ List.mem_cons_self
  refine ⟨fun x => ?_, ?_, ?_, h.rpo_ok, ?_, ?_, ?_, ?_⟩
  · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h.visited_iff]
    simp only [List.mem_append, List.mem_map, List.mem_cons, Prod.mk.injEq, and_true,
      Bool.false_eq_true, and_false, exists_false, false_or, reduceCtorEq]
    rw [eq_comm (a := l)]; exact or_left_comm
  · rw [hm, List.perm_middle.nodup_iff, List.nodup_cons]
    refine ⟨?_, by rw [← hm0]; exact h.nodup⟩
    simp only [List.mem_append, not_or]
    exact ⟨hlr.1, hlm⟩
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_cons] at he
    rcases he with ⟨s, hs, rfl⟩ | rfl | he
    · obtain ⟨he, hk⟩ := hkid s hs
      obtain ⟨ls, hw⟩ := hl0.2
      exact ⟨hk, _, .step hw he⟩
    · exact hl0
    · exact h.stack_ok e (List.mem_cons_of_mem _ he)
  · rw [AllBelow.append]
    refine ⟨AllBelow.of_forall fun e he t => ?_, ⟨h.below.1, h.below.2⟩⟩
    simp only [List.mem_map] at he
    obtain ⟨s, hs, rfl⟩ := he
    exact .inr ⟨l, by simp, (hkid s hs).1⟩
  · intro u hu hur
    obtain ⟨p, hpe, hp⟩ := h.parent u hu hur
    refine ⟨p, hpe, ?_⟩
    rcases hp with hp | hp
    · left
      rcases List.mem_cons.mp hp with h2 | h2
      · cases h2
      · simp [h2]
    · exact .inr hp
  · intro w hw t ht htk
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hw
    by_cases hv : (visited.insert l).contains t = true
    · exact .inl hv
    · right
      rcases hw with rfl | hw
      · have htkid : t ∈ dfsKids succs visited l := by
          simp only [dfsKids, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨ht, htk, by simpa using hv⟩
        simp [htkid]
      · rcases h.closed w hw t ht htk with h1 | h1
        · exact absurd (by rw [Std.HashSet.contains_insert, h1, Bool.or_true]) hv
        · rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
            exact absurd (by rw [Std.HashSet.contains_insert]; simp) hv
          · simp [h2]
  · rcases h.root with h1 | h1
    · left; rw [Std.HashSet.contains_insert, h1, Bool.or_true]
    · rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2; left; rw [Std.HashSet.contains_insert]; simp
      · right; simp [h2]

end steps

/-! ## Termination: the fuel suffices -/

/-- The work left for the keys not yet visited: one step to expand each, one per successor. -/
@[expose] def unvisitedWeight (succs : Std.HashMap String (List String))
    (visited : Std.HashSet String) : Nat :=
  ((succs.toList.filter fun kv => !visited.contains kv.1).map fun kv => 1 + kv.2.length).sum

/-- For a list `L` of entries with distinct keys that contains `(l, ss)`, with `l` not yet visited:
marking `l` visited lowers the sum, over the unvisited entries, of `1 + (number of successors)`
by exactly `1 + ss.length`. -/
private theorem weight_insert_aux {visited : Std.HashSet String} {l : String} {ss : List String}
    (hl : visited.contains l = false) :
    ∀ {L : List (String × List String)}, L.Pairwise (fun a b => (a.1 == b.1) = false) →
      (l, ss) ∈ L →
      ((L.filter fun kv => !(visited.insert l).contains kv.1).map fun kv => 1 + kv.2.length).sum
        + (1 + ss.length) =
      ((L.filter fun kv => !visited.contains kv.1).map fun kv => 1 + kv.2.length).sum
  | [], _, hmem => nomatch hmem
  | (k, ks) :: L, hp, hmem => by
    rw [List.pairwise_cons] at hp
    have hins : ∀ x, (visited.insert l).contains x = (l == x || visited.contains x) :=
      fun x => Std.HashSet.contains_insert
    by_cases hk : k = l
    · subst hk
      -- The head is the entry for `k`, the key being marked; no tail entry has that key, so the
      -- two filters agree on the tail.
      have hss : ks = ss := by
        rcases List.mem_cons.mp hmem with h | h
        · cases h; rfl
        · have hkh := hp.1 _ h; simp at hkh
      subst hss
      have htail : ∀ kv ∈ L, (visited.insert k).contains kv.1 = visited.contains kv.1 := by
        intro kv hkv
        have hkv' := hp.1 kv hkv
        rw [hins]; simp only [beq_eq_false_iff_ne, ne_eq] at hkv'; simp [hkv']
      have h1 : (!(visited.insert k).contains k) = false := by simp [hins]
      have h2 : (!visited.contains k) = true := by simp [hl]
      rw [List.filter_cons, List.filter_cons, h1, h2,
        List.filter_congr (fun kv hkv => by rw [htail kv hkv])]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hmem' : (l, ss) ∈ L := by
        rcases List.mem_cons.mp hmem with h | h
        · cases h; exact absurd rfl hk
        · exact h
      have ih := weight_insert_aux hl hp.2 hmem'
      have hkl : (visited.insert l).contains k = visited.contains k := by
        rw [hins]; simp [Ne.symm hk]
      rw [List.filter_cons, List.filter_cons, hkl]
      split
      · simp only [List.map_cons, List.sum_cons]; omega
      · omega

/-- Marking a key `l` that is not yet visited lowers `unvisitedWeight` by exactly
`1 + (number of successors of l)`. -/
private theorem weight_insert {succs : Std.HashMap String (List String)}
    {visited : Std.HashSet String} {l : String} (hk : succs.contains l = true)
    (hl : visited.contains l = false) :
    unvisitedWeight succs (visited.insert l) + (1 + (succs.getD l []).length) =
      unvisitedWeight succs visited := by
  have hsome : succs[l]?.isSome = true := by
    rw [← Std.HashMap.contains_eq_isSome_getElem?]; exact hk
  obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.mp hsome
  have hget : succs.getD l [] = ss := by rw [Std.HashMap.getD_eq_getD_getElem?, hss]; rfl
  rw [hget]
  exact weight_insert_aux hl Std.HashMap.distinct_keys_toList
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hss)

/-- Folding `succMapSize`'s accumulator over a list of entries adds, to the start value, the sum
of `1 + 2 * (number of successors)` over the entries. -/
private theorem foldl_size (L : List (String × List String)) :
    ∀ acc, L.foldl (fun a b => a + 1 + 2 * b.2.length) acc =
      acc + (L.map fun kv => 1 + 2 * kv.2.length).sum := by
  induction L with
  | nil => intro acc; simp
  | cons kv L ih => intro acc; simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

/-- For a list of entries `(key, successors)`, the sum of `1 + (number of successors)` is at most
the sum of `1 + 2 * (number of successors)`. -/
private theorem sum_le (L : List (String × List String)) :
    (L.map fun kv => 1 + kv.2.length).sum ≤ (L.map fun kv => 1 + 2 * kv.2.length).sum := by
  induction L with
  | nil => simp
  | cons kv L ih => simp only [List.map_cons, List.sum_cons]; omega

/-- With nothing visited, `unvisitedWeight` is at most `succMapSize`, the bound the search's fuel
is built from. -/
private theorem weight_empty_le (succs : Std.HashMap String (List String)) :
    unvisitedWeight succs {} ≤ succMapSize succs := by
  unfold unvisitedWeight succMapSize
  rw [Std.HashMap.fold_eq_foldl_toList, foldl_size, Nat.zero_add]
  rw [List.filter_eq_self.mpr (by simp [Std.HashSet.contains_empty])]
  exact sum_le _

/-! ## The whole search -/

/-- If a state of the depth-first search of `reversePostorderGo` from the root `r` meets the
invariant `DFSInv`, and the fuel is at least the stack's length plus
`unvisitedWeight succs visited`, then the search ends with an empty stack in a state that meets
`DFSInv` too. -/
private theorem reversePostorderGo_inv {succs : Std.HashMap String (List String)} {r : String} :
    ∀ (fuel : Nat) (st : List (String × Bool)) (visited : Std.HashSet String)
      (rpo : List String), DFSInv succs r st visited rpo →
      st.length + unvisitedWeight succs visited ≤ fuel →
      ∃ vis, DFSInv succs r [] vis (reversePostorderGo succs fuel st visited rpo) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st visited rpo h hle
    have hst : st = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hst
    exact ⟨visited, h⟩
  | succ fuel ih =>
    intro st visited rpo h hle
    match st, h, hle with
    | [], h, _ => exact ⟨visited, h⟩
    | (l, true) :: rest, h, hle =>
      exact ih rest visited (l :: rpo) h.finish (by simp only [List.length_cons] at hle; omega)
    | (l, false) :: rest, h, hle =>
      simp only [reversePostorderGo]
      cases hl : visited.contains l with
      | true =>
        simp only [↓reduceIte]
        exact ih rest visited rpo (h.skip hl) (by simp only [List.length_cons] at hle; omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hk : succs.contains l = true := (h.stack_ok _ List.mem_cons_self).1
        have hw := weight_insert hk hl
        have hkids : (dfsKids succs visited l).length ≤ (succs.getD l []).length :=
          List.length_filter_le _ _
        refine ih _ _ _ (h.expand hl) ?_
        simp only [List.length_append, List.length_map, List.length_cons] at hle ⊢
        unfold dfsKids at hkids
        omega

section result
variable {succs : Std.HashMap String (List String)} {r : String}

/-- The depth-first search from a key `r` ends with an empty stack, some visited set `vis` and the
result `reversePostorderFrom succs [r]`, which together meet the search's invariant `DFSInv`. -/
private theorem reversePostorderFrom_inv (hr : succs.contains r = true) :
    ∃ vis, DFSInv succs r [] vis (reversePostorderFrom succs [r]) := by
  unfold reversePostorderFrom
  simp only [List.filter_cons, hr, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil]
  refine reversePostorderGo_inv _ _ _ _ (DFSInv.init hr) ?_
  · have hle : unvisitedWeight succs {} ≤ succMapSize succs := weight_empty_le succs
    simp only [List.length_cons, List.length_nil]
    omega

/-- The reverse postorder from a key `r`, `reversePostorderFrom succs [r]`, lists no node twice. -/
theorem reversePostorderFrom_nodup (hr : succs.contains r = true) :
    (reversePostorderFrom succs [r]).Nodup := by
  obtain ⟨_, h⟩ := reversePostorderFrom_inv hr
  simpa [markers] using h.nodup

/-- A node is in the reverse postorder from a key `r` exactly when it is a key of `succs` that
some walk from `r` reaches. -/
theorem reversePostorderFrom_mem_iff (hr : succs.contains r = true) (v : String) :
    v ∈ reversePostorderFrom succs [r] ↔ succs.contains v = true ∧ Reaches succs r v := by
  obtain ⟨vis, h⟩ := reversePostorderFrom_inv hr
  refine ⟨h.rpo_ok v, fun ⟨hv, ls, hw⟩ => ?_⟩
  have hvis : ∀ x, vis.contains x = true ↔ x ∈ reversePostorderFrom succs [r] := fun x => by
    rw [h.visited_iff]; simp
  suffices hwalk : ∀ {v ls}, Walk (Edge succs) r v ls → succs.contains v = true →
      v ∈ reversePostorderFrom succs [r] from hwalk hw hv
  intro v ls hw
  induction hw with
  | refl =>
    intro _
    rcases h.root with h1 | h1
    · exact (hvis _).mp h1
    · cases h1
  | @step u v _ _ he ih =>
    intro hv
    have hu := ih (contains_of_edge he)
    rcases h.closed u ((hvis u).mpr hu) v he hv with h1 | h1
    · exact (hvis v).mp h1
    · cases h1

/-- In the reverse postorder from a key `r`, every node other than `r` has a predecessor that comes
earlier in the list. -/
theorem reversePostorderFrom_parent (hr : succs.contains r = true) {v : String}
    (hv : v ∈ reversePostorderFrom succs [r]) (hvr : v ≠ r) :
    ∃ p ∈ reversePostorderFrom succs [r], Edge succs p v ∧
      (reversePostorderFrom succs [r]).idxOf p < (reversePostorderFrom succs [r]).idxOf v := by
  obtain ⟨_, h⟩ := reversePostorderFrom_inv hr
  obtain ⟨p, hpe, hp⟩ := h.parent v hv hvr
  rcases hp with hp | ⟨hpm, hlt⟩
  · cases hp
  · exact ⟨p, hpm, hpe, hlt⟩

/-- The reverse postorder from a key `r` starts with `r`. -/
theorem reversePostorderFrom_idxOf_root (hr : succs.contains r = true) :
    (reversePostorderFrom succs [r]).idxOf r = 0 := by
  have hmem := (reversePostorderFrom_mem_iff hr r).mpr ⟨hr, _, .refl r⟩
  generalize hL : reversePostorderFrom succs [r] = L at hmem ⊢
  cases L with
  | nil => cases hmem
  | cons x L =>
    by_cases hx : x = r
    · subst hx; exact List.idxOf_cons_self
    · obtain ⟨p, -, -, hlt⟩ := reversePostorderFrom_parent hr (v := x)
        (by rw [hL]; exact List.mem_cons_self) hx
      rw [hL, List.idxOf_cons_self] at hlt
      omega

end result

/-! ## Reachable nodes -/

/-- **`reachableFrom` is reachability.** From a key `s` of `succs`, `reachableFrom succs s`
contains exactly the keys of `succs` that some walk from `s` reaches. -/
theorem mem_reachableFrom {succs : Std.HashMap String (List String)} {s : String}
    (hs : succs.contains s = true) (x : String) :
    (reachableFrom succs s).contains x = true ↔ succs.contains x = true ∧ Reaches succs s x := by
  unfold reachableFrom
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Std.HashSet.contains_ofList,
    List.contains_iff_mem, reversePostorderFrom_mem_iff hs]
  constructor
  · rintro (rfl | h)
    · exact ⟨hs, _, .refl _⟩
    · exact h
  · exact .inr

/-- From a root `r` that is not a key of `succs`, the reverse postorder is empty: the search drops
roots that are not keys. -/
theorem reversePostorderFrom_of_not_contains {succs : Std.HashMap String (List String)} {r : String}
    (hr : succs.contains r = false) :
    reversePostorderFrom succs [r] = [] := by
  unfold reversePostorderFrom
  simp [hr, reversePostorderGo]

/-- From a start `s` that is not a key of `succs`, `reachableFrom succs s` is `{s}`. -/
theorem reachableFrom_of_not_contains {succs : Std.HashMap String (List String)} {s : String}
    (hs : succs.contains s = false) :
    reachableFrom succs s = (∅ : Std.HashSet String).insert s := by
  unfold reachableFrom reversePostorderFrom
  simp [hs, reversePostorderGo]

/-! ## Measures for loops over lists -/

/-- A loop over `l` with an invariant and a measure: when each step keeps the invariant and
    either stops with `Done` or lowers the measure, and the measure starts below the length of
    `l`, the loop ends with the invariant and `Done`. -/
theorem forIn_fuel {α β : Type} (Inv Done : β → Prop) (Φ : β → Nat)
    (f : α → β → Id (ForInStep β))
    (hstep : ∀ a b, Inv b → (∀ b', f a b = .done b' → Inv b' ∧ Done b') ∧
      (∀ b', f a b = .yield b' → Inv b' ∧ Φ b' < Φ b)) :
    ∀ (l : List α) (init : β), Inv init → Φ init < l.length →
      Inv (forIn l init f).run ∧ Done (forIn l init f).run := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons a l ih =>
    intro init hi hΦ
    rw [List.forIn_cons]
    rcases hf : f a init with b' | b'
    · exact (hstep a init hi).1 b' hf
    · obtain ⟨hi', hlt⟩ := (hstep a init hi).2 b' hf
      exact ih b' hi' (by simp at hΦ; omega)

/-- The sum of `w` over the entries of `L` whose key is not in `s`. -/
def outLen (w : List String → Nat) (s : Std.HashSet String)
    (L : List (String × List String)) : Nat :=
  (L.map fun kv => if kv.1 ∈ s then 0 else w kv.2).sum

/-- The fold of `g` over `L` is at least `outLen w s L` above its start, when each step adds at
    least `w` of its entry. -/
theorem outLen_le (w : List String → Nat) (g : Nat → String × List String → Nat)
    (hg : ∀ n kv, n + w kv.2 ≤ g n kv) (s : Std.HashSet String) :
    ∀ (L : List (String × List String)) (c : Nat), outLen w s L + c ≤ L.foldl g c := by
  intro L
  induction L with
  | nil => simp [outLen]
  | cons kv L ih =>
    intro c
    simp only [outLen, List.map_cons, List.sum_cons, List.foldl_cons] at ih ⊢
    have hih := ih (g c kv)
    have hgc := hg c kv
    split <;> omega

/-- Adding `b` to `s` lowers `outLen` by the weight of `b`'s entry, when the keys are distinct. -/
theorem outLen_insert (w : List String → Nat) {s : Std.HashSet String} {b : String}
    (hb : b ∉ s) : ∀ {L : List (String × List String)}, (L.map (·.1)).Nodup →
    outLen w s L = outLen w (s.insert b) L + ((L.lookup b).map w).getD 0 := by
  intro L hnd
  induction L with
  | nil => simp [outLen]
  | cons kv L ih =>
    obtain ⟨k, v⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [outLen, List.map_cons, List.sum_cons, List.lookup_cons] at ih ⊢
    rw [ih hnd.2]
    by_cases hk : k = b
    · subst hk
      have : L.lookup k = none := by
        rw [List.lookup_eq_none_iff]; intro p hp
        simp only [bne_iff_ne, ne_eq]; intro hkp
        exact hnd.1 (List.mem_map.2 ⟨p, hp, hkp.symm⟩)
      simp [this, hb]; omega
    · have h2 : (b == k) = false := beq_eq_false_iff_ne.2 (Ne.symm hk)
      have : (k ∈ s.insert b) ↔ k ∈ s := by
        rw [Std.HashSet.mem_insert]; simp [beq_eq_false_iff_ne.2 (Ne.symm hk)]
      simp only [this, h2]
      omega

/-- Looking up a key in the entries of a map gives its value when the map has the key, and
    nothing otherwise. -/
theorem lookup_toList (m : Std.HashMap String (List String)) (b : String) :
    m.toList.lookup b = if m.contains b then some (m.getD b []) else none := by
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.contains_eq_isSome_getElem?]
  rcases hb : m[b]? with _ | v
  · show m.toList.lookup b = none
    rw [List.lookup_eq_none_iff]; intro p hp
    simp only [bne_iff_ne, ne_eq]; intro hpb
    obtain ⟨k, w⟩ := p
    simp only at hpb; subst hpb
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
    simp [hp] at hb
  · have hnd : (m.toList.map (·.1)).Nodup := by
      rw [Std.HashMap.map_fst_toList_eq_keys]; exact Std.HashMap.nodup_keys
    rw [List.lookup_of_mem_nodup _ hnd _ _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hb)]
    rfl


variable {P : PureExpr} {CmdT : Type}

/-- After inserting the entries of `l`, a map has a key when it had it before or `l` has it. -/
private theorem foldl_insert_contains {β γ : Type} (g : γ → β) :
    ∀ (l : List (String × γ)) (m : Std.HashMap String β) (a : String),
    (l.foldl (fun b x => b.insert x.1 (g x.2)) m).contains a = (m.contains a || l.any (·.1 == a)) := by
  intro l m a
  rw [Std.HashMap.contains_foldl_insert (fun _ => g)]
  congr 1
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true, List.mem_map]
  simp only [beq_iff_eq]

/-- After inserting the entries of `l`, whose keys are distinct, a key maps to its value in `l`,
    or to its old value when `l` does not have it. -/
private theorem foldl_insert_getD {β γ : Type} (g : γ → β) (d : β) :
    ∀ (l : List (String × γ)), (l.map (·.1)).Nodup → ∀ (m : Std.HashMap String β) (a : String),
    (l.foldl (fun b x => b.insert x.1 (g x.2)) m).getD a d = ((l.lookup a).map g).getD (m.getD a d) := by
  intro l hnd m a
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem? (m := m)]
  cases hl : l.lookup a with
  | none =>
    rw [Std.HashMap.getElem?_foldl_insert_of_not_mem (fun _ => g) m (fun hmem => by
      have := List.lookup_isSome_of_mem_map_fst hmem
      rw [hl] at this
      cases this)]
    rfl
  | some v =>
    have hpw : l.Pairwise (fun a b => (a.1 == b.1) = false) :=
      (List.pairwise_map.mp hnd).imp fun h => beq_false_of_ne h
    rw [Std.HashMap.getElem?_foldl_insert_of_mem (fun _ => g) m hpw (List.mem_of_lookup_eq_some hl)]
    rfl

/-- The successor map gives the targets of the block of each label, when labels are
    distinct. -/
theorem succMap_getD {cfg : CFG String (BasicBlock String CmdT P)}
    (hnd : (cfg.blocks.map (·.1)).Nodup) (a : String) :
    (CFG.succMap cfg).getD a [] = ((cfg.blocks.lookup a).map (·.transfer.targets)).getD [] := by
  unfold CFG.succMap CFG.succMapWith
  refine (foldl_insert_getD (fun blk : BasicBlock String CmdT P => blk.transfer.targets) [] _ hnd
    ∅ a).trans ?_
  simp

/-- The keys of the successor map are the labels of the blocks. -/
theorem succMap_contains (cfg : CFG String (BasicBlock String CmdT P)) (a : String) :
    (CFG.succMap cfg).contains a = (cfg.blocks.lookup a).isSome := by
  unfold CFG.succMap CFG.succMapWith
  refine (foldl_insert_contains (fun blk : BasicBlock String CmdT P => blk.transfer.targets)
    _ ∅ a).trans ?_
  simp only [Std.HashMap.contains_empty, Bool.false_or]
  induction cfg.blocks with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.any_cons, List.lookup_cons, ih]
    by_cases hk : k = a
    · subst hk; simp
    · have h1 : (k == a) = false := beq_eq_false_iff_ne.2 hk
      have h2 : (a == k) = false := beq_eq_false_iff_ne.2 (Ne.symm hk)
      simp [h1, h2]

/-- Adding the block `l` as a predecessor of the targets `ts` keeps every predecessor recorded
    before. -/
private theorem predStep_mono (l : String) (ts : List String) (m : Std.HashMap String (List String))
    (a b : String) (h : a ∈ m.getD b []) :
    a ∈ (ts.foldl (fun m t => m.insert t (l :: m.getD t [])) m).getD b [] := by
  induction ts generalizing m with
  | nil => exact h
  | cons t ts ih =>
    apply ih
    rw [Std.HashMap.getD_insert]
    split <;> simp_all

/-- Adding the block `l` as a predecessor of the targets `ts` records it for each of them. -/
private theorem predStep_new (l : String) (ts : List String) (m : Std.HashMap String (List String))
    (b : String) (h : b ∈ ts) :
    l ∈ (ts.foldl (fun m t => m.insert t (l :: m.getD t [])) m).getD b [] := by
  induction ts generalizing m with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.foldl_cons]; apply predStep_mono; simp
    · exact ih _ h

/-- The predecessor loop over the blocks `bs` records `a` as a predecessor of each target of the
    block `a`. -/
private theorem predLoop_complete {γ : Type} (tg : γ → List String) :
    ∀ (bs : List (String × γ)) (m : Std.HashMap String (List String)) {a b : String} {blk : γ},
    (a, blk) ∈ bs → b ∈ tg blk →
    a ∈ (bs.foldl (fun m x => (tg x.2).foldl (fun m t => m.insert t (x.1 :: m.getD t [])) m)
      m).getD b [] := by
  intro bs
  have mono : ∀ (bs : List (String × γ)) (m : Std.HashMap String (List String)) {a b : String},
      a ∈ m.getD b [] → a ∈ (bs.foldl (fun m x => (tg x.2).foldl
        (fun m t => m.insert t (x.1 :: m.getD t [])) m) m).getD b [] := by
    intro bs; induction bs with
    | nil => intro _ _ _ h; exact h
    | cons x bs ih => intro m a b h; exact ih _ (predStep_mono _ _ _ _ _ h)
  induction bs with
  | nil => intro _ _ _ _ h; simp at h
  | cons x bs ih =>
    intro m a b blk hmem hb
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact mono _ _ (predStep_new _ _ _ _ hb)
    · exact ih _ hmem hb

/-- The predecessor map has every edge of the graph: a block is a predecessor of each target of
    its jump. -/
theorem predMap_complete' {cfg : CFG String (BasicBlock String CmdT P)} {a b : String}
    {blk : BasicBlock String CmdT P} (hmem : (a, blk) ∈ cfg.blocks)
    (hb : b ∈ blk.transfer.targets) : a ∈ (CFG.predMap cfg).getD b [] := by
  unfold CFG.predMap CFG.predMapWith
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure]
  exact predLoop_complete (fun blk : BasicBlock String CmdT P => blk.transfer.targets) _ _ hmem hb

/-! ## The successor and predecessor maps of a CFG -/

section maps
variable {P : PureExpr} {CmdT : Type}

/-- A conditional between two `yield` steps is one `yield` of the conditional value. -/
private theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then pure (ForInStep.yield a) else pure (ForInStep.yield b) : Id (ForInStep β)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-- `predMap` as two folds: every label gets `[]`, then each edge prepends its source. -/
private theorem predMap_eq (cfg : CFG String (BasicBlock String CmdT P)) :
    cfg.predMap = cfg.blocks.foldl (fun m lb => lb.2.transfer.targets.foldl
        (fun m s => m.insert s (lb.1 :: m.getD s [])) m)
      (cfg.blocks.foldl (fun m lb => if (!m.contains lb.1) = true then m.insert lb.1 [] else m)
        {}) := by
  unfold predMap predMapWith
  simp only [Id.run, ite_pure_yield, bind_pure, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure]
  rfl

/-- The first fold of `predMap_eq`, which only adds empty lists, keeps every lookup empty. -/
private theorem first_getD : ∀ (L : List (String × BasicBlock String CmdT P))
    (m : Std.HashMap String (List String)), (∀ x, m.getD x [] = []) → ∀ x,
    (L.foldl (fun m lb => if (!m.contains lb.1) = true then m.insert lb.1 [] else m) m).getD x []
      = [] := by
  intro L
  induction L with
  | nil => intro m h x; exact h x
  | cons lb L ih =>
    intro m h x
    simp only [List.foldl_cons]
    apply ih
    intro y
    split
    · rw [Std.HashMap.getD_insert]; split <;> simp [h]
    · exact h y

/-- Prepending `l` at each of the targets `ts` adds `l` to `v`'s list exactly when `v` is one of
them. -/
theorem targets_mem (l : String) (v p : String) : ∀ (ts : List String)
    (m : Std.HashMap String (List String)),
    p ∈ (ts.foldl (fun m s => m.insert s (l :: m.getD s [])) m).getD v [] ↔
      p ∈ m.getD v [] ∨ (l = p ∧ v ∈ ts) := by
  intro ts
  induction ts with
  | nil => intro m; simp
  | cons t ts ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih, Std.HashMap.getD_insert]
    by_cases htv : t = v
    · subst htv; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, true_or, and_true]
      constructor
      · rintro ((rfl | h) | ⟨rfl, -⟩) <;> simp_all
      · rintro (h | ⟨rfl, -⟩) <;> simp_all
    · have hne : (t == v) = false := by simpa using htv
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact .inl h
        · exact .inr ⟨rfl, .inr h⟩
      · rintro (h | ⟨rfl, h | h⟩)
        · exact .inl h
        · exact absurd h.symm htv
        · exact .inr ⟨rfl, h⟩

/-- Every label of the graph is a key of `predMap`. -/
theorem predMap_contains_of_mem (cfg : CFG String (BasicBlock String CmdT P)) {l : String}
    (h : l ∈ cfg.blocks.map (·.1)) : cfg.predMap.contains l = true := by
  rw [predMap_eq]
  have hsnd : ∀ (L : List (String × BasicBlock String CmdT P))
      (m : Std.HashMap String (List String)), m.contains l = true →
      (L.foldl (fun m lb => lb.2.transfer.targets.foldl
        (fun m s => m.insert s (lb.1 :: m.getD s [])) m) m).contains l = true := by
    intro L
    induction L with
    | nil => intro m hm; exact hm
    | cons lb L ih =>
      intro m hm
      refine ih _ ?_
      dsimp only
      generalize lb.2.transfer.targets = ts
      induction ts generalizing m with
      | nil => exact hm
      | cons t ts ih' => exact ih' _ (by rw [Std.HashMap.contains_insert, hm, Bool.or_true])
  have hfst : ∀ (L : List (String × BasicBlock String CmdT P))
      (m : Std.HashMap String (List String)), (l ∈ L.map (·.1) ∨ m.contains l = true) →
      (L.foldl (fun m lb => if (!m.contains lb.1) = true then m.insert lb.1 [] else m)
        m).contains l = true := by
    intro L
    induction L with
    | nil => intro m hm; simpa using hm
    | cons lb L ih =>
      intro m hm
      refine ih _ ?_
      dsimp only
      by_cases hl : l = lb.1
      · subst hl
        refine Or.inr ?_
        split
        · rw [Std.HashMap.contains_insert]; simp
        · rename_i hc; simpa using hc
      · simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with (hm | hm) | hm
        · exact absurd hm hl
        · exact Or.inl hm
        · refine Or.inr ?_
          split
          · rw [Std.HashMap.contains_insert, hm, Bool.or_true]
          · exact hm
  exact hsnd _ _ (hfst _ _ (Or.inl h))

/-- `predMap` lists, for each label, the blocks that jump to it. -/
theorem mem_predMap (cfg : CFG String (BasicBlock String CmdT P)) (p v : String) :
    p ∈ cfg.predMap.getD v [] ↔ ∃ blk, (p, blk) ∈ cfg.blocks ∧ v ∈ blk.transfer.targets := by
  rw [predMap_eq]
  suffices ∀ (L : List (String × BasicBlock String CmdT P)) (m : Std.HashMap String (List String)),
      p ∈ (L.foldl (fun m lb => lb.2.transfer.targets.foldl
        (fun m s => m.insert s (lb.1 :: m.getD s [])) m) m).getD v [] ↔
        p ∈ m.getD v [] ∨ ∃ blk, (p, blk) ∈ L ∧ v ∈ blk.transfer.targets by
    rw [this, first_getD _ _ (fun _ => by simp) v]
    simp
  intro L
  induction L with
  | nil => intro m; simp
  | cons lb L ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih, targets_mem]
    constructor
    · rintro ((h | ⟨rfl, h⟩) | ⟨blk, hb, hv⟩)
      · exact .inl h
      · exact .inr ⟨lb.2, List.mem_cons_self, h⟩
      · exact .inr ⟨blk, List.mem_cons_of_mem _ hb, hv⟩
    · rintro (h | ⟨blk, hb, hv⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hb with e | hb
        · subst e; exact .inl (.inr ⟨rfl, hv⟩)
        · exact .inr ⟨blk, hb, hv⟩

/-- With unique labels, `succMap` gives each block's targets. -/
theorem succMap_getD_of_mem (cfg : CFG String (BasicBlock String CmdT P)) (hnd : cfg.labels.Nodup)
    {l : String} {blk : BasicBlock String CmdT P} (h : (l, blk) ∈ cfg.blocks) :
    cfg.succMap.getD l [] = blk.transfer.targets := by
  unfold labels at hnd
  rw [succMap_getD hnd, List.lookup_of_mem_nodup _ hnd _ _ h]
  rfl

/-- The keys of `succMap` are the labels. -/
theorem succMap_contains_iff (cfg : CFG String (BasicBlock String CmdT P)) (l : String) :
    cfg.succMap.contains l = true ↔ l ∈ cfg.labels := by
  rw [succMap_contains, List.lookup_isSome_iff]
  unfold labels
  constructor
  · rintro ⟨p, hp, e⟩; exact List.mem_map.mpr ⟨p, hp, (beq_iff_eq.mp e).symm⟩
  · intro h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact ⟨p, hp, beq_self_eq_true _⟩

/-- With unique labels, `predMap` is the reverse of `succMap`. -/
theorem predMap_iff (cfg : CFG String (BasicBlock String CmdT P)) (hnd : cfg.labels.Nodup)
    (p v : String) : p ∈ cfg.predMap.getD v [] ↔ Edge cfg.succMap p v := by
  rw [mem_predMap]
  unfold Edge
  constructor
  · rintro ⟨blk, hb, hv⟩
    rw [succMap_getD_of_mem cfg hnd hb]; exact hv
  · intro hv
    have hp : p ∈ cfg.labels := (succMap_contains_iff cfg p).mp (contains_of_edge hv)
    unfold labels at hp
    obtain ⟨⟨l, blk⟩, hb, rfl⟩ := List.mem_map.mp hp
    rw [succMap_getD_of_mem cfg hnd hb] at hv
    exact ⟨blk, hb, hv⟩

end maps

/-! ## The breadth-first search of `reachableLabels` is closed under successors

`reachableSetFromSuccsWith` runs `fuel` rounds of a breadth-first search. Every round that leaves a
key of the successor map in the frontier visits a key not visited before, so with at least as many
rounds as keys the last frontier has no key, and every successor of a visited node is visited. -/

section Bfs

open Std

variable {P : PureExpr} {CmdT : Type}

/-- One expansion of the breadth-first search of `reachableSetFromSuccsWith` at the node `l`:
each successor of `l` not yet visited is visited and joins the next frontier. -/
private abbrev bfsInner (succs : HashMap String (List String)) (p : HashSet String × List String)
    (l : String) : HashSet String × List String :=
  (succs.getD l []).foldl (fun p s => if s ∈ p.1 then p else (p.1.insert s, s :: p.2)) p

/-- One round of the breadth-first search: every node of the frontier `p.2` expanded, from the
visited set `p.1` and an empty next frontier. -/
private abbrev bfsLayer (succs : HashMap String (List String)) (p : HashSet String × List String) :
    HashSet String × List String :=
  p.2.foldl (bfsInner succs) (p.1, [])

/-- `reachableSetFromSuccsWith` is `fuel` rounds of the search from the successors of `start`. -/
private theorem reachableSet_eq (succs : HashMap String (List String)) (fuel : Nat)
    (start : String) :
    reachableSetFromSuccsWith succs fuel start = ((List.range' 0 fuel).foldl
      (fun p _ => bfsLayer succs p)
      (HashSet.ofList (succs.getD start []), succs.getD start [])).1 := by
  have hite : ∀ (c : Prop) [Decidable c] (a b : HashSet String × List String),
      (if c then (pure (ForInStep.yield a) : Id _) else pure (ForInStep.yield b)) =
        pure (ForInStep.yield (if c then a else b)) := by
    intro c _ a b; split <;> rfl
  simp [reachableSetFromSuccsWith, hite]

/-- The expansion at one node visits exactly its successors, and the next frontier gains those
not visited before. -/
private theorem bfsInner_mem (succs : HashMap String (List String)) :
    ∀ (ss : List String) (p : HashSet String × List String) (x : String),
      (x ∈ (ss.foldl (fun p s => if s ∈ p.1 then p else (p.1.insert s, s :: p.2)) p).1 ↔
        x ∈ p.1 ∨ x ∈ ss) ∧
      (x ∈ (ss.foldl (fun p s => if s ∈ p.1 then p else (p.1.insert s, s :: p.2)) p).2 ↔
        x ∈ p.2 ∨ x ∈ ss ∧ x ∉ p.1)
  | [], p, x => by simp
  | s :: ss, p, x => by
    by_cases hs : s ∈ p.1
    · have ih := bfsInner_mem succs ss p x
      simp only [List.foldl_cons, hs, ite_true, List.mem_cons]
      refine ⟨by rw [ih.1]; grind, by rw [ih.2]; grind⟩
    · have ih := bfsInner_mem succs ss (p.1.insert s, s :: p.2) x
      simp only [List.foldl_cons, hs, ite_false, List.mem_cons]
      refine ⟨by rw [ih.1, HashSet.mem_insert, beq_iff_eq]; grind,
        by rw [ih.2, HashSet.mem_insert, beq_iff_eq]; grind⟩

/-- A round visits exactly the successors of its frontier, and the next frontier is those not
visited before. -/
private theorem bfsLayer_mem (succs : HashMap String (List String)) :
    ∀ (F : List String) (p : HashSet String × List String) (x : String),
      (x ∈ (F.foldl (bfsInner succs) p).1 ↔ x ∈ p.1 ∨ ∃ l ∈ F, x ∈ succs.getD l []) ∧
      (x ∈ (F.foldl (bfsInner succs) p).2 ↔
        x ∈ p.2 ∨ (∃ l ∈ F, x ∈ succs.getD l []) ∧ x ∉ p.1)
  | [], p, x => by simp
  | l :: F, p, x => by
    have ih := bfsLayer_mem succs F (bfsInner succs p l) x
    have hi := bfsInner_mem succs (succs.getD l []) p x
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    refine ⟨by rw [ih.1, hi.1]; grind, by rw [ih.2, hi.2, hi.1]; grind⟩

/-- The keys of `succs` that the visited set `V` misses. -/
private def unvisited (succs : HashMap String (List String)) (V : HashSet String) : Nat :=
  (succs.keys.filter fun x => !V.contains x).length

/-- Visiting more nodes leaves no more of a list unvisited, and strictly fewer when a node of the
list not visited before is visited. -/
private theorem filter_unvisited {V V' : HashSet String} (hsub : ∀ x, x ∈ V → x ∈ V') :
    ∀ ks : List String,
      (ks.filter fun x => !V'.contains x).length ≤ (ks.filter fun x => !V.contains x).length ∧
      ∀ k ∈ ks, k ∉ V → k ∈ V' →
        (ks.filter fun x => !V'.contains x).length < (ks.filter fun x => !V.contains x).length
  | [] => ⟨Nat.le_refl _, nofun⟩
  | a :: ks => by
    obtain ⟨ih, ih'⟩ := filter_unvisited hsub ks
    have hV : V.contains a = true → V'.contains a = true := by
      simpa only [HashSet.mem_iff_contains] using hsub a
    refine ⟨?_, fun k hk hkV hkV' => ?_⟩
    · cases ha : V.contains a <;> cases ha' : V'.contains a <;>
        simp only [List.filter_cons, ha, ha', Bool.not_true, Bool.not_false, ite_true, ite_false,
          List.length_cons, Bool.false_eq_true] <;> simp_all <;> omega
    · rcases List.mem_cons.1 hk with rfl | hk
      · rw [HashSet.mem_iff_contains, Bool.not_eq_true] at hkV
        rw [HashSet.mem_iff_contains] at hkV'
        simp only [List.filter_cons, hkV, hkV', Bool.not_true, Bool.not_false, ite_true,
          ite_false, List.length_cons, Bool.false_eq_true]
        omega
      · have hlt := ih' k hk hkV hkV'
        cases ha : V.contains a <;> cases ha' : V'.contains a <;>
          simp only [List.filter_cons, ha, ha', Bool.not_true, Bool.not_false, ite_true, ite_false,
            List.length_cons, Bool.false_eq_true] <;> simp_all <;> omega

/-- The invariant of the search after `i` rounds, at the visited set `p.1` and the frontier `p.2`:
the frontier is visited; the successors of `start` are visited; every successor of a visited node
outside the frontier is visited; and when the frontier holds a key of `succs`, at least `i + 1`
keys are visited (`unvisited succs p.1 + i + 1` is at most the number of keys). -/
private def BfsInv (succs : HashMap String (List String)) (start : String) (i : Nat)
    (p : HashSet String × List String) : Prop :=
  (∀ x ∈ p.2, x ∈ p.1) ∧ (∀ x ∈ succs.getD start [], x ∈ p.1) ∧
    (∀ x, x ∈ p.1 → x ∉ p.2 → ∀ s ∈ succs.getD x [], s ∈ p.1) ∧
    ((∃ k ∈ p.2, succs.contains k = true) → unvisited succs p.1 + i + 1 ≤ succs.keys.length)

/-- A node with a successor is a key. -/
private theorem contains_of_mem_getD {succs : HashMap String (List String)} {l s : String}
    (h : s ∈ succs.getD l []) : succs.contains l = true := by
  rw [HashMap.getD_eq_getD_getElem?] at h
  cases hl : succs[l]? with
  | none => simp [hl] at h
  | some _ => rw [HashMap.contains_eq_isSome_getElem?, hl]; rfl

/-- The invariant of the search (`BfsInv`) holds at the start, with the successors of `start` as
both the visited set and the frontier: the frontier and the successors of `start` are visited, no
visited node is outside the frontier, and a key in the frontier is a visited key. -/
private theorem bfsInv_init (succs : HashMap String (List String)) (start : String) :
    BfsInv succs start 0 (HashSet.ofList (succs.getD start []), succs.getD start []) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hF => ?_, fun ⟨k, hk, hc⟩ => ?_⟩
  · simpa [HashSet.mem_ofList] using hx
  · simpa [HashSet.mem_ofList] using hx
  · exact absurd (by simpa [HashSet.mem_ofList] using hx) hF
  · have hlt : unvisited succs (HashSet.ofList (succs.getD start [])) < succs.keys.length :=
      List.length_filter_lt_length_iff_exists.2
        ⟨k, HashMap.mem_keys.2 (HashMap.mem_iff_contains.2 hc), by
          simpa [← HashSet.mem_iff_contains, HashSet.mem_ofList] using hk⟩
    show unvisited succs (HashSet.ofList (succs.getD start [])) + 0 + 1 ≤ succs.keys.length
    omega

/-- Each round keeps the invariant of the search (`BfsInv`), counting one more round: the frontier
and the successors of `start` stay visited, a visited node outside the new frontier has its
successors visited, and a key in the new frontier comes with one more visited key. -/
private theorem bfsInv_step (succs : HashMap String (List String)) (start : String) {i : Nat}
    {p : HashSet String × List String} (h : BfsInv succs start i p) :
    BfsInv succs start (i + 1) (bfsLayer succs p) := by
  obtain ⟨hFV, hseed, hcl, hJ⟩ := h
  have hm := bfsLayer_mem succs p.2 (p.1, [])
  simp only [List.not_mem_nil, false_or] at hm
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hF s hs => ?_, fun ⟨k, hk, hc⟩ => ?_⟩
  · exact (hm x).1.2 (.inr ((hm x).2.1 hx).1)
  · exact (hm x).1.2 (.inl (hseed x hx))
  · rcases (hm x).1.1 hx with hx | ⟨l, hl, hxl⟩
    · by_cases hxF : x ∈ p.2
      · exact (hm s).1.2 (.inr ⟨x, hxF, hs⟩)
      · exact (hm s).1.2 (.inl (hcl x hx hxF s hs))
    · by_cases hxV : x ∈ p.1
      · by_cases hxF : x ∈ p.2
        · exact (hm s).1.2 (.inr ⟨x, hxF, hs⟩)
        · exact (hm s).1.2 (.inl (hcl x hxV hxF s hs))
      · exact absurd ((hm x).2.2 ⟨⟨l, hl, hxl⟩, hxV⟩) hF
  · obtain ⟨⟨l, hl, hkl⟩, hkV⟩ := (hm k).2.1 hk
    have hJl := hJ ⟨l, hl, contains_of_mem_getD hkl⟩
    have hlt := (filter_unvisited (fun x hx => (hm x).1.2 (.inl hx)) succs.keys).2 k
      (HashMap.mem_keys.2 (HashMap.mem_iff_contains.2 hc)) hkV ((hm k).1.2 (.inr ⟨l, hl, hkl⟩))
    simp only [unvisited, bfsLayer] at hlt hJl ⊢
    omega

/-- After `n` rounds the invariant of the search (`BfsInv`) holds: the frontier and the successors
of `start` are visited, a visited node outside the frontier has its successors visited, and when
the frontier holds a key, at least `n + 1` keys are visited. -/
private theorem bfsInv_iter (succs : HashMap String (List String)) (start : String) :
    ∀ n, BfsInv succs start n ((List.range' 0 n).foldl (fun p _ => bfsLayer succs p)
      (HashSet.ofList (succs.getD start []), succs.getD start []))
  | 0 => bfsInv_init succs start
  | n + 1 => by
    rw [List.range'_1_concat, List.foldl_append]
    exact bfsInv_step succs start (bfsInv_iter succs start n)

/-- **The search with enough rounds is closed under successors.** With at least as many rounds as
`succs` has keys, every successor of `start` and of a visited node is visited. -/
theorem reachableSet_closed (succs : HashMap String (List String)) {fuel : Nat} (start : String)
    (hfuel : succs.size ≤ fuel) :
    (∀ s ∈ succs.getD start [], s ∈ reachableSetFromSuccsWith succs fuel start) ∧
      ∀ l ∈ reachableSetFromSuccsWith succs fuel start, ∀ s ∈ succs.getD l [],
        s ∈ reachableSetFromSuccsWith succs fuel start := by
  rw [reachableSet_eq]
  obtain ⟨-, hseed, hcl, hJ⟩ := bfsInv_iter succs start fuel
  refine ⟨hseed, fun l hl s hs => ?_⟩
  by_cases hF : l ∈ ((List.range' 0 fuel).foldl (fun p _ => bfsLayer succs p)
      (HashSet.ofList (succs.getD start []), succs.getD start [])).2
  · have hJl := hJ ⟨l, hF, contains_of_mem_getD hs⟩
    rw [HashMap.length_keys] at hJl
    omega
  · exact hcl l hl hF s hs




/-- Inserting the blocks of a list adds at most one key per block. -/
private theorem size_foldl_insert {B : Type} (f : B → List String) :
    ∀ (blocks : List (String × B)) (m : HashMap String (List String)),
      (blocks.foldl (fun m (lb : String × B) => m.insert lb.1 (f lb.2)) m).size ≤
        m.size + blocks.length
  | [], m => by simp
  | (l, b) :: blocks, m => by
    have hrec := size_foldl_insert f blocks (m.insert l (f b))
    have hins := HashMap.size_insert_le (m := m) (k := l) (v := f b)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **Reachability is closed under successors.** A successor of a label that `reachableLabels`
reaches is reached. -/
theorem reachableLabels_closed {cfg : CFG String (DetBlock String CmdT P)} {l s : String}
    (hl : l ∈ cfg.reachableLabels) (hs : s ∈ cfg.succMap.getD l []) : s ∈ cfg.reachableLabels := by
  have hsize : cfg.succMap.size ≤ cfg.blocks.length := by
    have hs := size_foldl_insert (fun b : DetBlock String CmdT P => b.transfer.targets)
      cfg.blocks {}
    simp only [HashMap.size_empty, Nat.zero_add] at hs
    exact hs
  obtain ⟨hseed, hcl⟩ := reachableSet_closed cfg.succMap cfg.entry hsize
  unfold reachableLabels at hl ⊢
  rw [HashSet.mem_insert] at hl ⊢
  rcases hl with hl | hl
  · rw [beq_iff_eq] at hl
    subst hl
    exact .inr (hseed s hs)
  · exact .inr (hcl l hl s hs)

/-- The entry is reached. -/
theorem entry_mem_reachableLabels (cfg : CFG String (DetBlock String CmdT P)) :
    cfg.entry ∈ cfg.reachableLabels :=
  HashSet.mem_insert_self

end Bfs

end -- public section

end CFG
end Imperative
