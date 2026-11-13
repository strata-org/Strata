/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.CFG

/-! # Walks, and the traversals of a CFG

Walks along a relation (`Walk`), the edges and reachability of a successor map (`Edge`, `Reaches`),
and the invariant that each step of a depth-first search from one root `r` keeps: the search of
`reversePostorderGo`, as `reversePostorderFrom succs [r]` (in `Strata.DL.Imperative.CFG`) runs it.
The dominator analysis (`computeIdoms`) numbers nodes by that search's reverse postorder.

## Main results

* `DFSInv.init`, `DFSInv.finish`, `DFSInv.skip`, `DFSInv.expand`: the invariant of the
  depth-first search holds at its start, and each step keeps it.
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
private theorem idxOf_cons_ne {α : Type} [BEq α] [LawfulBEq α] {v x : α} {l : List α}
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

end -- public section

end CFG
end Imperative
