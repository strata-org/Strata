/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFGProps
public import Strata.DL.Imperative.CFGOrderProps
public import Strata.DL.Imperative.CFGReachProps
import all Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.CFGProps

/-! # Correctness of the cycle analysis

`cycleLabelsWith succs labels` lists exactly the nodes that the depth-first search from `labels`
reaches and that lie on a cycle (some walk leaves the node and returns to it).

It is Kosaraju's algorithm: the reverse postorder `L` of a depth-first search, then, in the order
of `L`, a flood over the reversed edges from each node not yet assigned to a component. Write
`x ∼ y` when `x` and `y` reach each other (they are in the same component). The proof has three
steps.

1. The order of `L` (`reversePostorderFrom_order`): if `w` reaches `r`, both in `L`, and `r`
  does not reach `w`, then some `x ∼ w` comes before `r` in `L`. The search keeps an invariant
  that implies it: a finished node that reaches an unfinished key has an active node in its
  component, because the active nodes form a chain that reaches the node on top.
2. The flood from `r`, with the set `A` of nodes already assigned, returns the nodes of `L` with
  a walk to `r` through nodes of `L` outside `A`.
3. The outer loop: `A` is always a union of whole components, and holds every node before `r`
  in `L`. A node returned by the flood from `r` reaches `r`; if `r` did not reach it, step 1 would
  put a node of its component before `r`, hence in `A`. So the flood returns exactly `r`'s
  component, and a node of it lies on a cycle exactly when it has a self-loop or the component
  has more than one node.

## Main results

* `Walk.mem_reaches`: a node of a walk lies between its ends.
* `KInv.finish`: finishing a node keeps the invariant of the search from several roots.
* `reversePostorderFrom_nodup_mem`, `reversePostorderFrom_order`: the search from several roots
  lists each reachable key once; the order of components in it.
* `mem_predsOf`, `pushStep_foldl_spec`: the reversed edges; pushing a node's unassigned
  predecessors.
* `FloodInv.final`: the flood returns the nodes with a walk to its start outside the assigned set.
* `OuterInv.step`: each step of the outer loop keeps its invariant (each flood returns exactly one
  component).
* `OnCycle`, `mark_spec`: a node lies on a cycle; marking a component adds its nodes that have
  a self-loop, or all of them if it has at least two nodes.
* `cycleLabelsWith_correct`, `cycleLabelsComplete`, `cycleLabelsCorrect_holds`: the nodes listed
  are those the search from the labels reaches that lie on a cycle, so `CycleLabelsCorrect` holds.
-/

namespace Imperative
namespace CFG

public section

/-! ## Walks -/

section walks
variable {succs : Std.HashMap String (List String)}

/-- An edge is a walk. -/
theorem Reaches.of_edge {a b : String} (h : Edge succs a b) : Reaches succs a b :=
  (Reaches.refl a).tail h

/-- A walk starts at its end or at a key. -/
private theorem Reaches.eq_or_key {a b : String} (h : Reaches succs a b) :
    a = b ∨ succs.contains a = true := by
  rcases h.head with e | ⟨_, he, -⟩
  · exact .inl e
  · exact .inr (contains_of_edge he)

/-- A walk between two different nodes starts with an edge. -/
theorem Reaches.first_edge {a b : String} (h : Reaches succs a b) (hab : a ≠ b) :
    ∃ s, Edge succs a s ∧ Reaches succs s b :=
  h.head.resolve_left hab

/-- A node of a walk is reached from its start and reaches its end. -/
theorem Walk.mem_reaches {a b z : String} {ls : List String} (h : Walk (Edge succs) a b ls)
    (hz : z ∈ ls) : Reaches succs a z ∧ Reaches succs z b := by
  induction h with
  | refl => rw [List.mem_singleton.mp hz]; exact ⟨.refl _, .refl _⟩
  | @step u v ls hw he ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨⟨_, .step hw he⟩, .refl _⟩
    · obtain ⟨h1, h2⟩ := ih hz
      exact ⟨h1, h2.trans (.of_edge he)⟩

/-- A walk extended at its start. -/
private theorem Walk.cons_start {a b c : String} {ls : List String} (he : Edge succs a b)
    (h : Walk (Edge succs) b c ls) : Walk (Edge succs) a c (ls ++ [a]) := by
  induction h with
  | refl => exact .step (.refl a) he
  | step _ he' ih => exact .step ih he'

end walks

/-! ## The search from several roots

The invariant of the search in `CFGProps.lean`, for several roots, with what Kosaraju's
algorithm needs: the markers below an entry reach it (`anc`); an active node's key successors are
visited or pending above its marker (`act`); a finished node's are visited (`fin`); and two facts
about the order in which components finish (`comp`, `order`). -/

/-- The entries above `a`'s marker. -/
@[expose] def above (a : String) (st : List (String × Bool)) : List (String × Bool) :=
  st.takeWhile fun e => e != (a, true)

/-- `above` on a cons: empty at the marker, else the entry and the rest. -/
private theorem above_cons (a : String) (e : String × Bool) (st : List (String × Bool)) :
    above a (e :: st) = if e = (a, true) then [] else e :: above a st := by
  unfold above
  rw [List.takeWhile_cons]
  by_cases h : e = (a, true) <;> simp [h]

/-- Pending entries pushed on top are all above every marker. -/
private theorem above_pending (a : String) (ks : List String) (st : List (String × Bool)) :
    above a (ks.map (·, false) ++ st) = ks.map (·, false) ++ above a st := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.cons_append, above_cons, ih]
    simp

/-- The entries above a marker are entries of the stack. -/
private theorem mem_of_mem_above {a : String} {st : List (String × Bool)} {e : String × Bool}
    (h : e ∈ above a st) : e ∈ st :=
  (List.takeWhile_sublist _).subset h

section kinv
variable (succs : Std.HashMap String (List String)) (R : List String)

/-- What holds of the search's state after every step, for a search from the roots `R`. -/
structure KInv (st : List (String × Bool)) (visited : Std.HashSet String) (rpo : List String) :
    Prop where
  visited_iff : ∀ x, visited.contains x = true ↔ x ∈ rpo ∨ (x, true) ∈ st
  nodup : (rpo ++ markers st).Nodup
  stack_ok : ∀ e ∈ st, succs.contains e.1 = true ∧ ∃ r ∈ R, Reaches succs r e.1
  rpo_ok : ∀ x ∈ rpo, succs.contains x = true ∧ ∃ r ∈ R, Reaches succs r x
  roots : ∀ r ∈ R, succs.contains r = true → visited.contains r = true ∨ (r, false) ∈ st
  /-- The markers below an entry reach it. -/
  anc : AllBelow (fun e t => ∀ a, (a, true) ∈ t → Reaches succs a e.1) st
  /-- An active node's key successors are visited or pending above its marker. -/
  act : ∀ a, (a, true) ∈ st → ∀ s, Edge succs a s → succs.contains s = true →
    visited.contains s = true ∨ (s, false) ∈ above a st
  /-- A finished node's key successors are visited. -/
  fin : ∀ x ∈ rpo, ∀ s, Edge succs x s → succs.contains s = true → visited.contains s = true
  /-- A key reached from a finished node is finished, or the finished node's component has an
  active node. -/
  comp : ∀ w ∈ rpo, ∀ y, Reaches succs w y → succs.contains y = true →
    y ∈ rpo ∨ ∃ x, (x, true) ∈ st ∧ Reaches succs x w ∧ Reaches succs w x
  /-- If `w` reaches a finished `r` that does not reach back, some node of `w`'s component is
  unfinished or finished after `r`. -/
  order : ∀ r ∈ rpo, ∀ w, Reaches succs w r → ¬ Reaches succs r w →
    ∃ x, Reaches succs x w ∧ Reaches succs w x ∧
      (x ∉ rpo ∨ (x ∈ rpo ∧ rpo.idxOf x < rpo.idxOf r))

end kinv

section ksteps
variable {succs : Std.HashMap String (List String)} {R : List String}

/-- A node is in `markers st` exactly when the stack holds its finished marker. -/
private theorem mem_markers {st : List (String × Bool)} {x : String} :
    x ∈ markers st ↔ (x, true) ∈ st := by
  simp [markers]

/-- A walk from a finished node to an unfinished key passes through a visited, unfinished
node, when every finished node's key successors are visited. -/
private theorem first_unfinished {F : List String} {visited : Std.HashSet String}
    (hfin : ∀ x ∈ F, ∀ s, Edge succs x s → succs.contains s = true → visited.contains s = true)
    {w y : String} (hw : w ∈ F) (hwy : Reaches succs w y) (hy : succs.contains y = true) :
    y ∈ F ∨ ∃ z, Reaches succs w z ∧ visited.contains z = true ∧ z ∉ F := by
  obtain ⟨ls, wk⟩ := hwy
  induction wk with
  | refl => exact .inl hw
  | @step u v ls hwu he ih =>
    rcases ih (contains_of_edge he) with hu | ⟨z, hz⟩
    · by_cases hv : v ∈ F
      · exact .inl hv
      · exact .inr ⟨v, ⟨_, .step hwu he⟩, hfin u hu v he hy, hv⟩
    · exact .inr ⟨z, hz⟩

/-- Finishing the node on top of the stack keeps the invariant. -/
theorem KInv.finish {v : String} {rest : List (String × Bool)} {visited : Std.HashSet String}
    {rpo : List String} (h : KInv succs R ((v, true) :: rest) visited rpo) :
    KInv succs R rest visited (v :: rpo) := by
  have hm : markers ((v, true) :: rest) = v :: markers rest := by simp [markers]
  have hnd := h.nodup
  rw [hm, List.perm_middle.nodup_iff] at hnd
  have hv : v ∉ rpo := fun hv => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ hv)
  have hvm : (v, true) ∉ rest := fun e =>
    (List.nodup_cons.mp hnd).1 (List.mem_append_right _ (mem_markers.mpr e))
  have hrestm : ∀ x, (x, true) ∈ rest → x ∉ rpo := fun x hx hxr =>
    (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 x hxr x (mem_markers.mpr hx) rfl
  -- The finished nodes, `v` included, have only visited key successors.
  have hfin' : ∀ x ∈ v :: rpo, ∀ s, Edge succs x s → succs.contains s = true →
      visited.contains s = true := by
    intro x hx s he hs
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases h.act x List.mem_cons_self s he hs with h1 | h1
      · exact h1
      · rw [above_cons] at h1; simp at h1
    · exact h.fin x hx s he hs
  -- A walk from `v` to an unfinished key meets an active node, which reaches `v`.
  have hfromv : ∀ y, Reaches succs v y → succs.contains y = true → y ∉ v :: rpo →
      ∃ x, (x, true) ∈ rest ∧ Reaches succs x v ∧ Reaches succs v x := by
    intro y hvy hy hyn
    rcases first_unfinished hfin' List.mem_cons_self hvy hy with h1 | ⟨z, hvz, hzv, hzn⟩
    · exact absurd h1 hyn
    · have hz : (z, true) ∈ (v, true) :: rest := by
        rcases (h.visited_iff z).mp hzv with h2 | h2
        · exact absurd (List.mem_cons_of_mem _ h2) hzn
        · exact h2
      have hz' : (z, true) ∈ rest := by
        rcases List.mem_cons.mp hz with h2 | h2
        · cases h2; exact absurd List.mem_cons_self hzn
        · exact h2
      exact ⟨z, hz', h.anc.1 z hz', hvz⟩
  refine ⟨fun x => ?_, ?_, fun e he => h.stack_ok e (List.mem_cons_of_mem _ he), ?_,
    fun r hr hk => ?_, h.anc.2, fun a ha s he hs => ?_, hfin', ?_, ?_⟩
  · rw [h.visited_iff]
    simp only [List.mem_cons, Prod.mk.injEq, and_true]
    rw [or_assoc]; exact or_left_comm
  · rw [List.cons_append]; exact hnd
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.stack_ok _ List.mem_cons_self
    · exact h.rpo_ok x hx
  · rcases h.roots r hr hk with h1 | h1
    · exact .inl h1
    · right
      rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2
      · exact h2
  · rcases h.act a (List.mem_cons_of_mem _ ha) s he hs with h1 | h1
    · exact .inl h1
    · right
      have hav : (v, true) ≠ (a, true) := fun e => by cases e; exact hvm ha
      rw [above_cons] at h1; simp only [hav, ↓reduceIte] at h1
      rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2
      · exact h2
  · intro w hw y hwy hy
    by_cases hyf : y ∈ v :: rpo
    · exact .inl hyf
    · right
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hfromv y hwy hy hyf
      · rcases h.comp w hw y hwy hy with h1 | ⟨x, hx, hxw, hwx⟩
        · exact absurd (List.mem_cons_of_mem _ h1) hyf
        · rcases List.mem_cons.mp hx with h2 | h2
          · cases h2
            obtain ⟨z, hz, hzv, hvz⟩ := hfromv y (hxw.trans hwy) hy hyf
            exact ⟨z, hz, hzv.trans hxw, hwx.trans hvz⟩
          · exact ⟨x, h2, hxw, hwx⟩
  · intro r hr w hwr hrw
    rcases List.mem_cons.mp hr with rfl | hr
    · -- `r` is `v`, just finished.
      by_cases hwf : w ∈ r :: rpo
      · rcases List.mem_cons.mp hwf with rfl | hw
        · exact absurd (.refl _) hrw
        · have hk := (h.stack_ok _ List.mem_cons_self).1
          rcases h.comp w hw r hwr hk with h1 | ⟨x, hx, hxw, hwx⟩
          · exact absurd h1 hv
          · have hxr : (x, true) ∈ rest := by
              rcases List.mem_cons.mp hx with h2 | h2
              · cases h2; exact absurd hxw hrw
              · exact h2
            refine ⟨x, hxw, hwx, .inl fun hxf => ?_⟩
            rcases List.mem_cons.mp hxf with rfl | hxf
            · exact hvm hxr
            · exact hrestm x hxr hxf
      · exact ⟨w, .refl _, .refl _, .inl hwf⟩
    · obtain ⟨x, hxw, hwx, hx⟩ := h.order r hr w hwr hrw
      have hrv : r ≠ v := fun e => hv (e ▸ hr)
      refine ⟨x, hxw, hwx, ?_⟩
      rcases hx with hx | ⟨hx, hlt⟩
      · by_cases hxv : x = v
        · subst hxv
          right
          refine ⟨List.mem_cons_self, ?_⟩
          rw [idxOf_cons_ne hrv]; simp
        · exact .inl fun e => (List.mem_cons.mp e).elim hxv hx
      · have hxv : x ≠ v := fun e => hv (e ▸ hx)
        right
        refine ⟨List.mem_cons_of_mem _ hx, ?_⟩
        rw [idxOf_cons_ne hrv, idxOf_cons_ne hxv]; omega

end ksteps

/-! ## The other steps -/

section ksteps2
variable {succs : Std.HashMap String (List String)} {R : List String}

/-- Skipping a pending node that is already visited keeps the invariant. -/
private theorem KInv.skip {l : String} {rest : List (String × Bool)} {visited : Std.HashSet String}
    {rpo : List String} (h : KInv succs R ((l, false) :: rest) visited rpo)
    (hl : visited.contains l = true) :
    KInv succs R rest visited rpo := by
  have hm : markers ((l, false) :: rest) = markers rest := by simp [markers]
  have hmem : ∀ x, (x, true) ∈ (l, false) :: rest ↔ (x, true) ∈ rest := by simp
  refine ⟨fun x => ?_, hm ▸ h.nodup, fun e he => h.stack_ok e (List.mem_cons_of_mem _ he),
    h.rpo_ok, fun r hr hk => ?_, h.anc.2, fun a ha s he hs => ?_, h.fin, fun w hw y hwy hy => ?_,
    h.order⟩
  · rw [h.visited_iff, hmem]
  · rcases h.roots r hr hk with h1 | h1
    · exact .inl h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2; exact .inl hl
      · exact .inr h2
  · rcases h.act a ((hmem a).mpr ha) s he hs with h1 | h1
    · exact .inl h1
    · rw [above_cons] at h1
      simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte] at h1
      rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2; exact .inl hl
      · exact .inr h2
  · rcases h.comp w hw y hwy hy with h1 | ⟨x, hx, hxw⟩
    · exact .inl h1
    · exact .inr ⟨x, (hmem x).mp hx, hxw⟩

/-- Expanding a pending node that is not yet visited keeps the invariant. -/
private theorem KInv.expand {l : String} {rest : List (String × Bool)}
    {visited : Std.HashSet String} {rpo : List String}
    (h : KInv succs R ((l, false) :: rest) visited rpo)
    (hl : visited.contains l = false) :
    KInv succs R ((dfsKids succs visited l).map (·, false) ++ (l, true) :: rest)
      (visited.insert l) rpo := by
  have hm : markers ((dfsKids succs visited l).map (·, false) ++ (l, true) :: rest) =
      l :: markers rest := by
    simp [markers, List.filterMap_append, List.filterMap_map]
  have hm0 : markers ((l, false) :: rest) = markers rest := by simp [markers]
  have hlr : l ∉ rpo ∧ (l, true) ∉ (l, false) :: rest := by
    refine not_or.mp fun h' => ?_
    have := (h.visited_iff l).mpr h'
    rw [hl] at this; cases this
  have hlrest : (l, true) ∉ rest := fun e => hlr.2 (List.mem_cons_of_mem _ e)
  have hlm : l ∉ markers rest := fun e => hlrest (mem_markers.mp e)
  have hkid : ∀ s ∈ dfsKids succs visited l,
      Edge succs l s ∧ succs.contains s = true ∧ (visited.insert l).contains s = false := by
    intro s hs
    simp only [dfsKids, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact ⟨hs.1, hs.2.1, hs.2.2⟩
  have hmem : ∀ x, (x, true) ∈ (dfsKids succs visited l).map (·, false) ++ (l, true) :: rest ↔
      x = l ∨ (x, true) ∈ rest := by
    intro x; simp [eq_comm]
  have hmem0 : ∀ x, (x, true) ∈ (l, false) :: rest ↔ (x, true) ∈ rest := by simp
  have hvis : ∀ x, visited.contains x = true → (visited.insert l).contains x = true := by
    intro x hx; rw [Std.HashSet.contains_insert, hx, Bool.or_true]
  have hl0 := h.stack_ok _ List.mem_cons_self
  refine ⟨fun x => ?_, ?_, ?_, h.rpo_ok, fun r hr hk => ?_, ?_, fun a ha s he hs => ?_,
    fun x hx s he hs => hvis s (h.fin x hx s he hs), fun w hw y hwy hy => ?_, h.order⟩
  · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h.visited_iff, hmem, hmem0,
      eq_comm (a := l)]
    exact or_left_comm
  · rw [hm, List.perm_middle.nodup_iff, List.nodup_cons]
    refine ⟨?_, by rw [← hm0]; exact h.nodup⟩
    simp only [List.mem_append, not_or]
    exact ⟨hlr.1, hlm⟩
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_cons] at he
    rcases he with ⟨s, hs, rfl⟩ | rfl | he
    · obtain ⟨he, hk, -⟩ := hkid s hs
      obtain ⟨r, hr, hrl⟩ := hl0.2
      exact ⟨hk, r, hr, hrl.trans (.of_edge he)⟩
    · exact hl0
    · exact h.stack_ok e (List.mem_cons_of_mem _ he)
  · rcases h.roots r hr hk with h1 | h1
    · exact .inl (hvis r h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · cases h2; left; rw [Std.HashSet.contains_insert]; simp
      · right; simp [h2]
  · rw [AllBelow.append]
    refine ⟨?_, fun a ha => h.anc.1 a ha, h.anc.2⟩
    -- The kids: `l` is below each, and the markers below `l` reach `l`.
    have : ∀ (ks : List String), (∀ s ∈ ks, Edge succs l s) →
        AllBelow (fun e t => ∀ a, (a, true) ∈ t ++ (l, true) :: rest → Reaches succs a e.1)
          (ks.map (·, false)) := by
      intro ks
      induction ks with
      | nil => intro _; trivial
      | cons k ks ih =>
        intro hks
        refine ⟨fun a ha => ?_, ih fun s hs => hks s (List.mem_cons_of_mem _ hs)⟩
        have hk := hks k List.mem_cons_self
        simp only [List.mem_append, List.mem_map, Prod.mk.injEq, Bool.false_eq_true, and_false,
          exists_false, List.mem_cons, false_or] at ha
        rcases ha with ⟨rfl, -⟩ | ha
        · exact .of_edge hk
        · exact (h.anc.1 a ha).trans (.of_edge hk)
    exact this _ fun s hs => (hkid s hs).1
  · rw [above_pending]
    rcases (hmem a).mp ha with rfl | ha'
    · rw [above_cons]
      simp only [↓reduceIte, List.append_nil]
      by_cases hv : (visited.insert a).contains s = true
      · exact .inl hv
      · right
        simp only [List.mem_map, Prod.mk.injEq, and_true, exists_eq_right]
        simp only [dfsKids, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨he, hs, by simpa using hv⟩
    · have hla : (l, true) ≠ (a, true) := fun e => by cases e; exact hlrest ha'
      rw [above_cons]
      simp only [hla, ↓reduceIte]
      rcases h.act a ((hmem0 a).mpr ha') s he hs with h1 | h1
      · exact .inl (hvis s h1)
      · rw [above_cons] at h1
        simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte] at h1
        rcases List.mem_cons.mp h1 with h2 | h2
        · cases h2; left; rw [Std.HashSet.contains_insert]; simp
        · right; exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  · rcases h.comp w hw y hwy hy with h1 | ⟨x, hx, hxw⟩
    · exact .inl h1
    · exact .inr ⟨x, (hmem x).mpr (.inr ((hmem0 x).mp hx)), hxw⟩

/-- Visited nodes have only visited or pending key successors. -/
private theorem KInv.closed {st : List (String × Bool)} {visited : Std.HashSet String}
    {rpo : List String} (h : KInv succs R st visited rpo) {v : String}
    (hv : visited.contains v = true) {s : String} (he : Edge succs v s)
    (hs : succs.contains s = true) : visited.contains s = true ∨ (s, false) ∈ st := by
  rcases (h.visited_iff v).mp hv with h1 | h1
  · exact .inl (h.fin v h1 s he hs)
  · exact (h.act v h1 s he hs).imp_right mem_of_mem_above

end ksteps2

/-! ## The whole search, from several roots -/

section krun
variable {succs : Std.HashMap String (List String)} {R : List String}

/-- From a state that meets the invariant, with enough fuel, the search ends with an empty
stack in a state that meets it too. -/
private theorem reversePostorderGo_kinv :
    ∀ (fuel : Nat) (st : List (String × Bool)) (visited : Std.HashSet String)
      (rpo : List String), KInv succs R st visited rpo →
      st.length + unvisitedWeight succs visited ≤ fuel →
      ∃ vis, KInv succs R [] vis (reversePostorderGo succs fuel st visited rpo) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st visited rpo h hle
    have : st = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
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

/-- The first state of the search from the roots `R`. -/
private theorem kinv_init (R : List String) :
    KInv succs R ((R.filter succs.contains).map (·, false)) {} [] := by
  have hnomark : ∀ x, (x, true) ∉ (R.filter succs.contains).map (·, false) := by simp
  refine ⟨fun x => ?_, ?_, fun e he => ?_, fun x hx => (nomatch hx), fun r hr hk => ?_, ?_,
    fun a ha => absurd ha (hnomark a), fun x hx => (nomatch hx), fun w hw => (nomatch hw),
    fun r hr => (nomatch hr)⟩
  · simp only [Std.HashSet.contains_empty, Bool.false_eq_true, List.not_mem_nil, false_or]
    exact ⟨fun h => (nomatch h), fun h => absurd h (hnomark x)⟩
  · have : markers ((R.filter succs.contains).map (·, false)) = [] := by
      rw [markers, List.filterMap_eq_nil_iff]; simp
    rw [this]; exact List.nodup_nil
  · simp only [List.mem_map, List.mem_filter] at he
    obtain ⟨r, ⟨hr, hk⟩, rfl⟩ := he
    exact ⟨hk, r, hr, .refl r⟩
  · exact .inr (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hk⟩, rfl⟩)
  · have : ∀ (ks : List String),
        AllBelow (fun e t => ∀ a, (a, true) ∈ t → Reaches succs a e.1) (ks.map (·, false)) := by
      intro ks
      induction ks with
      | nil => trivial
      | cons k ks ih => exact ⟨fun a ha => by simp at ha, ih⟩
    exact this _

/-- The search from the roots `R` ends in a state with an empty stack that meets the
invariant. -/
private theorem reversePostorderFrom_kinv (R : List String) :
    ∃ vis, KInv succs R [] vis (reversePostorderFrom succs R) := by
  unfold reversePostorderFrom
  refine reversePostorderGo_kinv _ _ _ _ (kinv_init R) ?_
  have hwe := weight_empty_le succs
  have hlen : ((R.filter succs.contains).map (·, false)).length ≤ R.length := by
    rw [List.length_map]; exact List.length_filter_le _ _
  omega

/-- **The search from several roots.** It lists each key reachable from a root once, and
nothing else. -/
theorem reversePostorderFrom_nodup_mem (R : List String) :
    (reversePostorderFrom succs R).Nodup ∧
    ∀ x, x ∈ reversePostorderFrom succs R ↔
      succs.contains x = true ∧ ∃ r ∈ R, Reaches succs r x := by
  obtain ⟨vis, h⟩ := reversePostorderFrom_kinv (succs := succs) R
  have hvis : ∀ x, vis.contains x = true ↔ x ∈ reversePostorderFrom succs R := fun x => by
    rw [h.visited_iff]; simp
  refine ⟨by simpa [markers] using h.nodup, fun x => ⟨h.rpo_ok x, fun ⟨hx, r, hr, hrx⟩ => ?_⟩⟩
  have hrk : succs.contains r = true := hrx.eq_or_key.elim (fun e => e ▸ hx) id
  have hr0 : vis.contains r = true := (h.roots r hr hrk).resolve_right (by simp)
  obtain ⟨ls, wk⟩ := hrx
  suffices ∀ {y ls}, Walk (Edge succs) r y ls → succs.contains y = true →
      vis.contains y = true from (hvis x).mp (this wk hx)
  intro y ls wk
  induction wk with
  | refl => intro _; exact hr0
  | @step u v _ _ he ih =>
    intro hv
    exact (h.closed (ih (contains_of_edge he)) he hv).resolve_right (by simp)

/-- **The finishing order of components** (the lemma behind Kosaraju's algorithm). In the
search from the roots `R`, if `w` reaches `r`, both listed, and `r` does not reach `w`, then some
node of `w`'s component comes before `r`. -/
theorem reversePostorderFrom_order (R : List String) {r w : String}
    (hr : r ∈ reversePostorderFrom succs R) (hw : w ∈ reversePostorderFrom succs R)
    (hwr : Reaches succs w r) (hrw : ¬ Reaches succs r w) :
    ∃ x ∈ reversePostorderFrom succs R, Reaches succs x w ∧ Reaches succs w x ∧
      (reversePostorderFrom succs R).idxOf x < (reversePostorderFrom succs R).idxOf r := by
  obtain ⟨vis, h⟩ := reversePostorderFrom_kinv (succs := succs) R
  obtain ⟨x, hxw, hwx, hx⟩ := h.order r hr w hwr hrw
  have hmem := (reversePostorderFrom_nodup_mem (succs := succs) R).2
  have hxL : x ∈ reversePostorderFrom succs R := by
    obtain ⟨hwk, r', hr', hr'w⟩ := (hmem w).mp hw
    refine (hmem x).mpr ⟨?_, r', hr', hr'w.trans hwx⟩
    rcases hxw.eq_or_key with rfl | h1
    · exact hwk
    · exact h1
  rcases hx with hx | ⟨-, hlt⟩
  · exact absurd hxL hx
  · exact ⟨x, hxL, hxw, hwx, hlt⟩

end krun

/-! ## The reversed edges -/

section preds
variable {succs : Std.HashMap String (List String)}

/-- Folding the insertions of one node `l` over the targets `ts`: `p` is in `u`'s list
exactly when it was before, or `p` is `l` and `u` is a target. -/
private theorem push_targets_mem (l p u : String) : ∀ (ts : List String)
    (m : Std.HashMap String (List String)),
    p ∈ (ts.foldl (fun m s => m.insert s (l :: m.getD s [])) m).getD u [] ↔
      p ∈ m.getD u [] ∨ (l = p ∧ u ∈ ts) := by
  intro ts
  induction ts with
  | nil => intro m; simp
  | cons t ts ih =>
    intro m
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases htu : t = u
    · subst htu
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, true_or, and_true]
      constructor
      · rintro ((rfl | h) | ⟨rfl, -⟩) <;> simp_all
      · rintro (h | ⟨rfl, -⟩) <;> simp_all
    · have : (t == u) = false := by simpa using htu
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact .inl h
        · exact .inr ⟨rfl, .inr h⟩
      · rintro (h | ⟨rfl, h | h⟩)
        · exact .inl h
        · exact absurd h.symm htu
        · exact .inr ⟨rfl, h⟩

/-- `Kosaraju.predsOf succs L` lists, for each node, its predecessors in `L`. -/
theorem mem_predsOf (L : List String) (p u : String) :
    p ∈ (Kosaraju.predsOf succs L).getD u [] ↔ p ∈ L ∧ Edge succs p u := by
  unfold Kosaraju.predsOf
  suffices ∀ (L : List String) (m : Std.HashMap String (List String)),
      p ∈ (L.foldl (fun preds l => (succs.getD l []).foldl
        (fun preds s => preds.insert s (l :: preds.getD s [])) preds) m).getD u [] ↔
        p ∈ m.getD u [] ∨ (p ∈ L ∧ Edge succs p u) by
    rw [this]; simp
  intro L
  induction L with
  | nil => intro m; simp
  | cons l L ih =>
    intro m
    rw [List.foldl_cons, ih, push_targets_mem]
    unfold Edge
    constructor
    · rintro ((h | ⟨rfl, h⟩) | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨List.mem_cons_self, h⟩
      · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact .inl (.inr ⟨rfl, h2⟩)
        · exact .inr ⟨h1, h2⟩

end preds

/-! ## Pushing predecessors -/

section push

/-- A list without repeats whose members all lie in another list is no longer than it. -/
private theorem length_le_of_nodup_subset {l₁ l₂ : List String} (h : l₁.Nodup)
    (hs : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length :=
  List.Nodup.length_le_of_subset h fun _ hx => hs _ hx

/-- Folding `pushStep` over `p :: ps` skips `p` if it is assigned, and otherwise assigns it and
pushes it on the work list, then folds over `ps`. -/
private theorem pushStep_foldl_cons (p : String) (ps work : List String)
    (assigned : Std.HashSet String) :
    (p :: ps).foldl Kosaraju.pushStep (assigned, work) =
      if assigned.contains p then ps.foldl Kosaraju.pushStep (assigned, work)
      else ps.foldl Kosaraju.pushStep (assigned.insert p, p :: work) := by
  rw [List.foldl_cons]
  cases h : assigned.contains p <;> simp [Kosaraju.pushStep, h]

/-- Pushing the predecessors `ps`: the new work items are the unassigned ones, and they become
assigned. -/
theorem pushStep_foldl_spec : ∀ (ps work : List String) (assigned : Std.HashSet String),
    ∃ new, (ps.foldl Kosaraju.pushStep (assigned, work)).2 = new ++ work ∧ new.Nodup ∧
      (∀ x, x ∈ new ↔ x ∈ ps ∧ assigned.contains x = false) ∧
      ∀ x, (ps.foldl Kosaraju.pushStep (assigned, work)).1.contains x = true ↔
        assigned.contains x = true ∨ x ∈ ps := by
  intro ps
  induction ps with
  | nil =>
    intro work assigned
    exact ⟨[], rfl, List.nodup_nil, by simp, fun x => by simp⟩
  | cons p ps ih =>
    intro work assigned
    rw [pushStep_foldl_cons]
    cases hp : assigned.contains p with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨new, e, hnd, hnew, hasg⟩ := ih work assigned
      refine ⟨new, e, hnd, fun x => ?_, fun x => ?_⟩
      · rw [hnew, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · rw [hp] at h2; cases h2
          · exact ⟨h1, h2⟩
      · rw [hasg, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | rfl | h)
          · exact .inl h
          · exact .inl hp
          · exact .inr h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨new, e, hnd, hnew, hasg⟩ := ih (p :: work) (assigned.insert p)
      have hins : ∀ x, (assigned.insert p).contains x = true ↔
          p = x ∨ assigned.contains x = true := by
        intro x; rw [Std.HashSet.contains_insert]; simp
      have hpn : p ∉ new := fun h => by
        have := ((hnew p).mp h).2
        rw [Std.HashSet.contains_insert] at this; simp at this
      refine ⟨new ++ [p], by rw [e]; simp, ?_, fun x => ?_, fun x => ?_⟩
      · refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun a ha b hb e => ?_⟩
        rw [List.mem_singleton.mp hb] at e; exact hpn (e ▸ ha)
      · rw [List.mem_append, hnew, List.mem_singleton, List.mem_cons]
        have hx : (assigned.insert p).contains x = false ↔ p ≠ x ∧ assigned.contains x = false := by
          rw [Std.HashSet.contains_insert]; simp
        rw [hx]
        constructor
        · rintro (⟨h1, h2, h3⟩ | rfl)
          · exact ⟨.inr h1, h3⟩
          · exact ⟨.inl rfl, hp⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact .inr rfl
          · by_cases hpx : p = x
            · subst hpx; exact .inr rfl
            · exact .inl ⟨h1, hpx, h2⟩
      · rw [hasg, hins, List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          · exact .inr (.inl rfl)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | rfl | h)
          · exact .inl (.inr h)
          · exact .inl (.inl rfl)
          · exact .inr h

end push

/-! ## The flood -/

section flood
variable {succs : Std.HashMap String (List String)}

variable (succs) in
/-- A walk from `x` to `r` through nodes of `L` outside `A`. -/
@[expose] def AvoidReach (L : List String) (A : Std.HashSet String) (x r : String) : Prop :=
  ∃ ls, Walk (Edge succs) x r ls ∧ ∀ z ∈ ls, z ∈ L ∧ A.contains z = false

variable (succs) in
/-- What holds during the flood from `r` with the nodes `A₀` already assigned. -/
structure FloodInv (preds : Std.HashMap String (List String)) (L : List String)
    (A₀ : Std.HashSet String) (r : String) (work : List String) (assigned : Std.HashSet String)
    (comp : List String) : Prop where
  asg : ∀ x, assigned.contains x = true ↔ A₀.contains x = true ∨ x ∈ comp ∨ x ∈ work
  nodup : (comp ++ work).Nodup
  sound : ∀ x ∈ comp ++ work, x ∈ L ∧ AvoidReach succs L A₀ x r
  closed : ∀ u ∈ comp, ∀ p ∈ preds.getD u [], assigned.contains p = true
  root : r ∈ comp ++ work

variable {preds : Std.HashMap String (List String)} {L : List String}
  {A₀ : Std.HashSet String} {r : String}

/-- One step of the flood keeps its invariant. -/
private theorem FloodInv.step (hpreds : ∀ p u, p ∈ preds.getD u [] ↔ p ∈ L ∧ Edge succs p u)
    {u : String} {rest : List String} {assigned : Std.HashSet String} {comp : List String}
    (h : FloodInv succs preds L A₀ r (u :: rest) assigned comp) :
    FloodInv succs preds L A₀ r ((preds.getD u []).foldl Kosaraju.pushStep (assigned, rest)).2
      ((preds.getD u []).foldl Kosaraju.pushStep (assigned, rest)).1 (u :: comp) := by
  obtain ⟨new, e, hnd, hnew, hasg⟩ := pushStep_foldl_spec (preds.getD u []) rest assigned
  generalize (preds.getD u []).foldl Kosaraju.pushStep (assigned, rest) = st at e hasg ⊢
  obtain ⟨a', w'⟩ := st
  simp only at e hasg ⊢
  subst e
  have hold : ∀ x, x ∈ comp ++ u :: rest → assigned.contains x = true := fun x hx =>
    (h.asg x).mpr (.inr (List.mem_append.mp hx))
  have hnew_out : ∀ x ∈ new, x ∉ comp ++ u :: rest := fun x hx hx' => by
    have := ((hnew x).mp hx).2
    rw [hold x hx'] at this; cases this
  refine ⟨fun x => ?_, ?_, fun x hx => ?_, fun v hv p hp => ?_, ?_⟩
  · rw [hasg, h.asg]
    simp only [List.mem_cons, List.mem_append]
    constructor
    · rintro ((h1 | h1 | h1 | h1) | h1)
      · exact .inl h1
      · exact .inr (.inl (.inr h1))
      · exact .inr (.inl (.inl h1))
      · exact .inr (.inr (.inr h1))
      · by_cases hx : assigned.contains x = true
        · rcases (h.asg x).mp hx with h2 | h2 | h2
          · exact .inl h2
          · exact .inr (.inl (.inr h2))
          · rcases List.mem_cons.mp h2 with h3 | h3
            · exact .inr (.inl (.inl h3))
            · exact .inr (.inr (.inr h3))
        · exact .inr (.inr (.inl ((hnew x).mpr ⟨h1, by simpa using hx⟩)))
    · rintro (h1 | (h1 | h1) | (h1 | h1))
      · exact .inl (.inl h1)
      · exact .inl (.inr (.inr (.inl h1)))
      · exact .inl (.inr (.inl h1))
      · exact .inr ((hnew x).mp h1).1
      · exact .inl (.inr (.inr (.inr h1)))
  · have hperm : List.Perm ((u :: comp) ++ (new ++ rest)) (new ++ (comp ++ u :: rest)) :=
      List.perm_iff_count.mpr fun a => by
        simp only [List.count_append, List.count_cons]; omega
    rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨hnd, h.nodup, fun a ha b hb e => hnew_out a ha (e ▸ hb)⟩
  · simp only [List.mem_append, List.mem_cons] at hx
    have hu := h.sound u (by simp)
    rcases hx with (rfl | hx) | (hx | hx)
    · exact hu
    · exact h.sound x (by simp [hx])
    · obtain ⟨hxp, hxa⟩ := (hnew x).mp hx
      obtain ⟨hxL, hxu⟩ := (hpreds x u).mp hxp
      have hx0 : A₀.contains x = false := by
        cases e : A₀.contains x
        · rfl
        · have := (h.asg x).mpr (.inl e); rw [hxa] at this; cases this
      obtain ⟨ls, wk, hls⟩ := hu.2
      refine ⟨hxL, ls ++ [x], wk.cons_start hxu, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hz | hz
      · exact hls z hz
      · rw [List.mem_singleton.mp hz]; exact ⟨hxL, hx0⟩
    · exact h.sound x (by simp [hx])
  · rw [hasg]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inr hp
    · exact .inl (h.closed v hv p hp)
  · have := h.root
    simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h1 | rfl | h1
    · exact .inl (.inr h1)
    · exact .inl (.inl rfl)
    · exact .inr (.inr h1)

/-- With enough fuel, the flood empties its work list, keeping the invariant. -/
theorem flood_spec (hpreds : ∀ p u, p ∈ preds.getD u [] ↔ p ∈ L ∧ Edge succs p u) :
    ∀ (fuel : Nat) (work : List String) (assigned : Std.HashSet String)
      (comp : List String), FloodInv succs preds L A₀ r work assigned comp →
      L.length + 1 ≤ comp.length + fuel →
      FloodInv succs preds L A₀ r [] (Kosaraju.floodGo preds fuel (assigned, comp, work)).1
        (Kosaraju.floodGo preds fuel (assigned, comp, work)).2.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro work assigned comp h hle
    exfalso
    have hcomp : comp.length ≤ L.length := length_le_of_nodup_subset
      (List.nodup_append.mp h.nodup).1 fun x hx => (h.sound x (List.mem_append_left _ hx)).1
    omega
  | succ fuel ih =>
    intro work assigned comp h hle
    match work, h with
    | [], h => exact h
    | u :: rest, h =>
      simp only [Kosaraju.floodGo]
      exact ih _ _ _ (h.step hpreds) (by simp only [List.length_cons]; omega)

/-- The flood's first state, from an unassigned node `r` of `L`. -/
theorem floodInv_init (hr : r ∈ L) (hr0 : A₀.contains r = false) :
    FloodInv succs preds L A₀ r [r] (A₀.insert r) [] := by
  refine ⟨fun x => ?_, by simp, fun x hx => ?_, fun u hu => (nomatch hu), by simp⟩
  · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
    simp only [List.not_mem_nil, List.mem_singleton, false_or]
    rw [eq_comm (a := r)]; exact or_comm
  · simp only [List.nil_append, List.mem_singleton] at hx
    subst hx
    exact ⟨hr, [x], .refl x, fun z hz => by rw [List.mem_singleton.mp hz]; exact ⟨hr, hr0⟩⟩

/-- **The flood.** At the end, the component lists, without repeats, exactly the nodes of `L`
with a walk to `r` through nodes of `L` outside `A₀`, and these become assigned. -/
theorem FloodInv.final (hpreds : ∀ p u, p ∈ preds.getD u [] ↔ p ∈ L ∧ Edge succs p u)
    {assigned : Std.HashSet String} {comp : List String}
    (h : FloodInv succs preds L A₀ r [] assigned comp) :
    comp.Nodup ∧ (∀ x, x ∈ comp ↔ x ∈ L ∧ AvoidReach succs L A₀ x r) ∧
      ∀ x, assigned.contains x = true ↔ A₀.contains x = true ∨ x ∈ comp := by
  refine ⟨by simpa using h.nodup, fun x => ⟨fun hx => h.sound x (by simp [hx]), ?_⟩,
    fun x => by rw [h.asg]; simp⟩
  rintro ⟨-, ls, wk, hls⟩
  suffices ∀ {y ls}, Walk (Edge succs) x y ls → (∀ z ∈ ls, z ∈ L ∧ A₀.contains z = false) →
      y ∈ comp → x ∈ comp from this wk hls (by simpa using h.root)
  intro y ls wk
  induction wk with
  | refl => intro _ hy; exact hy
  | @step u v ls hw he ih =>
    intro hls hv
    have hu := hls u (List.mem_cons_of_mem _ (by obtain ⟨_, h⟩ := hw.head; simp [h]))
    have hua := h.closed v hv u ((hpreds u v).mpr ⟨hu.1, he⟩)
    rcases (h.asg u).mp hua with h1 | h1 | h1
    · rw [hu.2] at h1; cases h1
    · exact ih (fun z hz => hls z (List.mem_cons_of_mem _ hz)) h1
    · cases h1

end flood

/-! ## Cycles, and marking a component -/

/-- `v` lies on a cycle: an edge leaves `v` and a walk leads back. -/
@[expose] def OnCycle (succs : Std.HashMap String (List String)) (v : String) : Prop :=
  ∃ s, Edge succs v s ∧ Reaches succs s v

section mark
variable {succs : Std.HashMap String (List String)}

/-- A node lies on a cycle exactly when it has a self-loop or shares its component with
another node. -/
private theorem onCycle_iff {v : String} : OnCycle succs v ↔
    Edge succs v v ∨ ∃ u, u ≠ v ∧ Reaches succs v u ∧ Reaches succs u v := by
  constructor
  · rintro ⟨s, he, hr⟩
    by_cases hsv : s = v
    · subst hsv; exact .inl he
    · exact .inr ⟨s, hsv, .of_edge he, hr⟩
  · rintro (h | ⟨u, hne, hvu, huv⟩)
    · exact ⟨v, h, .refl v⟩
    · obtain ⟨s, he, hsu⟩ := hvu.first_edge (Ne.symm hne)
      exact ⟨s, he, hsu.trans huv⟩

/-- Marking the component `comp` (the fold of `Kosaraju.markStep` over it) adds the nodes of
`comp` that have a self-loop, or all of them if `comp` has at least two nodes. -/
theorem mark_spec (comp : List String) (onCyc : Std.HashSet String) (x : String) :
    (comp.foldl (Kosaraju.markStep succs comp) onCyc).contains x = true ↔
      onCyc.contains x = true ∨ (x ∈ comp ∧ (2 ≤ comp.length ∨ Edge succs x x)) := by
  have hstep : Kosaraju.markStep succs comp = fun onCyc u =>
      if (decide (2 ≤ comp.length) || (succs.getD u []).contains u) = true then onCyc.insert u
      else onCyc := by
    funext onCyc u
    unfold Kosaraju.markStep
    rcases comp with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp
  have hmulti : decide (2 ≤ comp.length) = true ↔ 2 ≤ comp.length := decide_eq_true_iff
  rw [hstep]
  generalize decide (2 ≤ comp.length) = multi at hmulti
  suffices ∀ (cs : List String) (acc : Std.HashSet String),
      (cs.foldl (fun onCyc u =>
        if (multi || (succs.getD u []).contains u) = true then onCyc.insert u else onCyc)
          acc).contains x = true ↔
        acc.contains x = true ∨ (x ∈ cs ∧ (multi = true ∨ Edge succs x x)) by
    rw [this, hmulti]
  intro cs
  induction cs with
  | nil => intro acc; simp
  | cons c cs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    have hedge : (succs.getD c []).contains c = true ↔ Edge succs c c := by
      unfold Edge; exact List.contains_iff_mem
    split
    · rename_i hc
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
      rw [Bool.or_eq_true, hedge] at hc
      constructor
      · rintro ((rfl | h) | ⟨h1, h2⟩)
        · exact .inr ⟨List.mem_cons_self, hc⟩
        · exact .inl h
        · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl (.inr h)
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact .inl (.inl rfl)
          · exact .inr ⟨h1, h2⟩
    · rename_i hc
      rw [Bool.or_eq_true, hedge] at hc
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl h
        · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl h
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact absurd h2 hc
          · exact .inr ⟨h1, h2⟩

end mark

/-! ## The outer loop -/

section outer
variable {succs : Std.HashMap String (List String)}

variable (succs) in
/-- After the prefix `P` of the order `L`: a node is assigned exactly when it is in `L` and in
the component of a node of `P`; it is marked exactly when it is assigned and on a cycle. -/
structure OuterInv (L P : List String) (st : Std.HashSet String × Std.HashSet String) : Prop where
  asg : ∀ x, st.1.contains x = true ↔
    x ∈ L ∧ ∃ y ∈ P, Reaches succs x y ∧ Reaches succs y x
  cyc : ∀ x, st.2.contains x = true ↔ st.1.contains x = true ∧ OnCycle succs x

/-- A list that holds two distinct nodes has at least two members. -/
private theorem two_le_length {l : List String} {x u : String} (hx : x ∈ l) (hu : u ∈ l)
    (hne : u ≠ x) : 2 ≤ l.length :=
  length_le_of_nodup_subset (l₁ := [u, x]) (by simp [hne]) (by simp [hx, hu])

/-- A list without repeats and with at least two members holds a member other than `x`. -/
private theorem exists_ne_of_two_le {l : List String} (hnd : l.Nodup) (x : String)
    (h2 : 2 ≤ l.length) : ∃ u ∈ l, u ≠ x := by
  refine Classical.byContradiction fun hno => ?_
  have hsub : ∀ u ∈ l, u ∈ [x] := fun u hu =>
    List.mem_singleton.mpr (Classical.byContradiction fun h => hno ⟨u, hu, h⟩)
  have := length_le_of_nodup_subset hnd hsub
  simp at this; omega

/-- In a list without repeats `L = P ++ r :: rest`, a node before `r` lies in `P`. -/
private theorem mem_prefix_of_idx {P rest L : List String} {r y : String}
    (hsplit : L = P ++ r :: rest) (hnd : L.Nodup) (hlt : L.idxOf y < L.idxOf r) : y ∈ P := by
  refine Classical.byContradiction fun hy => ?_
  have hr : r ∉ P := fun h => by
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 r h r List.mem_cons_self rfl
  rw [hsplit, List.idxOf_append, List.idxOf_append] at hlt
  simp only [hy, hr, ↓reduceIte, List.idxOf_cons_self] at hlt
  omega

/-- **One step of the outer loop.** Processing the next node `r` of the order keeps the
invariant: if `r` is unassigned, the flood from `r` returns exactly `r`'s component. -/
theorem OuterInv.step {preds : Std.HashMap String (List String)} {L P rest : List String}
    {r : String} {fuel : Nat} {st : Std.HashSet String × Std.HashSet String}
    (hnd : L.Nodup)
    (hcl : ∀ x ∈ L, ∀ y, Reaches succs x y → Reaches succs y x → y ∈ L)
    (hord : ∀ r ∈ L, ∀ w ∈ L, Reaches succs w r → ¬ Reaches succs r w →
      ∃ x ∈ L, Reaches succs x w ∧ Reaches succs w x ∧ L.idxOf x < L.idxOf r)
    (hpreds : ∀ p u, p ∈ preds.getD u [] ↔ p ∈ L ∧ Edge succs p u)
    (hfuel : L.length + 1 ≤ fuel) (hsplit : L = P ++ r :: rest)
    (h : OuterInv succs L P st) :
    OuterInv succs L (P ++ [r]) (Kosaraju.rootStep succs preds fuel st r) := by
  have hrL : r ∈ L := by rw [hsplit]; simp
  unfold Kosaraju.rootStep
  split
  · -- `r` is assigned: nothing changes, and `r` adds no new component.
    rename_i hr
    obtain ⟨-, y, hy, hry, hyr⟩ := (h.asg r).mp hr
    refine ⟨fun x => ?_, h.cyc⟩
    rw [h.asg]
    constructor
    · rintro ⟨hx, y', hy', h1, h2⟩; exact ⟨hx, y', List.mem_append_left _ hy', h1, h2⟩
    · rintro ⟨hx, y', hy', h1, h2⟩
      rcases List.mem_append.mp hy' with hy' | hy'
      · exact ⟨hx, y', hy', h1, h2⟩
      · rw [List.mem_singleton.mp hy'] at h1 h2
        exact ⟨hx, y, hy, h1.trans hry, hyr.trans h2⟩
  · rename_i hr
    have hr0 : st.1.contains r = false := by simpa using hr
    have hfl := flood_spec hpreds fuel [r] (st.1.insert r) []
      (floodInv_init (preds := preds) hrL hr0) (by simpa using hfuel)
    generalize Kosaraju.floodGo preds fuel (st.1.insert r, [], [r]) = res at hfl ⊢
    obtain ⟨assigned, comp, w⟩ := res
    obtain ⟨hcnd, hcomp, hasg⟩ := hfl.final hpreds
    simp only at hcomp hasg ⊢
    -- The flood returns exactly `r`'s component.
    have hscc : ∀ x, x ∈ comp ↔ x ∈ L ∧ Reaches succs x r ∧ Reaches succs r x := by
      intro x
      rw [hcomp]
      constructor
      · rintro ⟨hx, hav⟩
        obtain ⟨ls, wk, hls⟩ := hav
        refine ⟨hx, ⟨ls, wk⟩, Classical.byContradiction fun hrx => ?_⟩
        obtain ⟨y, hyL, hyx, hxy, hlt⟩ := hord r hrL x hx ⟨ls, wk⟩ hrx
        have hyP := mem_prefix_of_idx hsplit hnd hlt
        have hxa := (h.asg x).mpr ⟨hx, y, hyP, hxy, hyx⟩
        rw [(hls x (Walk.start_mem wk)).2] at hxa; cases hxa
      · rintro ⟨hx, hxr, hrx⟩
        obtain ⟨ls, wk⟩ := hxr
        refine ⟨hx, ls, wk, fun z hz => ?_⟩
        obtain ⟨hxz, hzr⟩ := wk.mem_reaches hz
        have hrz : Reaches succs r z := hrx.trans hxz
        refine ⟨hcl r hrL z hrz hzr, ?_⟩
        cases hza : st.1.contains z
        · rfl
        · obtain ⟨-, y, hy, hzy, hyz⟩ := (h.asg z).mp hza
          have := (h.asg r).mpr ⟨hrL, y, hy, hrz.trans hzy, hyz.trans hzr⟩
          rw [hr0] at this; cases this
    have hasg' : ∀ x, assigned.contains x = true ↔
        x ∈ L ∧ ∃ y ∈ P ++ [r], Reaches succs x y ∧ Reaches succs y x := by
      intro x
      rw [hasg, h.asg, hscc]
      constructor
      · rintro (⟨hx, y, hy, h1, h2⟩ | ⟨hx, h1, h2⟩)
        · exact ⟨hx, y, List.mem_append_left _ hy, h1, h2⟩
        · exact ⟨hx, r, by simp, h1, h2⟩
      · rintro ⟨hx, y, hy, h1, h2⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact .inl ⟨hx, y, hy, h1, h2⟩
        · rw [List.mem_singleton.mp hy] at h1 h2
          exact .inr ⟨hx, h1, h2⟩
    refine ⟨hasg', fun x => ?_⟩
    rw [mark_spec, h.cyc, hasg]
    -- On `r`'s component, "two nodes or a self-loop" is "on a cycle".
    have hcyc : x ∈ comp → ((2 ≤ comp.length ∨ Edge succs x x) ↔ OnCycle succs x) := by
      intro hx
      obtain ⟨hxL, hxr, hrx⟩ := (hscc x).mp hx
      rw [onCycle_iff]
      constructor
      · rintro (h2 | h2)
        · obtain ⟨u, hu, hux⟩ := exists_ne_of_two_le hcnd x h2
          obtain ⟨-, hur, hru⟩ := (hscc u).mp hu
          exact .inr ⟨u, hux, hxr.trans hru, hur.trans hrx⟩
        · exact .inl h2
      · rintro (h2 | ⟨u, hux, hxu, hux'⟩)
        · exact .inr h2
        · have hu : u ∈ comp :=
            (hscc u).mpr ⟨hcl x hxL u hxu hux', hux'.trans hxr, hrx.trans hxu⟩
          exact .inl (two_le_length hx hu hux)
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨.inl h1, h2⟩
      · exact ⟨.inr h1, (hcyc h1).mp h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, (hcyc h1).mpr h2⟩

end outer

/-! ## The cycle analysis -/

section main
variable {succs : Std.HashMap String (List String)}

/-- A list of keys without repeats is no longer than `succMapSize`. -/
private theorem length_le_succMapSize {L : List String} (hnd : L.Nodup)
    (hk : ∀ x ∈ L, succs.contains x = true) : L.length ≤ succMapSize succs := by
  have h1 : L.length ≤ succs.keys.length := length_le_of_nodup_subset hnd fun x hx =>
    Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_contains.mpr (hk x hx))
  have h2 : succs.keys.length = succs.toList.length := by
    rw [Std.HashMap.length_keys, Std.HashMap.length_toList]
  have h3 : succs.toList.length ≤ unvisitedWeight succs {} := by
    unfold unvisitedWeight
    rw [List.filter_eq_self.mpr (by simp [Std.HashSet.contains_empty])]
    generalize succs.toList = l
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := weight_empty_le succs
  omega

/-- **`cycleLabelsWith` is correct**: it contains exactly the nodes that the
search from `labels` lists and that lie on a cycle. -/
theorem cycleLabelsWith_correct (labels : List String) (x : String) :
    (cycleLabelsWith succs labels).contains x = true ↔
      x ∈ reversePostorderFrom succs labels ∧ OnCycle succs x := by
  obtain ⟨hnd, hmem⟩ := reversePostorderFrom_nodup_mem (succs := succs) labels
  have hcl : ∀ x ∈ reversePostorderFrom succs labels, ∀ y, Reaches succs x y →
      Reaches succs y x → y ∈ reversePostorderFrom succs labels := by
    intro x hx y hxy hyx
    obtain ⟨hxk, r, hr, hrx⟩ := (hmem x).mp hx
    refine (hmem y).mpr ⟨?_, r, hr, hrx.trans hxy⟩
    rcases hyx.eq_or_key with rfl | h
    · exact hxk
    · exact h
  have hfuel : (reversePostorderFrom succs labels).length + 1 ≤
      labels.length + succMapSize succs + 1 := by
    have := length_le_succMapSize hnd fun x hx => ((hmem x).mp hx).1
    omega
  rw [Kosaraju.cycleLabelsWith_eq]
  generalize hL : reversePostorderFrom succs labels = L at hnd hmem hcl hfuel ⊢
  have hord : ∀ r ∈ L, ∀ w ∈ L, Reaches succs w r → ¬ Reaches succs r w →
      ∃ x ∈ L, Reaches succs x w ∧ Reaches succs w x ∧ L.idxOf x < L.idxOf r := by
    rw [← hL]; exact fun r hr w hw => reversePostorderFrom_order labels hr hw
  suffices ∀ (P rest : List String) (st : Std.HashSet String × Std.HashSet String),
      L = P ++ rest → OuterInv succs L P st →
      OuterInv succs L L (rest.foldl (Kosaraju.rootStep succs (Kosaraju.predsOf succs L)
        (labels.length + succMapSize succs + 1)) st) by
    have hfin := this [] L ({}, {}) rfl ⟨fun x => by simp, fun x => by simp⟩
    rw [hfin.cyc, hfin.asg]
    constructor
    · rintro ⟨⟨hx, -⟩, hc⟩; exact ⟨hx, hc⟩
    · rintro ⟨hx, hc⟩; exact ⟨⟨hx, x, hx, .refl x, .refl x⟩, hc⟩
  intro P rest
  induction rest generalizing P with
  | nil => intro st e h; rw [List.append_nil] at e; rw [List.foldl_nil]; exact e ▸ h
  | cons r rest ih =>
    intro st e h
    rw [List.foldl_cons]
    exact ih (P ++ [r]) _ (by rw [e]; simp)
      (h.step hnd hcl hord (mem_predsOf L) hfuel e)

/-- **`cycleLabelsWith` finds every cycle through a label** (`CycleLabelsComplete`). -/
theorem cycleLabelsComplete (succs : Std.HashMap String (List String)) (labels : List String) :
    CycleLabelsComplete succs labels := by
  intro l hl v he hr
  rw [cycleLabelsWith_correct]
  exact ⟨((reversePostorderFrom_nodup_mem labels).2 l).2
    ⟨contains_of_edge he, l, hl, Reaches.refl l⟩, v, he, hr⟩

/-- **`CycleLabelsCorrect` holds**: for every graph and labels, `cycleLabelsWith` lists every label
that lies on a cycle (an edge leaves it and a walk leads back). -/
theorem cycleLabelsCorrect_holds : CycleLabelsCorrect := cycleLabelsComplete

end main

end -- public section

end CFG
end Imperative
