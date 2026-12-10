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
`x ∼ y` when `x` and `y` reach each other (they are in the same component).

## Main results

* `Walk.mem_reaches`: a node of a walk lies between its ends.
* `KInv.finish`: finishing a node keeps the invariant of the search from several roots.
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

end -- public section

end CFG
end Imperative
