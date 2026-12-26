/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.CFG
public import Strata.DL.Imperative.CFG
public import Strata.DL.Imperative.CFGProps
import Strata.Util.ExceptProps

/-! # The reverse postorder and the cycle check of a successor map

Two traversals of `Strata.DL.Imperative.CFG` over a successor map `succs`:
`reversePostorderFrom` (a depth-first search returning nodes in reverse postorder) and
`cycleLabelsWith` (Kosaraju's strongly connected components, marking the nodes that lie on a
cycle). `Strata.DL.Imperative.CFGProps` proves which nodes the reverse postorder lists, with the
search invariant `DFSInv` and the reachability `CFG.Reaches`; this file adds the order it lists
them in on an acyclic graph, and the cycle check as a fold, with facts about its pieces;
`Strata.DL.Imperative.CFGCyclesProps` proves what the cycle check computes.

Key definitions: `Acyclic` (no node reachable from the root lies on a cycle), `TopoInv` (`DFSInv`
with the order's topological facts).

Key theorems:
* `Reaches.refl`, `Reaches.tail`, `Reaches.trans`, `Reaches.head`, `Reaches.rec_tail`:
  reachability one edge at a time.
* `reversePostorderFrom_topo`: on an acyclic graph, the reverse postorder from a key lists every
  edge's source before its target.
* `cycleLabelsWith_eq`: `cycleLabelsWith` unfolded, as the fold of `Kosaraju.rootStep`.
* `Kosaraju.mem_predsOf`: the reversed edges `Kosaraju.predsOf succs L` list, for each node, its
  predecessors in `L`.
* `Kosaraju.pushStep_foldl_spec`: pushing the predecessors `ps` puts exactly the unassigned ones
  on the work list, once each, and assigns them. -/

namespace Imperative.CFG
public section

/-! ## Reachability -/

section reaches
variable {succs : Std.HashMap String (List String)}

/-- Every node reaches itself. -/
theorem Reaches.refl (a : String) : Reaches succs a a := ⟨_, .refl a⟩

/-- Reachability extends along an edge. -/
theorem Reaches.tail {a u v : String} (h : Reaches succs a u) (he : Edge succs u v) :
    Reaches succs a v :=
  let ⟨_, hw⟩ := h; ⟨_, .step hw he⟩

/-- Induction on reachability from `a`, one edge at a time. -/
@[elab_as_elim] theorem Reaches.rec_tail {a : String} {motive : ∀ b, Reaches succs a b → Prop}
    (refl : motive a (.refl a))
    (tail : ∀ {u v} (h : Reaches succs a u) (he : Edge succs u v), motive u h → motive v (h.tail he))
    {b : String} (h : Reaches succs a b) : motive b h := by
  obtain ⟨_, hw⟩ := h
  induction hw with
  | refl => exact refl
  | step hw he ih => exact tail ⟨_, hw⟩ he ih

/-- Reachability is transitive. -/
theorem Reaches.trans {a b c : String} (h1 : Reaches succs a b) (h2 : Reaches succs b c) :
    Reaches succs a c := by
  induction h2 using Reaches.rec_tail with
  | refl => exact h1
  | tail _ he ih => exact ih.tail he

/-- A node reachable from `a` is `a` itself or reachable from a successor of `a`. -/
theorem Reaches.head {a b : String} (h : Reaches succs a b) :
    a = b ∨ ∃ c, Edge succs a c ∧ Reaches succs c b := by
  induction h using Reaches.rec_tail with
  | refl => exact .inl rfl
  | tail _ he ih =>
    rcases ih with rfl | ⟨c, hc, hr⟩
    · exact .inr ⟨_, he, .refl _⟩
    · exact .inr ⟨c, hc, hr.tail he⟩

/-- The source of an edge is a key. -/
theorem contains_of_edge {u v : String} (h : Edge succs u v) : succs.contains u = true := by
  unfold Edge at h
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases hu : succs[u]? <;> simp_all

end reaches

/-- No node reachable from `r` lies on a cycle. -/
@[expose] def Acyclic (succs : Std.HashMap String (List String)) (r : String) : Prop :=
  ∀ x y, Reaches succs r x → Edge succs x y → ¬ Reaches succs y x

/-! ## The topological order of the search

`TopoInv` extends the invariant `DFSInv` of the search of `reversePostorderGo`
(`Strata.DL.Imperative.CFGProps`) with what the topological order needs: the key successors of an
active node above its marker are visited or pending above it, each entry is reachable from the
active nodes below it, and, on an acyclic graph, the result lists every edge's source before its
target. -/

/-- The invariant of the search of `reversePostorderGo` from the root `r`, with the order's
    topological property on an acyclic graph. -/
structure TopoInv (succs : Std.HashMap String (List String)) (r : String)
    (st : List (String × Bool)) (vis : Std.HashSet String) (rpo : List String) : Prop
    extends DFSInv succs r st vis rpo where
  /-- Every key successor of an active node is visited or pending above its marker. -/
  above : ∀ A u B, st = A ++ (u, true) :: B → ∀ s, Edge succs u s → succs.contains s = true →
    vis.contains s = true ∨ (s, false) ∈ A
  /-- Every entry is reachable from every active node below it. -/
  chain : ∀ A e B, st = A ++ e :: B → ∀ s, (s, true) ∈ B → Reaches succs s e.1
  /-- On an acyclic graph, every key successor of a finished node is finished, later. -/
  topo : Acyclic succs r → ∀ u ∈ rpo, ∀ s, Edge succs u s → succs.contains s = true →
    s ∈ rpo ∧ rpo.idxOf u < rpo.idxOf s

section steps
variable {succs : Std.HashMap String (List String)} {r : String}

/-- The invariant holds at the start of the search from a key `r`. -/
private theorem TopoInv.init (hr : succs.contains r = true) :
    TopoInv succs r [(r, false)] {} [] where
  toDFSInv := DFSInv.init hr
  above A u B hst := by rcases A with _ | ⟨a, A⟩ <;> simp at hst
  chain A e B hst s hs := by
    rcases A with _ | ⟨a, A⟩
    · simp only [List.nil_append, List.cons.injEq, List.nil_eq] at hst
      obtain ⟨-, rfl⟩ := hst
      simp at hs
    · simp at hst
  topo _ := by simp

/-- The finish markers of a stack topped by a finish entry start with its node. -/
private theorem markers_cons_true (u : String) (st : List (String × Bool)) :
    markers ((u, true) :: st) = u :: markers st := by simp [markers]

/-- Finishing the node whose marker is on top keeps the invariant. -/
private theorem TopoInv.finish {u : String} {rest : List (String × Bool)}
    {vis : Std.HashSet String} {rpo : List String}
    (h : TopoInv succs r ((u, true) :: rest) vis rpo) :
    TopoInv succs r rest vis (u :: rpo) where
  toDFSInv := h.toDFSInv.finish
  above A w B hst s he hs := (h.above ((u, true) :: A) w B (by simp [hst]) s he hs).imp_right
    fun h1 => by simpa using h1
  chain A e B hst s hs := h.chain ((u, true) :: A) e B (by simp [hst]) s hs
  topo hac x hx s he hs := by
    have hnd := h.nodup
    rw [markers_cons_true] at hnd
    have hu : u ∉ rpo := fun hu => (List.nodup_append.1 hnd).2.2 u hu u (by simp) rfl
    have htop : ∀ s, Edge succs u s → succs.contains s = true → s ∈ rpo := by
      intro s he hs
      rcases h.above [] u rest rfl s he hs with h1 | h1
      · rcases (h.visited_iff s).1 h1 with h2 | h2
        · exact h2
        · rcases List.mem_cons.1 h2 with h3 | h3
          · cases h3
            exact absurd (.refl u) (hac u u (h.stack_ok (u, true) List.mem_cons_self).2 he)
          · exact absurd (h.chain [] (u, true) rest rfl s h3)
              (hac u s (h.stack_ok (u, true) List.mem_cons_self).2 he)
      · simp at h1
    rcases List.mem_cons.1 hx with hxu | hx
    · subst hxu
      have hs' := htop s he hs
      refine ⟨List.mem_cons_of_mem _ hs', ?_⟩
      have hne : s ≠ x := fun e => hu (e ▸ hs')
      simp [List.idxOf_cons, Ne.symm hne]
    · obtain ⟨h1, h2⟩ := h.topo hac x hx s he hs
      have hxu : x ≠ u := fun e => hu (e ▸ hx)
      have hsu : s ≠ u := fun e => hu (e ▸ h1)
      refine ⟨List.mem_cons_of_mem _ h1, ?_⟩
      simp [List.idxOf_cons, Ne.symm hxu, Ne.symm hsu, h2]

/-- Skipping a visited pending node keeps the invariant. -/
private theorem TopoInv.skip {l : String} {rest : List (String × Bool)} {vis : Std.HashSet String}
    {rpo : List String} (h : TopoInv succs r ((l, false) :: rest) vis rpo)
    (hl : vis.contains l = true) : TopoInv succs r rest vis rpo where
  toDFSInv := h.toDFSInv.skip hl
  above A w B hst s he hs := (h.above ((l, false) :: A) w B (by simp [hst]) s he hs).elim .inl
    fun h1 => (List.mem_cons.1 h1).elim (fun h2 => by cases h2; exact .inl hl) .inr
  chain A e B hst s hs := h.chain ((l, false) :: A) e B (by simp [hst]) s hs
  topo := h.topo

/-- An entry of the stack built by pushing the pending visits `kids` onto `rest` is one of those
    visits or an entry of `rest`. -/
private theorem mem_kids_false {kids : List String} {rest : List (String × Bool)}
    {x : String} {b : Bool}
    (h : (x, b) ∈ kids.map (·, false) ++ rest) : (b = false ∧ x ∈ kids) ∨ (x, b) ∈ rest := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨y, hy, he⟩ := List.mem_map.1 h
    cases he; exact .inl ⟨rfl, hy⟩
  · exact .inr h

/-- Splitting a stack whose top part has no markers at a marker. -/
private theorem split_kids {kids : List String} {rest A B : List (String × Bool)} {u : String}
    (h : kids.map (·, false) ++ rest = A ++ (u, true) :: B) :
    ∃ A', A = kids.map (·, false) ++ A' ∧ rest = A' ++ (u, true) :: B := by
  induction kids generalizing A with
  | nil => exact ⟨A, by simp, by simpa using h⟩
  | cons k kids ih =>
    rcases A with _ | ⟨a, A⟩
    · simp at h
    · simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨A', rfl, h'⟩ := ih h
      exact ⟨A', by simp, h'⟩

/-- Splitting the stack built by pushing the pending visits `kids` and a finish entry of `l` onto
    `rest`, at an entry `e`: `e` is one of the pushed visits, with the rest of the pushed visits
    and the finish entry above `rest` below it, or `e` is the finish entry of `l` with `rest`
    below it, or `e` lies in `rest`. -/
private theorem split_any {kids : List String} {l : String} {rest A B : List (String × Bool)}
    {e : String × Bool} (h : kids.map (·, false) ++ (l, true) :: rest = A ++ e :: B) :
    (∃ k ∈ kids, e = (k, false) ∧ ∃ K2 : List String, B = K2.map (·, false) ++ (l, true) :: rest) ∨
    (e = (l, true) ∧ B = rest) ∨ (∃ A1, rest = A1 ++ e :: B) := by
  induction kids generalizing A with
  | nil =>
    rcases A with _ | ⟨a, A⟩
    · simp only [List.map_nil, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inl ⟨rfl, rfl⟩)
    · simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h
      exact .inr (.inr ⟨A, h.2⟩)
  | cons k kids ih =>
    rcases A with _ | ⟨a, A⟩
    · simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨k, by simp, rfl, kids, rfl⟩
    · simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨k', hk', he, K2, hB⟩ | h' | h'
      · exact .inl ⟨k', List.mem_cons_of_mem _ hk', he, K2, hB⟩
      · exact .inr (.inl h')
      · exact .inr (.inr h')

/-- Expanding an unvisited pending node keeps the invariant. -/
private theorem TopoInv.expand {l : String} {rest : List (String × Bool)} {vis : Std.HashSet String}
    {rpo : List String} (h : TopoInv succs r ((l, false) :: rest) vis rpo)
    (hl : vis.contains l = false) :
    TopoInv succs r ((dfsKids succs vis l).map (·, false) ++ (l, true) :: rest)
      (vis.insert l) rpo := by
  have hkid : ∀ k ∈ dfsKids succs vis l, Edge succs l k ∧ succs.contains k = true ∧
      (vis.insert l).contains k = false := by
    intro k hk'
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hk'
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
    exact ⟨h1, h2.1, h2.2⟩
  refine { toDFSInv := h.toDFSInv.expand hl, above := ?_, chain := ?_, topo := h.topo }
  all_goals generalize hk : dfsKids succs vis l = kids at hkid ⊢
  · have hnew : ∀ {s : String} {L : List (String × Bool)}, ¬ (vis.insert l).contains s = true →
        vis.contains s = true ∨ (s, false) ∈ (l, false) :: L → (s, false) ∈ L := fun hs' h1 =>
      h1.elim (fun h1 => absurd (by simp [h1]) hs')
        fun h1 => (List.mem_cons.1 h1).elim (fun h2 => by cases h2; exact absurd (by simp) hs') id
    intro A w B hst s he hs
    by_cases hs' : (vis.insert l).contains s = true
    · exact .inl hs'
    · have hs'' : (vis.insert l).contains s = false := by simpa using hs'
      obtain ⟨A', rfl, hrest⟩ := split_kids hst
      rcases A' with _ | ⟨a, A'⟩
      · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        refine .inr (List.mem_append_left _ (List.mem_map.2 ⟨s, ?_, rfl⟩))
        rw [← hk]; exact List.mem_filter.2 ⟨he, by simp [hs, hs'']⟩
      · simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, hrest⟩ := hrest
        exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _
          (hnew hs' (h.above ((l, false) :: A') w B (by simp [hrest]) s he hs))))
  · intro A e B hst s hs
    rcases split_any hst with ⟨k, hk', rfl, K2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨A1, hA1⟩
    · rcases mem_kids_false hs with ⟨h1, -⟩ | h1
      · cases h1
      · rcases List.mem_cons.1 h1 with h2 | h2
        · cases h2; exact (Reaches.refl _).tail (hkid k hk').1
        · exact (h.chain [] (l, false) rest rfl s h2).tail (hkid k hk').1
    · exact h.chain [] (l, false) _ rfl s hs
    · exact h.chain ((l, false) :: A1) e B (by simp [hA1]) s hs

/-- Every state the search reaches from a state meeting the invariant meets it too, so its
    result does. -/
private theorem TopoInv.go : ∀ (fuel : Nat) (st : List (String × Bool)) (vis : Std.HashSet String)
    (rpo : List String), TopoInv succs r st vis rpo →
    ∃ st' vis', TopoInv succs r st' vis' (reversePostorderGo succs fuel st vis rpo)
  | 0, st, vis, rpo, h => ⟨st, vis, by simpa [reversePostorderGo] using h⟩
  | _ + 1, [], vis, rpo, h => ⟨[], vis, by simpa [reversePostorderGo] using h⟩
  | fuel + 1, (u, true) :: rest, vis, rpo, h => by
    simp only [reversePostorderGo]
    exact TopoInv.go fuel rest vis _ h.finish
  | fuel + 1, (l, false) :: rest, vis, rpo, h => by
    simp only [reversePostorderGo]
    split
    · exact TopoInv.go fuel rest vis rpo (h.skip ‹_›)
    · exact TopoInv.go fuel _ _ rpo (h.expand (by simpa using ‹_›))

end steps

/-- **The reverse postorder of an acyclic graph from a key `r`** lists every edge's source before
    its target. -/
theorem reversePostorderFrom_topo {succs : Std.HashMap String (List String)} {r : String}
    (hr : succs.contains r = true) (hac : Acyclic succs r) :
    ∀ u ∈ reversePostorderFrom succs [r], ∀ s, Edge succs u s → succs.contains s = true →
      s ∈ reversePostorderFrom succs [r] ∧
      (reversePostorderFrom succs [r]).idxOf u < (reversePostorderFrom succs [r]).idxOf s := by
  unfold reversePostorderFrom
  simp only [List.filter_cons, hr, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil]
  obtain ⟨_, _, h⟩ := TopoInv.go _ _ _ _ (TopoInv.init hr)
  exact h.topo hac

end
end Imperative.CFG


namespace Imperative.CFG.Kosaraju
public section

/-- `cycleLabelsWith` unfolded: the left fold of `rootStep` over the reverse postorder from the
    labels, with the reversed edges `predsOf` and fuel the number of labels plus the size of the
    successor map plus one, starting with nothing assigned or marked. -/
theorem cycleLabelsWith_eq (succs : Std.HashMap String (List String)) (labels : List String) :
    cycleLabelsWith succs labels =
      ((reversePostorderFrom succs labels).foldl
        (rootStep succs (predsOf succs (reversePostorderFrom succs labels))
          (labels.length + succMapSize succs + 1)) (∅, ∅)).2 := by
  unfold cycleLabelsWith
  rfl

/-- `Kosaraju.predsOf succs L` lists, for each node, its predecessors in `L`. -/
theorem mem_predsOf {succs : Std.HashMap String (List String)} (L : List String) (p u : String) :
    p ∈ (predsOf succs L).getD u [] ↔ p ∈ L ∧ Edge succs p u := by
  unfold predsOf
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
    rw [List.foldl_cons, ih, CFG.targets_mem]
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

/-- Folding `pushStep` over `p :: ps` skips `p` if it is assigned, and otherwise assigns it and
pushes it on the work list, then folds over `ps`. -/
private theorem pushStep_foldl_cons (p : String) (ps work : List String)
    (assigned : Std.HashSet String) :
    (p :: ps).foldl pushStep (assigned, work) =
      if assigned.contains p then ps.foldl pushStep (assigned, work)
      else ps.foldl pushStep (assigned.insert p, p :: work) := by
  rw [List.foldl_cons]
  cases h : assigned.contains p <;> simp [pushStep, h]

/-- Pushing the predecessors `ps`: the new work items are the unassigned ones, and they become
assigned. -/
theorem pushStep_foldl_spec : ∀ (ps work : List String) (assigned : Std.HashSet String),
    ∃ new, (ps.foldl pushStep (assigned, work)).2 = new ++ work ∧ new.Nodup ∧
      (∀ x, x ∈ new ↔ x ∈ ps ∧ assigned.contains x = false) ∧
      ∀ x, (ps.foldl pushStep (assigned, work)).1.contains x = true ↔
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

end
end Imperative.CFG.Kosaraju
