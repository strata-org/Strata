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
them in on an acyclic graph, and what the cycle check computes.

Key definitions: `Acyclic` (no node reachable from the root lies on a cycle), `TopoInv` (`DFSInv`
with the order's topological facts), `predsOf`, `floodGo`, `rootStep` (the component pass).

Key theorems:
* `Reaches.refl`, `Reaches.tail`, `Reaches.trans`, `Reaches.head`, `Reaches.rec_tail`:
  reachability one edge at a time.
* `reversePostorderFrom_topo`: on an acyclic graph, the reverse postorder from a key lists every
  edge's source before its target.
* `cycleLabelsWith_eq`: `cycleLabelsWith` restated as a fold.
* `acyclic_of_cycleLabelsWith`: when `cycleLabelsWith` marks no node from the root, no node
  reachable from the root lies on a cycle. -/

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

/-- The reversed edges between the nodes of `rpo` that `cycleLabelsWith` builds. -/
@[expose] def predsOf (succs : Std.HashMap String (List String)) (rpo : List String) :
    Std.HashMap String (List String) :=
  rpo.foldl (fun m l => (succs.getD l []).foldl (fun m s => m.insert s (l :: m.getD s [])) m) ∅

/-- Pushing an unassigned reversed neighbour. -/
@[expose] def pushStep (st : Std.HashSet String × List String) (p : String) :
    Std.HashSet String × List String :=
  if (!st.1.contains p) = true then (st.1.insert p, p :: st.2) else (st.1, st.2)

/-- The flood of one component: assigned set, component so far, work list. -/
@[expose] def floodGo (preds : Std.HashMap String (List String)) :
    Nat → Std.HashSet String × List String × List String →
      Std.HashSet String × List String × List String
  | 0, st => st
  | _ + 1, (a, c, []) => (a, c, [])
  | n + 1, (a, c, u :: rest) =>
    let r := (preds.getD u []).foldl pushStep (a, rest)
    floodGo preds n (r.1, u :: c, r.2)

/-- Marking a component's node as on a cycle. -/
@[expose] def markStep (succs : Std.HashMap String (List String)) (comp : List String)
    (oc : Std.HashSet String) (u : String) : Std.HashSet String :=
  if ((match comp with | _ :: _ :: _ => true | _ => false) || (succs.getD u []).contains u) = true
  then oc.insert u else oc

/-- One root of the component pass. -/
@[expose] def rootStep (succs preds : Std.HashMap String (List String)) (fuel : Nat)
    (st : Std.HashSet String × Std.HashSet String) (root : String) :
    Std.HashSet String × Std.HashSet String :=
  if st.1.contains root = true then st
  else
    let f := floodGo preds fuel (st.1.insert root, [], [root])
    (f.1, f.2.1.foldl (markStep succs f.2.1) st.2)

/-- The flood loop of `cycleLabelsWith` over `n` indices is `floodGo` with fuel `n`. -/
private theorem floodLoop_eq (preds : Std.HashMap String (List String)) :
    ∀ (n a : Nat) (st : Std.HashSet String × List String × List String),
    ((forIn (List.range' a n) st
        fun (_ : Nat) (s : Std.HashSet String × List String × List String) =>
        match s.2.2 with
        | [] => pure (ForInStep.done (s.1, s.2.1, s.2.2))
        | u :: rest => do
          let r ← forIn (preds.getD u []) (s.1, rest)
            fun p (t : Std.HashSet String × List String) =>
            if (!t.1.contains p) = true then pure (ForInStep.yield (t.1.insert p, p :: t.2))
            else pure (ForInStep.yield (t.1, t.2))
          pure (ForInStep.yield (r.1, u :: s.2.1, r.2)) : Id _)) = floodGo preds n st
  | 0, _, _ => rfl
  | n + 1, a, (as, c, w) => by
    rw [List.range'_succ, List.forIn_cons]
    rcases w with _ | ⟨u, rest⟩
    · rfl
    · simp only [floodGo]
      rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ pushStep (fun p t => by
        simp only [pushStep]; split <;> rfl)]
      exact floodLoop_eq preds n (a + 1) _

/-- `cycleLabelsWith` is the left fold of `rootStep` over the reverse postorder from the labels,
    with the reversed edges `predsOf` and fuel the number of labels plus the size of the successor
    map plus one, starting with nothing assigned or marked. -/
theorem cycleLabelsWith_eq (succs : Std.HashMap String (List String)) (labels : List String) :
    cycleLabelsWith succs labels =
      ((reversePostorderFrom succs labels).foldl
        (rootStep succs (predsOf succs (reversePostorderFrom succs labels))
          (labels.length + succMapSize succs + 1)) (∅, ∅)).2 := by
  unfold cycleLabelsWith
  simp only [Id.run]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _
    (fun m l => (succs.getD l []).foldl (fun m s => m.insert s (l :: m.getD s [])) m)
    (fun l m => by
      rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (fun m s => m.insert s (l :: m.getD s []))
        (fun s m => by rfl)]
      rfl)]
  rw [pure_bind]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _
    (rootStep succs (predsOf succs (reversePostorderFrom succs labels))
      (labels.length + succMapSize succs + 1)) (fun root st => by
    simp only [rootStep]
    split
    · rfl
    · rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have hs : [:labels.length + succMapSize succs + 1].size
          = labels.length + succMapSize succs + 1 := by
        simp [Std.Legacy.Range.size]
      have h0 : [:labels.length + succMapSize succs + 1].start = 0 := rfl
      have h1 : [:labels.length + succMapSize succs + 1].step = 1 := rfl
      rw [hs, h0, h1]
      erw [floodLoop_eq]
      generalize hF : floodGo _ (labels.length + succMapSize succs + 1)
        (st.fst.insert root, [], [root]) = F
      change pure (ForInStep.yield (F.1, (forIn F.2.1 st.2 _ : Id _))) = _
      erw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (markStep succs F.2.1) (fun u oc => by
        simp only [markStep]
        exact (apply_ite (fun x => (pure (ForInStep.yield x) : Id _)) _ _ _).symm)]
      subst hF
      rfl)]
  rfl

/-- The fold that builds the reversed edges lists `l` as a reversed neighbour of `s` when `s`
    is a successor of a node `l` of the fold's list, or when the initial map already did. -/
private theorem predsOf_mem (succs : Std.HashMap String (List String)) :
    ∀ (rpo : List String) (m : Std.HashMap String (List String)) (l s : String),
      (l ∈ rpo ∧ s ∈ succs.getD l [] ∨ l ∈ m.getD s []) →
      l ∈ (rpo.foldl (fun m l => (succs.getD l []).foldl (fun m s => m.insert s (l :: m.getD s []))
        m) m).getD s []
  | [], m, l, s, h => by simpa using h
  | l' :: rpo, m, l, s, h => by
    rw [List.foldl_cons]
    refine predsOf_mem succs rpo _ l s ?_
    have inner : ∀ (L : List String) (m : Std.HashMap String (List String)),
        (l = l' ∧ s ∈ L ∨ l ∈ m.getD s []) →
        l ∈ (L.foldl (fun m s => m.insert s (l' :: m.getD s [])) m).getD s [] := by
      intro L
      induction L with
      | nil => intro m h; simpa using h
      | cons a L ih => exact fun m h => ih _ (by grind)
    grind

/-- The flood only adds to the component. -/
private theorem floodGo_comp (preds : Std.HashMap String (List String)) :
    ∀ (n : Nat) (st : Std.HashSet String × List String × List String),
      ∃ X, (floodGo preds n st).2.1 = X ++ st.2.1
  | 0, _ => ⟨[], rfl⟩
  | _ + 1, (_, _, []) => ⟨[], rfl⟩
  | n + 1, (a, c, u :: rest) => by
    obtain ⟨X, hX⟩ := floodGo_comp preds n (((preds.getD u []).foldl pushStep (a, rest)).1, u :: c,
      ((preds.getD u []).foldl pushStep (a, rest)).2)
    exact ⟨X ++ [u], by simp [floodGo, hX]⟩

/-- Pushing neighbours that are all assigned changes nothing. -/
private theorem pushStep_fold_none (a : Std.HashSet String) (w : List String) :
    ∀ (ps : List String), (∀ p ∈ ps, a.contains p = true) → ps.foldl pushStep (a, w) = (a, w)
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.foldl_cons]
    simp only [pushStep, h p (by simp), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact pushStep_fold_none a w ps fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Pushing neighbours of which one is unassigned leaves a non-empty work list. -/
private theorem pushStep_fold_some (a : Std.HashSet String) :
    ∀ (ps : List String) (w : List String), (∃ p ∈ ps, a.contains p = false) →
      (ps.foldl pushStep (a, w)).2 ≠ []
  | [], _, ⟨_, h, _⟩ => by simp at h
  | p :: ps, w, ⟨q, hq, hc⟩ => by
    rw [List.foldl_cons]
    by_cases hp : a.contains p = true
    · simp only [pushStep, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine pushStep_fold_some a ps w ⟨q, ?_, hc⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · simp [hc] at hp
      · exact hq
    · simp only [pushStep, hp, Bool.not_false, ↓reduceIte]
      have key : ∀ (ps : List String) (st : Std.HashSet String × List String), st.2 ≠ [] →
          (ps.foldl pushStep st).2 ≠ [] := by
        intro ps
        induction ps with
        | nil => exact fun _ h => h
        | cons x ps ih => exact fun st h => ih _ (by simp only [pushStep]; split <;> simp_all)
      exact key ps _ (by simp)

/-- **The flood from a root**: with fuel at least two, the component is the root alone and the
    assigned set the root added, or the component has at least two nodes. -/
private theorem floodGo_root (preds : Std.HashMap String (List String)) (a : Std.HashSet String)
    (root : String) (n : Nat) (hn : 2 ≤ n) :
    let f := floodGo preds n (a.insert root, [], [root])
    (f.2.1 = [root] ∧ f.1 = a.insert root ∧
      ∀ p ∈ preds.getD root [], (a.insert root).contains p = true) ∨ 2 ≤ f.2.1.length := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [floodGo]
  by_cases hall : ∀ p ∈ preds.getD root [], (a.insert root).contains p = true
  · rw [pushStep_fold_none _ _ _ hall]
    exact .inl ⟨rfl, rfl, hall⟩
  · refine .inr ?_
    have hex : ∃ p ∈ preds.getD root [], (a.insert root).contains p = false := by
      simpa using hall
    have hw := pushStep_fold_some _ _ [] hex
    generalize (preds.getD root []).foldl pushStep (a.insert root, []) = r at hw
    rcases r with ⟨a', _ | ⟨v, w'⟩⟩
    · exact absurd rfl hw
    · simp only [floodGo]
      obtain ⟨X, hX⟩ := floodGo_comp preds m (((preds.getD v []).foldl pushStep (a', w')).1,
        [v, root],
        ((preds.getD v []).foldl pushStep (a', w')).2)
      rw [hX]; simp

/-- Marking keeps the nodes already marked. -/
private theorem markStep_fold_mono (succs : Std.HashMap String (List String)) (comp : List String) :
    ∀ (L : List String) (oc : Std.HashSet String) (x : String), oc.contains x = true →
      (L.foldl (markStep succs comp) oc).contains x = true
  | [], _, _, h => h
  | u :: L, oc, x, h => by
    rw [List.foldl_cons]
    refine markStep_fold_mono succs comp L _ x ?_
    simp only [markStep]
    rw [apply_ite (fun s : Std.HashSet String => s.contains x)]
    simp [h]

/-- Marking over the nodes `L` marks each of them when the component `comp` has two nodes or
    more, or when the node has a self-loop. -/
theorem markStep_fold_mem (succs : Std.HashMap String (List String)) (comp : List String) :
    ∀ (L : List String) (oc : Std.HashSet String) (u : String), u ∈ L →
      ((match comp with | _ :: _ :: _ => true | _ => false)
        || (succs.getD u []).contains u) = true →
      (L.foldl (markStep succs comp) oc).contains u = true
  | [], _, _, h, _ => by simp at h
  | v :: L, oc, u, hu, hc => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hu with rfl | hu
    · refine markStep_fold_mono succs comp L _ u ?_
      simp only [markStep, hc, ↓reduceIte]; simp
    · exact markStep_fold_mem succs comp L _ u hu hc

/-- No element. -/
@[expose] def Empty (oc : Std.HashSet String) : Prop := ∀ x, oc.contains x = false

/-- The component pass keeps the nodes already marked. -/
private theorem rootStep_persist (succs preds : Std.HashMap String (List String)) (fuel : Nat) :
    ∀ (L : List String) (st : Std.HashSet String × Std.HashSet String) (x : String),
      st.2.contains x = true → (L.foldl (rootStep succs preds fuel) st).2.contains x = true
  | [], _, _, h => h
  | r' :: L, st, x, h => by
    rw [List.foldl_cons]
    refine rootStep_persist succs preds fuel L _ x ?_
    simp only [rootStep]
    split
    · exact h
    · exact markStep_fold_mono succs _ _ _ x h

/-- **The component pass with no node marked assigns exactly the roots processed**: over the
    roots `L` (none assigned before, no repeat), if no node ends marked, every root's flood
    assigned nothing else, and the roots processed are the assigned nodes. -/
private theorem rootStep_fold (succs preds : Std.HashMap String (List String)) (fuel : Nat)
    (hf : 2 ≤ fuel) :
    ∀ (L : List String) (st : Std.HashSet String × Std.HashSet String) (D : List String),
      (∀ x, st.1.contains x = true ↔ x ∈ D) → (D ++ L).Nodup →
      Empty (L.foldl (rootStep succs preds fuel) st).2 →
      Empty st.2 ∧ ∀ x, (L.foldl (rootStep succs preds fuel) st).1.contains x = true ↔ x ∈ D ++ L
  | [], st, D, hD, _, he => ⟨by simpa using he, by simpa using hD⟩
  | root :: L, st, D, hD, hnd, he => by
    rw [List.foldl_cons] at he ⊢
    have hroot : st.1.contains root = false := by
      cases h : st.1.contains root
      · rfl
      · exact absurd ((hD root).1 h)
          fun hr => (List.nodup_append.1 hnd).2.2 root hr root (by simp) rfl
    have hstep : rootStep succs preds fuel st root =
        ((floodGo preds fuel (st.1.insert root, [], [root])).1,
          (floodGo preds fuel (st.1.insert root, [], [root])).2.1.foldl
            (markStep succs (floodGo preds fuel (st.1.insert root, [], [root])).2.1) st.2) := by
      simp [rootStep, hroot]
    rcases floodGo_root preds st.1 root fuel hf with ⟨hc, ha, -⟩ | hlen
    · have hD' : ∀ x, (rootStep succs preds fuel st root).1.contains x = true
          ↔ x ∈ D ++ [root] := by
        intro x
        rw [hstep, ha, Std.HashSet.contains_insert, Bool.or_eq_true, hD, beq_iff_eq]
        simp [or_comm, eq_comm]
      obtain ⟨he1, he2⟩ := rootStep_fold succs preds fuel hf L _ (D ++ [root]) hD'
        (by simpa using hnd) he
      refine ⟨fun x => ?_, fun x => by simpa using he2 x⟩
      cases h : st.2.contains x
      · rfl
      · have hfact := he1 x; rw [hstep] at hfact
        rw [markStep_fold_mono succs _ _ _ x h] at hfact; cases hfact
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, u ∈ (floodGo preds fuel (st.1.insert root, [], [root])).2.1 := by
        generalize (floodGo preds fuel (st.1.insert root, [], [root])).2.1 = c at hlen
        rcases c with _ | ⟨u, c⟩
        · simp at hlen
        · exact ⟨u, by simp⟩
      have hm := markStep_fold_mem succs (floodGo preds fuel (st.1.insert root, [], [root])).2.1
        _ st.2 u hu
        (by
          generalize (floodGo preds fuel (st.1.insert root, [], [root])).2.1 = c at hlen ⊢
          rcases c with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp at hlen ⊢)
      have hfact := he u
      rw [rootStep_persist succs preds fuel L _ u (by rw [hstep]; exact hm)] at hfact
      cases hfact

/-- **`cycleLabelsWith` is sound**: when it marks no node from the root `r`, no node reachable
    from `r` lies on a cycle. -/
theorem acyclic_of_cycleLabelsWith {succs : Std.HashMap String (List String)} {r : String}
    (h : ∀ x, (cycleLabelsWith succs [r]).contains x = false) : Acyclic succs r := by
  intro x y hrx hxy hyx
  have hct : ∀ {z}, Reaches succs z x → succs.contains z = true := fun h2 =>
    (Reaches.head h2).elim (fun e => e ▸ contains_of_edge hxy) fun ⟨_, hc, _⟩ => contains_of_edge hc
  have hnd := reversePostorderFrom_nodup (hct hrx)
  have hmem := reversePostorderFrom_mem_iff (hct hrx)
  rw [cycleLabelsWith_eq] at h
  generalize hR : reversePostorderFrom succs [r] = rpo at hnd hmem h
  let OnC := fun z => Reaches succs y z ∧ Reaches succs z x
  have hkey : ∀ z, OnC z → z ∈ rpo := by
    intro z ⟨h1, h2⟩
    exact (hmem z).2 ⟨hct h2, hrx.trans ((Reaches.refl _).tail hxy) |>.trans h1⟩
  have hpred : ∀ z, OnC z → ∃ w, OnC w ∧ Edge succs w z := by
    intro z ⟨h1, h2⟩
    induction h1 using Reaches.rec_tail with
    | refl => exact ⟨x, ⟨hyx, .refl _⟩, hxy⟩
    | @tail w _ h1 he _ => exact ⟨w, ⟨h1, ((Reaches.refl _).tail he).trans h2⟩, he⟩
  have hfuel : 2 ≤ [r].length + succMapSize succs + 1 := by simp
  generalize [r].length + succMapSize succs + 1 = fuel at hfuel h
  generalize hpd : predsOf succs rpo = preds at h
  -- The final marks are empty, so are those after any prefix.
  have hfin : ∀ (P L : List String), P ++ L = rpo → ∀ u,
      (P.foldl (rootStep succs preds fuel) (∅, ∅)).2.contains u = false := by
    intro P L hPL u
    cases hc : (P.foldl (rootStep succs preds fuel) (∅, ∅)).2.contains u
    · rfl
    · have hfact := h u
      rw [← hPL, List.foldl_append, rootStep_persist succs preds fuel L _ u hc] at hfact
      cases hfact
  suffices hind : ∀ n z, OnC z → rpo.idxOf z = n → False from hind _ x ⟨hyx, .refl _⟩ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro z hz hzn
  obtain ⟨w, hw, hwz⟩ := hpred z hz
  obtain ⟨P, rest, hrpo⟩ := List.append_of_mem (hkey z hz)
  have hnd' := hrpo ▸ hnd
  have hzP : z ∉ P := fun hp => (List.nodup_append.1 hnd').2.2 z hp z (by simp) rfl
  have hzi : rpo.idxOf z = P.length := by rw [hrpo, List.idxOf_append]; simp [hzP]
  by_cases hwP : w ∈ P
  · refine ih (rpo.idxOf w) ?_ w hw rfl
    rw [← hzn, hzi, hrpo, List.idxOf_append, ite_eq_left hwP]
    exact List.idxOf_lt_length_of_mem hwP
  · have hP := rootStep_fold succs preds fuel hfuel P (∅, ∅) [] (fun x => by simp) (by
      simpa using (List.nodup_append.1 hnd').1) (fun u => hfin P (z :: rest) hrpo.symm u)
    obtain ⟨-, hA⟩ := hP
    have hz2 := hfin (P ++ [z]) rest (by simp [hrpo])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hz2
    generalize P.foldl (rootStep succs preds fuel) (∅, ∅) = stP at hA hz2
    have hzA : stP.1.contains z = false := by
      cases hc : stP.1.contains z
      · rfl
      · exact absurd ((hA z).1 hc) (by simpa using hzP)
    simp only [rootStep, hzA, Bool.false_eq_true, ↓reduceIte] at hz2
    generalize hF : floodGo preds fuel (stP.1.insert z, [], [z]) = F at hz2
    have hzc : z ∈ F.2.1 := by
      obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
      rw [← hF]
      simp only [floodGo]
      obtain ⟨X, hX⟩ := floodGo_comp preds m (
        ((preds.getD z []).foldl pushStep (stP.1.insert z, [])).1,
        [z], ((preds.getD z []).foldl pushStep (stP.1.insert z, [])).2)
      rw [hX]; simp
    by_cases hwz' : w = z
    · subst hwz'
      have hm := markStep_fold_mem succs F.2.1 F.2.1 stP.2 w hzc (by
        simp only [Bool.or_eq_true]; exact .inr (List.elem_iff.2 hwz))
      rw [hz2 w] at hm; cases hm
    · have hwpre : w ∈ preds.getD z [] := by
        rw [← hpd]
        exact predsOf_mem succs rpo ∅ w z (.inl ⟨hkey w hw, hwz⟩)
      have hwA : (stP.1.insert z).contains w = false := by
        rw [Std.HashSet.contains_insert]
        cases hc : stP.1.contains w
        · simp [Ne.symm hwz']
        · exact absurd ((hA w).1 hc) (by simpa using hwP)
      rcases floodGo_root preds stP.1 z fuel hfuel with ⟨-, -, hall⟩ | hlen
      · rw [hall w hwpre] at hwA; cases hwA
      · rw [hF] at hlen
        obtain ⟨u, hu⟩ : ∃ u, u ∈ F.2.1 := ⟨z, hzc⟩
        have hm := markStep_fold_mem succs F.2.1 F.2.1 stP.2 u hu (by
          generalize F.2.1 = c at hlen
          rcases c with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp at hlen ⊢)
        rw [hz2 u] at hm; cases hm

end
end Imperative.CFG.Kosaraju
