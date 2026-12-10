/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFGProps
public import Strata.DL.Imperative.CFGDominators
public import Strata.Util.Relations
import all Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.CFGProps
import all Strata.DL.Imperative.CFGDominators
import Strata.Util.ListUtilsProps
import Strata.Util.RelationsProps
import Strata.Util.StateMProps
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-! # Reachability, successors, predecessors and back edges of a CFG

What the breadth-first search behind `reachableLabels`, the successor and predecessor maps and
`backEdges` compute, and walks that avoid a label.

## Main results

* `Walk.head_eq`, `Walk.reflTrans`, `Walk.reflTrans_avoid`, `Walk.extend_avoid`: a walk ends at
  the head of its list, its end is reached from its start, and it avoids every label it does not
  list.
* `Walk.of_reflTrans`: a walk extends along any path to a walk to the path's end.
* `succMap_getD_lookup`, `Edge.block`: in a CFG with distinct labels, the successors of a label are
  the targets of its block. `edge_iff_jump`, `Reaches.of_jumps`: so the successor map's edges are
  the graph's jumps (`Jump`), and a label reached along jumps is reached along the map.
* `of_mem_predMap`: the predecessor map lists only blocks jumping to a label (with
  `predMap_complete'`, exactly those).
* `reachableLabels_contains_of_reflTrans`, `reflTrans_of_reachableLabels_contains`: in a CFG with
  distinct labels, `reachableLabels` holds exactly the labels a walk from the entry reaches.
* `mem_backEdges`: the back edges `backEdges` finds run from a reachable block to a target
  dominating it.
* `CycleLabelsComplete`, `CycleLabelsCorrect` (definitions; `cycleLabelsComplete` and
  `cycleLabelsCorrect_holds` in `CFGCyclesProps.lean` prove them):
  `cycleLabelsWith` finds every label on a cycle.
-/

namespace Imperative
namespace CFG

public section

section LoopAnalyses

variable {P : PureExpr} {CmdT : Type}

/-- Folding the successors of labelled blocks into a map gives a label the successors of its
    block, or the map's value when no block has the label, when the labels are distinct. -/
private theorem succMapWith_getD {B : Type} (succs : B → List String) :
    ∀ (blocks : List (String × B)) (m : Std.HashMap String (List String)) (l : String),
      (blocks.map Prod.fst).Nodup →
      (blocks.foldl (fun m (lb : String × B) => m.insert lb.1 (succs lb.2)) m).getD l [] =
        match blocks.lookup l with
        | some b => succs b
        | none => m.getD l []
  | [], m, l, _ => rfl
  | (k, b) :: rest, m, l, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, succMapWith_getD succs rest _ l hnd.2]
    simp only [List.lookup_cons]
    by_cases hk : l = k
    · subst hk
      have hn : rest.lookup l = none := by
        rw [List.lookup_eq_none_iff]
        intro a hab
        have hne : l ≠ a.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem hab)
        simpa using hne
      simp [hn]
    · have hkl : (l == k) = Bool.false := by simpa using hk
      cases rest.lookup l <;> simp [hkl, Std.HashMap.getD_insert, Ne.symm hk]

/-- The successors the successor map gives a label are the targets of its block, in a CFG with
    unique labels. -/
theorem succMap_getD_lookup {g : CFG String (BasicBlock String CmdT P)} (hnd : g.labels.Nodup)
    (l : String) :
    g.succMap.getD l [] = match g.blocks.lookup l with
      | some b => b.transfer.targets
      | none => [] := by
  have h := succMapWith_getD (fun (b : BasicBlock String CmdT P) => b.transfer.targets) g.blocks {}
    l hnd
  unfold CFG.succMap CFG.succMapWith
  rw [h]
  cases g.blocks.lookup l <;> simp

/-- Every predecessor the predecessor map lists jumps to the label. -/
theorem of_mem_predMap {g : CFG String (BasicBlock String CmdT P)} {x y : String}
    (h : x ∈ g.predMap.getD y []) :
    ∃ blk, (x, blk) ∈ g.blocks ∧ y ∈ blk.transfer.targets := by
  unfold CFG.predMap CFG.predMapWith at h
  simp only [Id.run, Bool.not_eq_eq_eq_not, Bool.not_true,
      Std.HashMap.contains_eq_false_iff_not_mem,
    ite_not, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, bind_pure] at h
  obtain ⟨m0, hm0, h⟩ : ∃ m0 : Std.HashMap String (List String), (∀ y, m0.getD y [] = []) ∧
      x ∈ (g.blocks.foldl (fun b a => a.2.transfer.targets.foldl
        (fun b s => b.insert s (a.1 :: b.getD s [])) b) m0).getD y [] := by
    refine ⟨_, ?_, h⟩
    have hempty := forIn_id_inv (fun _ (m : Std.HashMap String (List String)) =>
      ∀ y, m.getD y [] = [])
      (fun (x : String × BasicBlock String CmdT P) (st : Std.HashMap String (List String)) =>
        (if x.fst ∈ st then pure (ForInStep.yield st) else pure (ForInStep.yield (st.insert x.fst
            [])) :
          Id _)) g.blocks [] ∅ (by simp) ?_
    · exact hempty
    · intro _ a m _ hm
      by_cases ha : a.1 ∈ m
      · exact ⟨m, by simp [ha], hm⟩
      · refine ⟨m.insert a.1 [], by simp [ha], fun y => ?_⟩
        rw [Std.HashMap.getD_insert]; split <;> simp [hm]
  have hinv : ∀ (bs : List (String × BasicBlock String CmdT P))
      (m : Std.HashMap String (List String)),
      (∀ y z, z ∈ m.getD y [] → ∃ blk, (z, blk) ∈ g.blocks ∧ y ∈ blk.transfer.targets) →
      (∀ lb ∈ bs, lb ∈ g.blocks) →
      ∀ y z, z ∈ (bs.foldl (fun b a => a.2.transfer.targets.foldl
        (fun b s => b.insert s (a.1 :: b.getD s [])) b) m).getD y [] →
        ∃ blk, (z, blk) ∈ g.blocks ∧ y ∈ blk.transfer.targets := by
    intro bs
    induction bs with
    | nil => exact fun _ h _ => h
    | cons a bs ih =>
      intro m hm hbs
      refine ih _ ?_ fun lb h => hbs lb (List.mem_cons_of_mem _ h)
      have ha := hbs a List.mem_cons_self
      have key : ∀ (ts : List String) (m : Std.HashMap String (List String)),
          (∀ t ∈ ts, t ∈ a.2.transfer.targets) →
          (∀ y z, z ∈ m.getD y [] → ∃ blk, (z, blk) ∈ g.blocks ∧ y ∈ blk.transfer.targets) →
          ∀ y z, z ∈ (ts.foldl (fun b s => b.insert s (a.1 :: b.getD s [])) m).getD y [] →
            ∃ blk, (z, blk) ∈ g.blocks ∧ y ∈ blk.transfer.targets := by
        intro ts
        induction ts with
        | nil => exact fun _ _ h => h
        | cons t ts ih' =>
          intro m hts hm
          refine ih' _ (fun t' h => hts t' (List.mem_cons_of_mem _ h)) fun y z hz => ?_
          rw [Std.HashMap.getD_insert] at hz
          split at hz
          · rename_i hty
            simp only [beq_iff_eq] at hty
            rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨a.2, ha, hty ▸ hts t List.mem_cons_self⟩
            · exact hm y z (hty ▸ hz)
          · exact hm y z hz
      exact key _ m (fun _ h => h) hm
  exact hinv g.blocks m0 (fun y z hz => by rw [hm0 y] at hz; cases hz) (fun _ h => h) y x h

/-- What one round of the breadth-first search does, from the visited set `V` and the frontier
    `F` to `V'` and the next frontier `N`: `V'` adds to `V` the successors of the frontier, and
    `N` lists the added ones. -/
private def RoundSpec (succs : Std.HashMap String (List String)) (V : Std.HashSet String)
    (F : List String) (Done : List String) (V' : Std.HashSet String) (N : List String) : Prop :=
  (∀ x, V.contains x = Bool.true → V'.contains x = Bool.true) ∧
  (∀ s ∈ Done, V'.contains s = Bool.true) ∧
  (∀ x ∈ N, V'.contains x = Bool.true ∧ V.contains x = Bool.false ∧ ∃ u ∈ F, x ∈ succs.getD u []) ∧
  (∀ x, V'.contains x = Bool.true → V.contains x = Bool.true ∨ x ∈ N)

/-- The step of the successor loop of the breadth-first search (`reachableSetFromSuccsWith`). -/
private def bfsInner (s : String) (st : Std.HashSet String × List String) :
    Id (ForInStep (Std.HashSet String × List String)) :=
  if (!st.1.contains s) = Bool.true then pure (ForInStep.yield (st.1.insert s, s :: st.2))
  else pure (ForInStep.yield (st.1, st.2))

/-- The step of the frontier loop of the breadth-first search. -/
private def bfsOuter (succs : Std.HashMap String (List String)) (l : String)
    (st : Std.HashSet String × List String) : Id (ForInStep (Std.HashSet String × List String)) :=
  do
    let st' ← forIn (succs.getD l []) (st.1, st.2) bfsInner
    pure (ForInStep.yield (st'.1, st'.2))

/-- The successor loop of one frontier label keeps `RoundSpec`. -/
private theorem round_succs (succs : Std.HashMap String (List String)) (V : Std.HashSet String)
    (F : List String) (u : String) (hu : u ∈ F) (Done : List String) (V₁ : Std.HashSet String)
    (N₁ : List String) (h : RoundSpec succs V F Done V₁ N₁) :
    RoundSpec succs V F (Done ++ succs.getD u [])
      (Id.run (forIn (succs.getD u []) (V₁, N₁) bfsInner)).1
      (Id.run (forIn (succs.getD u []) (V₁, N₁) bfsInner)).2 := by
  refine forIn_id_inv (fun pre (st : Std.HashSet String × List String) =>
    RoundSpec succs V F (Done ++ pre) st.1 st.2) _ _ [] _ (by simpa using h) ?_
  rintro pre s ⟨V₂, N₂⟩ hs ⟨h1, h2, h3, h4⟩
  by_cases hc : V₂.contains s = Bool.true
  · refine ⟨(V₂, N₂), by simp [bfsInner, hc], h1, fun x hx => ?_, h3, h4⟩
    rcases List.mem_append.mp (List.append_assoc .. ▸ hx) with hx | hx
    · exact h2 x hx
    · exact List.mem_singleton.mp hx ▸ hc
  · have hc' : V₂.contains s = Bool.false := by simpa using hc
    refine ⟨(V₂.insert s, s :: N₂), by simp [bfsInner, hc'], fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · simp [h1 x hx]
    · rcases List.mem_append.mp (List.append_assoc .. ▸ hx) with hx | hx
      · simp [h2 x hx]
      · simp [List.mem_singleton.mp hx]
    · rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨by simp, ?_, u, hu, hs⟩
        cases hV : V.contains x
        · rfl
        · exact absurd (h1 x hV) (by simp [hc'])
      · obtain ⟨a, b, c⟩ := h3 x hx
        exact ⟨by simp [a], b, c⟩
    · rcases (by simpa using hx : s = x ∨ x ∈ V₂) with rfl | hx
      · exact .inr List.mem_cons_self
      · exact (h4 x (by simpa using hx)).imp_right (List.mem_cons_of_mem _)

/-- One round of the breadth-first search satisfies `RoundSpec`. -/
private theorem round_spec (succs : Std.HashMap String (List String)) (V : Std.HashSet String)
    (F : List String) :
    RoundSpec succs V F (F.flatMap fun u => succs.getD u [])
      (Id.run (forIn F (V, ([] : List String)) (bfsOuter succs))).1
      (Id.run (forIn F (V, ([] : List String)) (bfsOuter succs))).2 := by
  have := forIn_id_inv (fun pre (st : Std.HashSet String × List String) =>
    RoundSpec succs V F (pre.flatMap fun u => succs.getD u []) st.1 st.2) (bfsOuter succs) F []
    (V, []) ⟨fun _ h => h, by simp, by simp, fun _ h => .inl h⟩ ?_
  · simpa using this
  rintro pre u ⟨V₁, N₁⟩ hu h
  refine ⟨_, rfl, ?_⟩
  simpa [List.flatMap_append, Id.run] using round_succs succs V F u hu _ V₁ N₁ h

/-- The step of the round loop of the breadth-first search. -/
private def bfsRound (succs : Std.HashMap String (List String)) (_ : Nat)
    (st : Std.HashSet String × List String) : Id (ForInStep (Std.HashSet String × List String)) :=
  do
    let r ← forIn st.2 (st.1, ([] : List String)) (bfsOuter succs)
    pure (ForInStep.yield (r.1, r.2))

/-- The breadth-first search as a loop over the rounds. -/
private theorem reachableSetFromSuccsWith_eq (succs : Std.HashMap String (List String))
    (fuel : Nat) (e : String) :
    CFG.reachableSetFromSuccsWith succs fuel e = (Id.run (forIn (List.range' 0 fuel)
      (Std.HashSet.ofList (succs.getD e []), succs.getD e []) (bfsRound succs))).1 := by
  unfold CFG.reachableSetFromSuccsWith
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one]
  rfl

/-- The labels of `L` that `S` holds. -/
private def cntIn (L : List String) (S : Std.HashSet String) : Nat := (L.filter S.contains).length

/-- Holding more labels counts at least as many. -/
private theorem cntIn_le (L : List String) {S S' : Std.HashSet String}
    (h : ∀ x, S.contains x = Bool.true → S'.contains x = Bool.true) : cntIn L S ≤ cntIn L S' := by
  unfold cntIn
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hSa : S.contains a <;> cases hS'a : S'.contains a
    · simpa using ih
    · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · exact absurd (h a hSa) (by simp [hS'a])
    · simpa using ih

/-- Holding one more label of `L` counts more. -/
private theorem cntIn_lt {L : List String} {S S' : Std.HashSet String}
    (h : ∀ x, S.contains x = Bool.true → S'.contains x = Bool.true) {x : String} (hx : x ∈ L)
    (hS : S.contains x = Bool.false) (hS' : S'.contains x = Bool.true) : cntIn L S < cntIn L S' :=
        by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    have hle := cntIn_le L h
    unfold cntIn at hle ih ⊢
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hS, hS', Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · have hlt := ih hx
      cases hSa : S.contains a <;> cases hS'a : S'.contains a
      · simpa using hlt
      · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
      · exact absurd (h a hSa) (by simp [hS'a])
      · simp only [ite_true, List.length_cons]; omega

/-- The invariant of the rounds of the breadth-first search from `e`, after `k` rounds, with the
    visited set `V` and the frontier `F`; `L` lists every label with a successor. -/
private def BfsInv (succs : Std.HashMap String (List String)) (e : String) (L : List String)
    (k : Nat) (V : Std.HashSet String) (F : List String) : Prop :=
  (∀ x, V.contains x = Bool.true → ReflTrans (Edge succs) e x) ∧
  (∀ x ∈ F, V.contains x = Bool.true) ∧
  (∀ u, V.contains u = Bool.true → u ∈ F ∨ ∀ s ∈ succs.getD u [], V.contains s = Bool.true) ∧
  (∀ s ∈ succs.getD e [], V.contains s = Bool.true) ∧
  ((∃ u ∈ F, succs.getD u [] ≠ []) → k + 1 ≤ cntIn L V)

/-- The breadth-first search keeps `BfsInv`. -/
private theorem bfs_inv (succs : Std.HashMap String (List String)) (e : String) (L : List String)
    (hL : ∀ u, succs.getD u [] ≠ [] → u ∈ L) (fuel : Nat) :
    BfsInv succs e L fuel (Id.run (forIn (List.range' 0 fuel)
      (Std.HashSet.ofList (succs.getD e []), succs.getD e []) (bfsRound succs))).1
      (Id.run (forIn (List.range' 0 fuel)
      (Std.HashSet.ofList (succs.getD e []), succs.getD e []) (bfsRound succs))).2 := by
  have := forIn_id_inv (fun pre (st : Std.HashSet String × List String) =>
    BfsInv succs e L pre.length st.1 st.2) (bfsRound succs) (List.range' 0 fuel) []
    (Std.HashSet.ofList (succs.getD e []), succs.getD e []) ?_ ?_
  · simpa using this
  · refine ⟨fun x hx => ?_, fun x hx => by simp [hx], fun u hu => .inl ?_, fun s hs => by simp [hs],
      fun ⟨u, hu, hne⟩ => ?_⟩
    · simp only [Std.HashSet.contains_ofList, List.elem_eq_mem, decide_eq_true_eq] at hx
      exact .step _ _ _ hx (.refl _)
    · simpa using hu
    · have h0 : cntIn L ∅ = 0 := by simp [cntIn]
      have hlt := cntIn_lt (L := L) (S := ∅) (S' := Std.HashSet.ofList (succs.getD e []))
        (fun _ h => by simp at h) (hL u hne) (by simp) (by simp [hu])
      simp only [List.length_nil]
      omega
  · rintro pre _ ⟨V, F⟩ _ ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨r1, r2, r3, r4⟩ := round_spec succs V F
    refine ⟨_, rfl, fun x hx => ?_, fun x hx => (r3 x hx).1, fun u hu => ?_,
        fun s hs => r1 s (h4 s hs),
      fun ⟨u, hu, hne⟩ => ?_⟩
    · rcases r4 x hx with hx | hx
      · exact h1 x hx
      · obtain ⟨-, -, w, hw, hxw⟩ := r3 x hx
        exact ReflTrans_Transitive _ _ _ _ (h1 w (h2 w hw)) (.step _ _ _ hxw (.refl _))
    · rcases r4 u hu with hu | hu
      · rcases h3 u hu with hF | hs
        · exact .inr fun s hs => r2 s (List.mem_flatMap.mpr ⟨u, hF, hs⟩)
        · exact .inr fun s hs' => r1 s (hs s hs')
      · exact .inl hu
    · obtain ⟨hV', hV, w, hw, huw⟩ := r3 u hu
      have hk := h5 ⟨w, hw, List.ne_nil_of_mem huw⟩
      have hlt := cntIn_lt r1 (hL u hne) hV hV'
      simp only [List.length_append, List.length_singleton]
      dsimp only [Id.run] at *
      omega

/-- The breadth-first search visits every label a walk from `e` reaches, when it runs for as
    many rounds as there are labels with a successor, listed without repeats. -/
private theorem bfs_complete (succs : Std.HashMap String (List String)) (e : String)
    (L : List String) (hL : ∀ u, succs.getD u [] ≠ [] → u ∈ L) {v : String}
    (hv : ReflTrans (Edge succs) e v) :
    v = e ∨ (CFG.reachableSetFromSuccsWith succs L.length e).contains v = Bool.true := by
  rw [reachableSetFromSuccsWith_eq]
  obtain ⟨-, -, h3, h4, h5⟩ := bfs_inv succs e L hL L.length
  generalize (Id.run (forIn (List.range' 0 L.length) _ (bfsRound succs))) = st at h3 h4 h5 ⊢
  obtain ⟨V, F⟩ := st
  have hdead : ∀ u ∈ F, succs.getD u [] = [] := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    have hcnt := h5 ⟨u, hu, hne⟩
    have hle : cntIn L V ≤ L.length := List.length_filter_le _ _
    dsimp only at hcnt
    omega
  have key : ∀ a, (a = e ∨ V.contains a = Bool.true) → ∀ b, ReflTrans (Edge succs) a b →
      b = e ∨ V.contains b = Bool.true := by
    intro a ha b hab
    induction hab with
    | refl => exact ha
    | step x y z hxy _ ih =>
      refine ih (.inr ?_)
      rcases ha with rfl | hx
      · exact h4 y hxy
      · rcases h3 x hx with hF | hs
        · simp [Edge, hdead x hF] at hxy
        · exact hs y hxy
  exact key e (.inl rfl) v hv

/-- A label with a successor is the label of a block. -/
private theorem succMap_live {g : CFG String (BasicBlock String CmdT P)} (hnd : g.labels.Nodup) :
    ∀ u, g.succMap.getD u [] ≠ [] → u ∈ g.labels := by
  intro u hu
  rw [succMap_getD_lookup hnd] at hu
  split at hu
  · exact List.mem_map.mpr ⟨_, List.mem_of_lookup_eq_some ‹_›, rfl⟩
  · exact absurd rfl hu

/-- The labels a walk from the entry reaches are reachable. -/
theorem reachableLabels_contains_of_reflTrans {g : CFG String (BasicBlock String CmdT P)} {v : String}
    (hnd : g.labels.Nodup)
    (h : ReflTrans (Edge g.succMap) g.entry v) : g.reachableLabels.contains v = Bool.true := by
  have hL := succMap_live hnd
  have hlen : g.blocks.length = g.labels.length := by simp [CFG.labels]
  unfold CFG.reachableLabels
  rw [hlen]
  rcases bfs_complete g.succMap g.entry g.labels hL h with rfl | hc
  · simp
  · simp [hc]

/-- A reachable label is reached by a walk from the entry. -/
theorem reflTrans_of_reachableLabels_contains {g : CFG String (BasicBlock String CmdT P)} {v : String}
    (hnd : g.labels.Nodup)
    (h : g.reachableLabels.contains v = Bool.true) : ReflTrans (Edge g.succMap) g.entry v := by
  unfold CFG.reachableLabels at h
  rcases (by simpa using h : g.entry = v ∨ v ∈ _) with rfl | h
  · exact .refl _
  · rw [reachableSetFromSuccsWith_eq] at h
    exact (bfs_inv g.succMap g.entry g.labels (succMap_live hnd) _).1 v h

/-- The end of a walk is the head of its list of labels. -/
theorem Walk.head_eq {R : String → String → Prop} {e a : String} {w : List String}
    (hw : CFG.Walk R e a w) : w.head? = some a := by
  cases hw <;> rfl

/-- A walk from `e` to `x` extends along `ReflTrans R x z` to a walk to `z`. -/
theorem Walk.of_reflTrans {R : String → String → Prop} {e x z : String}
    (h : ReflTrans R x z) : ∀ w, CFG.Walk R e x w → ∃ w', CFG.Walk R e z w' := by
  induction h with
  | refl => exact fun w hw => ⟨w, hw⟩
  | step _ y _ hxy _ ih => exact fun w hw => ih (y :: w) (.step hw hxy)

/-- The end of a walk is reached from its start. -/
theorem Walk.reflTrans {R : String → String → Prop} {e a : String} {w : List String}
    (hw : CFG.Walk R e a w) : ReflTrans R e a := by
  induction hw with
  | refl => exact .refl _
  | step _ hr ih => exact ReflTrans_Transitive _ _ _ _ ih (.step _ _ _ hr (.refl _))

/-- A walk none of whose labels is `D` avoids `D`. -/
theorem Walk.reflTrans_avoid {succs : Std.HashMap String (List String)} {e a D : String}
    {w : List String} (hw : CFG.Walk (Edge succs) e a w) (hD : D ∉ w) :
    ReflTrans (fun u v => Edge succs u v ∧ v ≠ D) e a := by
  induction hw with
  | refl => exact .refl _
  | step _ hr ih =>
    exact ReflTrans_Transitive _ _ _ _ (ih fun h => hD (List.mem_cons_of_mem _ h))
      (.step _ _ _ ⟨hr, fun h' => hD (h' ▸ List.mem_cons_self)⟩ (.refl _))

/-- A walk avoiding `h` after its start extends to a walk all of whose labels after the start
    differ from `h`. -/
theorem Walk.extend_avoid {succs : Std.HashMap String (List String)} {e h : String}
    {a b : String} (hp : ReflTrans (fun u v => Edge succs u v ∧ v ≠ h) a b) :
    ∀ {w : List String}, CFG.Walk (Edge succs) e a w → (∀ x ∈ w, x = e ∨ x ≠ h) →
      ∃ w', CFG.Walk (Edge succs) e b w' ∧ ∀ x ∈ w', x = e ∨ x ≠ h := by
  induction hp with
  | refl => exact fun hw hx => ⟨_, hw, hx⟩
  | step x y z hxy _ ih =>
    intro w hw hx
    refine ih (.step hw hxy.1) fun u hu => ?_
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inr hxy.2
    · exact hx u hu

/-- An edge from `u` comes from the block of `u`. -/
theorem Edge.block {g : CFG String (BasicBlock String CmdT P)} (hnd : g.labels.Nodup) {u v : String}
    (h : Edge g.succMap u v) : ∃ blk, g.blocks.lookup u = some blk ∧ v ∈ blk.transfer.targets := by
  unfold Edge at h
  rw [succMap_getD_lookup hnd] at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- In a CFG with distinct labels, the edges of the successor map are the jumps of the graph. -/
theorem edge_iff_jump {g : CFG String (BasicBlock String CmdT P)} (hnd : g.labels.Nodup)
    {u v : String} : Edge g.succMap u v ↔ Jump g u v := by
  refine ⟨Edge.block hnd, fun ⟨b, hb, hv⟩ => ?_⟩
  unfold Edge
  rw [succMap_getD_lookup hnd, hb]
  exact hv

/-- In a CFG with distinct labels, a label reached along jumps is reached along the successor
    map. -/
theorem Reaches.of_jumps {g : CFG String (BasicBlock String CmdT P)} (hnd : g.labels.Nodup)
    {a b : String} (h : ReflTrans (Jump g) a b) : Reaches g.succMap a b := by
  have hE : ReflTrans (Edge g.succMap) a b := by
    induction h with
    | refl => exact .refl _
    | step _ _ _ hxy _ ih => exact .step _ _ _ ((edge_iff_jump hnd).2 hxy) ih
  exact Walk.of_reflTrans hE [a] (.refl a)

end LoopAnalyses

section backEdges

variable {P : PureExpr} {CmdT : Type}

/-- The back edges `backEdges` finds run from a reachable block to a target dominating it. -/
theorem mem_backEdges {dom : Dom.DomMap} {reach : Std.HashSet String}
    {g : CFG String (BasicBlock String CmdT P)}
    {t : String} {srcs : Array String} {b : String}
    (h : (t, srcs) ∈ (backEdges dom reach g).toList) (hb : b ∈ srcs.toList) :
    reach.contains b = Bool.true ∧ Dom.dominates dom t b = Bool.true ∧
      ∃ blk, (b, blk) ∈ g.blocks ∧ t ∈ blk.transfer.targets := by
  let P : String → String → Prop := fun t b => reach.contains b = Bool.true ∧
    Dom.dominates dom t b = Bool.true ∧ ∃ blk, (b, blk) ∈ g.blocks ∧ t ∈ blk.transfer.targets
  let I : Array String × Std.HashMap String (Array String) → Prop :=
    fun st => ∀ t b, b ∈ (st.2.getD t #[]).toList → P t b
  unfold backEdges at h
  obtain ⟨st, hst, h⟩ : ∃ st : Array String × Std.HashMap String (Array String), I st ∧
      (t, srcs) ∈ (Array.map (fun h => (h, st.2.getD h #[])) st.1).toList := by
    refine ⟨_, ?_, h⟩
    refine forIn_id_inv (fun _ st => I st) _ g.blocks [] (#[], ∅) (fun t b hb => by simp at hb) ?_
    rintro _ ⟨b, blk⟩ ⟨hs, sm⟩ hmem hI
    by_cases hr : reach.contains b = Bool.true
    · refine ⟨_, by simp only [hr, ite_true]; rfl, ?_⟩
      refine forIn_id_inv (fun _ st => I st) _ blk.transfer.targets [] (hs, sm) hI ?_
      rintro _ t' ⟨hs', sm'⟩ ht' hI'
      by_cases hd : Dom.dominates dom t' b = Bool.true
      · refine ⟨(if (!sm'.contains t') = Bool.true then hs'.push t' else hs',
          sm'.insert t' ((sm'.getD t' #[]).push b)), by simp only [hd, ite_true]; split <;> rfl, ?_⟩
        intro t'' b' hb'
        simp only [Std.HashMap.getD_insert] at hb'
        split at hb'
        · rename_i heq
          simp only [beq_iff_eq] at heq
          subst heq
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb'
          rcases hb' with hb' | rfl
          · exact hI' _ _ hb'
          · exact ⟨hr, hd, blk, hmem, ht'⟩
        · exact hI' _ _ hb'
      · exact ⟨(hs', sm'), by simp [hd], hI'⟩
    · exact ⟨(hs, sm), by simp [hr], hI⟩
  simp only [Array.toList_map, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨t', -, rfl, rfl⟩ := h
  exact hst _ _ hb

end backEdges

/-! ## The correctness statement of `cycleLabelsWith` -/

/-- `cycleLabelsWith succs labels` finds every cycle through a label of `labels`: it contains each
such label from which a walk of one or more steps leads back to it. `cycleLabelsComplete`
(`CFGCyclesProps.lean`) proves it for every graph and labels. -/
@[expose] def CycleLabelsComplete (succs : Std.HashMap String (List String))
    (labels : List String) : Prop :=
  ∀ l ∈ labels, ∀ v, Edge succs l v → Reaches succs v l →
    (cycleLabelsWith succs labels).contains l = true

/-- `cycleLabelsWith` finds every cycle (`CycleLabelsComplete`), for every graph and labels.
`cycleLabelsCorrect_holds` (`CFGCyclesProps.lean`) proves it. -/
@[expose] def CycleLabelsCorrect : Prop :=
  ∀ succs labels, CycleLabelsComplete succs labels

end -- public section

end CFG
end Imperative
