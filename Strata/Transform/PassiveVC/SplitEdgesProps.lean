/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Util.NameProofs
import Strata.Util.RelationsProps
import Strata.Util.StateMProps
import Strata.Util.ListUtilsProps
import all Strata.DL.Imperative.BasicBlock
import all Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.PassiveVCGen
public import Strata.DL.Imperative.CFGOrderProps
public import Strata.DL.Imperative.CFGDominatorsDagProps
public import Strata.Transform.PassiveVC.ObligationsProps
public import Strata.Util.Relations
import Strata.Util.ExceptProps

/-! # Critical-edge splitting and the graph facts of passification

`splitCriticalEdges` (`Strata.DL.Imperative.PassiveVCGen`) inserts an empty block on every
edge from a block with several successors to a block with several predecessors; passification
(`passifyWith`) then orders, dominates and passifies the split CFG. This file proves the graph
facts the soundness of the definitional obligations rests on: the split CFG keeps the labels
and commands of its input and adds only edge blocks `mkBlock [] t t`, it is acyclic when the
input is, and the order, predecessor map and dominator tree of a successful passification are
those `defObligations_claim` asks for.

Key definitions: `splitSucc`, `splitBlock` (the loops of `splitCriticalEdges`), `InnerInv`,
`OuterInv` (their invariants), `Proj` (a node of the split CFG standing for one of the input),
`QWalk` (walks along the successors of a passive CFG).

Key theorems:
* `predMapWith_mem`, `predMap_iff`: the predecessor map holds exactly the edges.
* `splitCriticalEdges_eq`, `split_outerInv`, `split_labels`: the split CFG's structure.
* `split_acyclic`: splitting keeps acyclicity.
* `split_allGuardFree`: splitting keeps a passification CFG well formed (`PCFG.AllGuardFree`).
* `bfs_complete`: the breadth-first search of `reachableSetFromSuccsWith` finds every node
  reachable from its start.
* `nodup_of_repeatedLabel`, `passifyWith_ok`: what the checks of `passifyWith` establish.
* `dag_graph`, `passifyWith_graph`: the graph facts of a successful passification.
* `defObligations_claim_closed`: the soundness of the definitional obligations
  (`defObligations_claim`) with all its graph hypotheses discharged. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The fold that adds each block's reversed edges to `m` lists `u` as a predecessor of `s`
    exactly when `m` does or a block labelled `u` has the successor `s`. -/
private theorem edgeFold_mem {B : Type} (f : B → List String) :
    ∀ (blocks : List (String × B)) (m : Std.HashMap String (List String)) (u s : String),
      u ∈ (blocks.foldl (fun m x => (f x.2).foldl (fun m s => m.insert s (x.1 :: m.getD s [])) m)
        m).getD s [] ↔ u ∈ m.getD s [] ∨ ∃ b, (u, b) ∈ blocks ∧ s ∈ f b
  | [], m, u, s => by simp
  | x :: blocks, m, u, s => by
    rw [List.foldl_cons, edgeFold_mem f blocks _ u s]
    have inner : ∀ (L : List String) (m : Std.HashMap String (List String)),
        u ∈ (L.foldl (fun m s => m.insert s (x.1 :: m.getD s [])) m).getD s [] ↔
          u ∈ m.getD s [] ∨ (u = x.1 ∧ s ∈ L) := by
      intro L
      induction L with
      | nil => intro m; simp
      | cons a L ih =>
        intro m
        rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
        grind
    rw [inner]
    grind

/-- **The predecessor map holds exactly the edges**: `u` is listed as a predecessor of `s`
    exactly when a block labelled `u` has the successor `s`. -/
theorem predMapWith_mem {B : Type} (f : B → List String) (blocks : List (String × B))
    (u s : String) :
    u ∈ (CFG.predMapWith f blocks).getD s [] ↔ ∃ b, (u, b) ∈ blocks ∧ s ∈ f b := by
  unfold CFG.predMapWith
  simp only [Id.run]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _
    (fun m x => if (!m.contains x.1) = true then m.insert x.1 [] else m) (fun x m => by
      split <;> rfl)]
  rw [pure_bind]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _
    (fun m x => (f x.2).foldl (fun m s => m.insert s (x.1 :: m.getD s [])) m) (fun x m => by
      rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (fun m s => m.insert s (x.1 :: m.getD s []))
        (fun s m => by rfl)]
      rfl)]
  erw [edgeFold_mem]
  have hinit : ∀ (L : List (String × B)) (m : Std.HashMap String (List String)),
      (∀ s, m.getD s [] = []) →
      ∀ s, (L.foldl (fun m x => if (!m.contains x.1) = true then m.insert x.1 [] else m)
        m).getD s [] = [] := by
    intro L
    induction L with
    | nil => exact fun m h => h
    | cons x L ih => exact fun m h => ih _ fun s => by grind
  rw [hinit blocks ∅ (fun _ => by simp)]
  simp

/-- One successor of a block in `splitCriticalEdges`. -/
@[expose] def splitSucc {P : PureExpr} (p : PCFG P) (l : String)
    (st : Std.HashSet String × Array String × Array (String × PBlock P)) (s : String) :
    Std.HashSet String × Array String × Array (String × PBlock P) :=
  if (p.predMap.getD s []).length > 1 then
    let e := Strata.Name.freshName st.1
        (toString "$edge$" ++ toString l ++ toString "$" ++ toString s)
    (st.1.insert e, st.2.1.push e, st.2.2.push (e, mkBlock [] s s))
  else (st.1, st.2.1.push s, st.2.2)

/-- One block of `splitCriticalEdges`. -/
@[expose] def splitBlock {P : PureExpr} (p : PCFG P)
    (st : Std.HashSet String × Array (String × PBlock P)) (x : String × PBlock P) :
    Std.HashSet String × Array (String × PBlock P) :=
  if x.2.succs.length ≤ 1 then (st.1, st.2.push (x.1, x.2))
  else
    let r := x.2.succs.foldl (splitSucc p x.1) (st.1, #[], #[])
    (r.1, st.2.push (x.1,
      { cmds := x.2.cmds, transfer := x.2.transfer.withTargets r.2.1.toList, md := x.2.md })
      ++ r.2.2)

/-- `splitCriticalEdges` is the left fold of `splitBlock` over the blocks, from the taken set of
    all labels and successors and no output block. -/
theorem splitCriticalEdges_eq {P : PureExpr} (p : PCFG P) :
    splitCriticalEdges p = { entry := p.entry, blocks :=
      (p.blocks.foldl (splitBlock p)
        (Std.HashSet.ofList (p.blocks.flatMap fun (l, b) => l :: b.succs), #[])).2.toList } := by
  unfold splitCriticalEdges
  simp only [Id.run]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (splitBlock p) (fun x st => by
    simp only [splitBlock]
    split
    · rfl
    · rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (splitSucc p x.1) (fun s t => by
        simp only [splitSucc]; split <;> rfl)]
      rfl)]
  rfl

/-- The edge blocks the successor loop of `splitBlock` adds are nondeterministic. -/
private theorem splitSucc_fold_nondet {P : PureExpr} (p : PCFG P) (l : String) :
    ∀ (S : List String) (st : Std.HashSet String × Array String × Array (String × PBlock P)),
      (∀ x ∈ st.2.2.toList, x.2.isGuardFree) →
        ∀ x ∈ (S.foldl (splitSucc p l) st).2.2.toList, x.2.isGuardFree
  | [], _, h => h
  | s :: S, st, h => by
    rw [List.foldl_cons]
    refine splitSucc_fold_nondet p l S _ ?_
    unfold splitSucc
    split
    · intro x hx
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h x hx
      · rfl
    · exact h

/-- **Splitting critical edges keeps a passification CFG well formed** (`PCFG.AllGuardFree`). -/
theorem split_allGuardFree {P : PureExpr} {p : PCFG P} (hp : p.AllGuardFree) :
    (splitCriticalEdges p).AllGuardFree := by
  rw [splitCriticalEdges_eq]
  suffices h : ∀ (rest : List (String × PBlock P)) (st : Std.HashSet String × Array (String × PBlock P)),
      (∀ x ∈ rest, x.2.isGuardFree) → (∀ x ∈ st.2.toList, x.2.isGuardFree) →
        ∀ x ∈ (rest.foldl (splitBlock p) st).2.toList, x.2.isGuardFree from
    h p.blocks _ hp (by simp)
  intro rest
  induction rest with
  | nil => exact fun _ _ h => h
  | cons x rest ih =>
    intro st hr h
    rw [List.foldl_cons]
    refine ih _ (fun y hy => hr y (List.mem_cons_of_mem _ hy)) ?_
    have hx := hr x List.mem_cons_self
    unfold splitBlock
    split
    · intro y hy
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h y hy
      · exact hx
    · intro y hy
      simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with (hy | rfl) | hy
      · exact h y hy
      · simpa [BasicBlock.isGuardFree] using hx
      · exact splitSucc_fold_nondet p x.1 _ _ (by simp) y hy

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The invariant of the successor loop of `splitBlock`, after the successors `S`, from the
    taken set `T0`. -/
@[expose] def InnerInv {P : PureExpr} (T0 : Std.HashSet String) (S : List String)
    (st : Std.HashSet String × Array String × Array (String × PBlock P)) : Prop :=
  (∀ x, T0.contains x = true → st.1.contains x = true) ∧
  (∀ lb ∈ st.2.2.toList, T0.contains lb.1 = false ∧ st.1.contains lb.1 = true ∧
    ∃ t ∈ S, lb.2 = mkBlock [] t t) ∧
  (st.2.2.toList.map (·.1)).Nodup ∧
  (∀ s ∈ S, s ∈ st.2.1.toList ∨
    ∃ e ∈ st.2.1.toList, T0.contains e = false ∧ (e, mkBlock [] s s) ∈ st.2.2.toList) ∧
  (∀ s ∈ st.2.1.toList, s ∈ S ∨
    T0.contains s = false ∧ ∃ t ∈ S, (s, mkBlock [] t t) ∈ st.2.2.toList)

/-- The successor loop of `splitBlock` over the successors `S` keeps `InnerInv`, extending the
    successors processed by `S`. -/
theorem innerInv_fold {P : PureExpr} (p : PCFG P) (l : String) (T0 : Std.HashSet String) :
    ∀ (S S0 : List String) (st : Std.HashSet String × Array String × Array (String × PBlock P)),
      InnerInv T0 S0 st → InnerInv T0 (S0 ++ S) (S.foldl (splitSucc p l) st)
  | [], S0, st, h => by simpa using h
  | s :: S, S0, ⟨T, ns, ex⟩, ⟨h1, h2, h3, h4, h5⟩ => by
    rw [List.foldl_cons, show S0 ++ s :: S = (S0 ++ [s]) ++ S by simp]
    refine innerInv_fold p l T0 S _ _ ?_
    unfold splitSucc
    split
    · generalize he : Strata.Name.freshName T _ = e
      have heT : T.contains e = false := by
        rw [← he]; simpa using Strata.Name.freshName_not_mem T _
      have he0 : T0.contains e = false := by
        cases h : T0.contains e
        · rfl
        · rw [h1 e h] at heT; cases heT
      refine ⟨fun x hx => by simp [h1 x hx], fun lb hlb => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hlb
        rcases hlb with hlb | rfl
        · obtain ⟨a, b, t, ht, c⟩ := h2 lb hlb
          exact ⟨a, by simp [b], t, by simp [ht], c⟩
        · exact ⟨he0, by simp, s, by simp, rfl⟩
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨h3, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        intro hxe; rw [← hxe, (h2 x hx).2.1] at heT; cases heT
      · simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · rcases h4 t ht with h | ⟨e', h, h', h''⟩
          · exact .inl (by simp [h])
          · exact .inr ⟨e', by simp [h], h', by simp [h'']⟩
        · exact .inr ⟨e, by simp, he0, by simp⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · rcases h5 t ht with h | ⟨h, t', ht', h'⟩
          · exact .inl (by simp [h])
          · exact .inr ⟨h, t', by simp [ht'], by simp [h']⟩
        · exact .inr ⟨he0, s, by simp, by simp⟩
    · refine ⟨h1, fun lb hlb => ?_, h3, fun t ht => ?_, fun t ht => ?_⟩ <;> grind

/-- The successor loop of `splitBlock` adds one new successor per successor. -/
theorem splitSucc_fold_size {P : PureExpr} (p : PCFG P) (l : String) :
    ∀ (S : List String) (st : Std.HashSet String × Array String × Array (String × PBlock P)),
      (S.foldl (splitSucc p l) st).2.1.size = st.2.1.size + S.length
  | [], _ => rfl
  | s :: S, st => by
    rw [List.foldl_cons, splitSucc_fold_size p l S]
    unfold splitSucc; split <;> simp <;> omega

/-- The invariant of the block loop of `splitCriticalEdges` after the blocks `X` of `p`: the taken
    set holds every label of `p` and of the output; the output labels are unique and those of `p`
    among them are labels of `X`; each block of `X` has an image in the output with the same
    commands, each of its successors kept or reached through an edge block; and each output
    block is such an image or an edge block `mkBlock [] t t` for a successor `t` of a block of
    `p`, labelled outside `p`. -/
@[expose] def OuterInv {P : PureExpr} (p : PCFG P) (X : List (String × PBlock P))
    (st : Std.HashSet String × Array (String × PBlock P)) : Prop :=
  (∀ x ∈ p.blocks.map (·.1), st.1.contains x = true) ∧
  (∀ lb ∈ st.2.toList, st.1.contains lb.1 = true) ∧
  (st.2.toList.map (·.1)).Nodup ∧
  (∀ lb ∈ st.2.toList, lb.1 ∈ p.blocks.map (·.1) → lb.1 ∈ X.map (·.1)) ∧
  (∀ lb ∈ X, ∃ b', (lb.1, b') ∈ st.2.toList ∧ b'.cmds = lb.2.cmds ∧ ∀ s ∈ lb.2.succs,
    s ∈ b'.succs ∨ ∃ e ∈ b'.succs, e ∉ p.blocks.map (·.1) ∧ (e, mkBlock [] s s) ∈ st.2.toList) ∧
  (∀ lb ∈ st.2.toList,
    (∃ b, (lb.1, b) ∈ p.blocks ∧ lb.2.cmds = b.cmds ∧ ∀ s ∈ lb.2.succs, s ∈ b.succs ∨
      (s ∉ p.blocks.map (·.1) ∧ ∃ t ∈ b.succs, (s, mkBlock [] t t) ∈ st.2.toList)) ∨
    (lb.1 ∉ p.blocks.map (·.1) ∧ ∃ b ∈ p.blocks, ∃ t ∈ b.2.succs, lb.2 = mkBlock [] t t))

/-- The block loop of `splitCriticalEdges` over the remaining blocks keeps `OuterInv`, for a
    CFG with distinct labels. -/
private theorem outerInv_fold {P : PureExpr} (p : PCFG P) (hnd : (p.blocks.map (·.1)).Nodup) :
    ∀ (rest X : List (String × PBlock P)) (st : Std.HashSet String × Array (String × PBlock P)),
      X ++ rest = p.blocks → OuterInv p X st → OuterInv p p.blocks (rest.foldl (splitBlock p) st)
  | [], X, st, hX, h => by simpa [← hX] using h
  | x :: rest, X, ⟨T, out⟩, hX, ⟨h1, h2, h3, h4, h5, h6⟩ => by
    rw [List.foldl_cons]
    refine outerInv_fold p hnd rest (X ++ [x]) _ (by simp [← hX]) ?_
    have hxp : x ∈ p.blocks := by simp [← hX]
    have hxO : x.1 ∈ p.blocks.map (·.1) := List.mem_map_of_mem hxp
    have hxX : x.1 ∉ X.map (·.1) := by
      rw [← hX, List.map_append, List.map_cons] at hnd
      exact fun h => (List.nodup_append.1 hnd).2.2 _ h _ (by simp) rfl
    have hxout : ∀ lb ∈ out.toList, lb.1 ≠ x.1 := fun lb hlb he => hxX (he ▸ h4 lb hlb (he ▸ hxO))
    unfold splitBlock
    split
    · refine ⟨h1, fun lb hlb => ?_, ?_, fun lb hlb hO => ?_, fun lb hlb => ?_, fun lb hlb => ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hlb
        rcases hlb with hlb | rfl
        · exact h2 lb hlb
        · exact h1 _ hxO
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨h3, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        exact hxout y hy
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hlb
        rcases hlb with hlb | rfl
        · simp [h4 lb hlb hO]
        · simp
      · simp only [List.mem_append, List.mem_singleton] at hlb
        rcases hlb with hlb | rfl
        · obtain ⟨b', hb, hc, hs⟩ := h5 lb hlb
          exact ⟨b', by simp [hb], hc, fun s hs' => (hs s hs').imp_right
            fun ⟨e, he, he', he''⟩ => ⟨e, he, he', by simp [he'']⟩⟩
        · exact ⟨lb.2, by simp, rfl, fun s hs => .inl hs⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hlb
        rcases hlb with hlb | rfl
        · rcases h6 lb hlb with ⟨b, hb, hc, hs⟩ | hr
          · exact .inl ⟨b, hb, hc, fun s hs' => (hs s hs').imp_right
              fun ⟨a, t, ht, h⟩ => ⟨a, t, ht, by simp [h]⟩⟩
          · exact .inr hr
        · exact .inl ⟨x.2, hxp, rfl, fun s hs => .inl hs⟩
    · have hI := innerInv_fold p x.1 T x.2.succs [] (T, #[], #[])
        ⟨fun _ h => h, by simp, by simp, by simp, by simp⟩
      simp only [List.nil_append] at hI
      have hlen := splitSucc_fold_size p x.1 x.2.succs (T, #[], #[])
      generalize x.2.succs.foldl (splitSucc p x.1) (T, #[], #[]) = r at hI hlen ⊢
      have hmem : ∀ s, s ∈ (x.2.transfer.withTargets r.2.1.toList).targets ↔ s ∈ r.2.1 := by
        intro s
        rw [TransferCmd.mem_targets_withTargets _ _ (by simp [hlen]; rfl), Array.mem_toList_iff]
      obtain ⟨i1, i2, i3, i4, i5⟩ := hI
      have hnO : ∀ e, T.contains e = false → e ∉ p.blocks.map (·.1) := fun e he hO => by
        rw [h1 e hO] at he; cases he
      refine ⟨fun y hy => i1 y (h1 y hy), fun lb hlb => ?_, ?_, fun lb hlb hO => ?_,
        fun lb hlb => ?_, fun lb hlb => ?_⟩
      · simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton]
          at hlb
        rcases hlb with (hlb | rfl) | hlb
        · exact i1 _ (h2 lb hlb)
        · exact i1 _ (h1 _ hxO)
        · exact (i2 lb hlb).2.1
      · simp only [Array.toList_append, Array.toList_push, List.map_append, List.map_cons,
          List.map_nil]
        refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h3, by simp, fun a ha b hb => ?_⟩, i3,
          fun a ha b hb => ?_⟩
        · simp only [List.mem_singleton] at hb; subst hb
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          exact hxout y hy
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
          have hzT := (i2 z hz).1
          intro hab; subst hab
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha
          rcases ha with ⟨y, hy, hyz⟩ | hxz
          · rw [← hyz, h2 y hy] at hzT; cases hzT
          · rw [hxz, h1 _ hxO] at hzT; cases hzT
      · simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton]
          at hlb
        rcases hlb with (hlb | rfl) | hlb
        · simp [h4 lb hlb hO]
        · simp
        · exact absurd hO (hnO _ (i2 lb hlb).1)
      · simp only [List.mem_append, List.mem_singleton] at hlb
        rcases hlb with hlb | rfl
        · obtain ⟨b', hb, hc, hs⟩ := h5 lb hlb
          exact ⟨b', by simp [hb], hc, fun s hs' => (hs s hs').imp_right
            fun ⟨e, he, he', he''⟩ => ⟨e, he, he', by simp [he'']⟩⟩
        · refine ⟨{ cmds := lb.2.cmds, transfer := lb.2.transfer.withTargets r.2.1.toList, md := lb.2.md },
            by simp, rfl, fun s hs => ?_⟩
          rcases i4 s hs with h | ⟨e, he, he', he''⟩
          · exact .inl ((hmem s).2 (by simpa using h))
          · exact .inr ⟨e, (hmem e).2 (by simpa using he), hnO e he', by simp [he'']⟩
      · simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton]
          at hlb
        rcases hlb with (hlb | rfl) | hlb
        · rcases h6 lb hlb with ⟨b, hb, hc, hs⟩ | hr
          · exact .inl ⟨b, hb, hc, fun s hs' => (hs s hs').imp_right
              fun ⟨a, t, ht, h⟩ => ⟨a, t, ht, by simp [h]⟩⟩
          · exact .inr hr
        · refine .inl ⟨x.2, hxp, rfl, fun s hs => ?_⟩
          rcases i5 s (by simpa using (hmem s).1 hs) with
            h | ⟨h, t, ht, h'⟩
          · exact .inl h
          · exact .inr ⟨hnO s h, t, ht, by simp [h']⟩
        · obtain ⟨h, -, t, ht, h'⟩ := i2 lb hlb
          exact .inr ⟨hnO _ h, x, hxp, t, ht, h'⟩

/-- In the map built by inserting each block's successors, the successors of a label are those
    of its first block in the list, or those of the initial map when no block has it, for distinct
    labels. -/
theorem succMapWith_getD {B : Type} (succs : B → List String) :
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

/-- In a list with distinct keys, a listed key is looked up to its value. -/
theorem lookup_of_mem {B : Type} {blocks : List (String × B)} (hnd : (blocks.map (·.1)).Nodup)
    {l : String} {b : B} (h : (l, b) ∈ blocks) : blocks.lookup l = some b :=
  List.lookup_of_mem_nodup _ hnd _ _ h

/-- The edges of the successor map of a CFG with unique labels are those of its blocks. -/
theorem edge_succMap_iff {P : PureExpr} {q : PCFG P} (hnd : (q.blocks.map (·.1)).Nodup)
    {u v : String} :
    CFG.Edge q.succMap u v ↔ ∃ b, (u, b) ∈ q.blocks ∧ v ∈ b.succs := by
  unfold CFG.Edge PCFG.succMap CFG.succMapWith
  rw [succMapWith_getD _ _ _ _ hnd]
  constructor
  · intro h
    split at h
    · exact ⟨_, List.mem_of_lookup_eq_some ‹_›, h⟩
    · simp at h
  · rintro ⟨b, hb, hv⟩
    rw [lookup_of_mem hnd hb]; exact hv

/-- The keys of the successor map are the labels of the blocks. -/
theorem contains_succMap_iff {P : PureExpr} {q : PCFG P} {u : String} :
    q.succMap.contains u = true ↔ u ∈ q.blocks.map (·.1) := by
  unfold PCFG.succMap CFG.succMapWith
  have hfact : ∀ (L : List (String × PBlock P)) (m : Std.HashMap String (List String)),
      (L.foldl (fun m (lb : String × PBlock P) => m.insert lb.1 lb.2.succs) m).contains u = true ↔
        m.contains u = true ∨ u ∈ L.map (·.1) := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro m
      rw [List.foldl_cons, ih]
      simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, List.map_cons,
        List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h.symm)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h.symm)
        · exact .inr h
  rw [hfact]; simp

/-- How a node of the split CFG projects to a node of `p`: a node of `p` to itself, an edge
    block to its target. -/
@[expose] def Proj {P : PureExpr} (p : PCFG P) (R : List (String × PBlock P)) (v w : String) :
    Prop :=
  (v ∈ p.blocks.map (·.1) ∧ w = v) ∨ (v ∉ p.blocks.map (·.1) ∧ (v, mkBlock [] w w) ∈ R)

/-- Two edge blocks `mkBlock [] t t` are equal only for the same target. -/
private theorem mkBlock_succ_inj {P : PureExpr} {a b : String}
    (h : (mkBlock [] a a : PBlock P) = mkBlock [] b b) : a = b := by
  have hfact := congrArg PBlock.succs h
  simpa [mkBlock, PBlock.succs, TransferCmd.targets] using hfact

section split
variable {P : PureExpr} {p : PCFG P}

/-- One edge of the split CFG projects to a walk of `p` of at most one step, of exactly one from
    a node of `p`. -/
private theorem proj_step (hnd : (p.blocks.map (·.1)).Nodup)
    (hcl : ∀ lb ∈ p.blocks, ∀ s ∈ lb.2.succs, s ∈ p.blocks.map (·.1))
    (hI : OuterInv p p.blocks st) {u v u' : String}
    (he : CFG.Edge (splitCriticalEdges p).succMap u v) (hu : Proj p st.2.toList u u')
    (hst : (splitCriticalEdges p).blocks = st.2.toList) :
    ∃ v', Proj p st.2.toList v v' ∧ CFG.Reaches p.succMap u' v' ∧
      (u ∈ p.blocks.map (·.1) → CFG.Edge p.succMap u' v') := by
  obtain ⟨-, -, h3, -, -, h6⟩ := hI
  rw [edge_succMap_iff (hst ▸ h3), hst] at he
  obtain ⟨b', hb', hv⟩ := he
  have hpE : ∀ {a b : String} (c : PBlock P), (a, c) ∈ p.blocks → b ∈ c.succs →
      CFG.Edge p.succMap a b := fun c hc hb => (edge_succMap_iff hnd).2 ⟨c, hc, hb⟩
  rcases h6 _ hb' with ⟨b, hb, -, hs⟩ | ⟨huO, b0, hb0, t, ht, rfl⟩
  · have huO : u ∈ p.blocks.map (·.1) := List.mem_map_of_mem (f := (·.1)) hb
    obtain rfl : u' = u := hu.elim (·.2) fun h => absurd huO h.1
    rcases hs v hv with h | ⟨hvO, t, ht, hR⟩
    · exact ⟨v, .inl ⟨hcl _ hb v h, rfl⟩, .tail (.refl _) (hpE b hb h), fun _ => hpE b hb h⟩
    · exact ⟨t, .inr ⟨hvO, hR⟩, .tail (.refl _) (hpE b hb ht), fun _ => hpE b hb ht⟩
  · have hv' : v = t := by simpa [mkBlock, PBlock.succs, TransferCmd.targets] using hv
    subst hv'
    obtain rfl : u' = v := by
      rcases hu with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h huO
      · have hfact := (lookup_of_mem h3 h).symm.trans (lookup_of_mem h3 hb')
        exact mkBlock_succ_inj (Option.some.inj hfact)
    exact ⟨u', .inl ⟨hcl _ hb0 _ ht, rfl⟩, .refl _, fun h => absurd h huO⟩

/-- A node of the split CFG reachable from a node that projects to `a'` (`Proj`) projects to a
    node reachable from `a'` in the original CFG, for a CFG with distinct labels whose successors
    are labels. -/
private theorem proj_reaches (hnd : (p.blocks.map (·.1)).Nodup)
    (hcl : ∀ lb ∈ p.blocks, ∀ s ∈ lb.2.succs, s ∈ p.blocks.map (·.1))
    (hI : OuterInv p p.blocks st) (hst : (splitCriticalEdges p).blocks = st.2.toList)
    {a a' b : String} (ha : Proj p st.2.toList a a')
    (h : CFG.Reaches (splitCriticalEdges p).succMap a b) :
    ∃ b', Proj p st.2.toList b b' ∧ CFG.Reaches p.succMap a' b' := by
  induction h using CFG.Reaches.rec_tail with
  | refl => exact ⟨a', ha, .refl _⟩
  | tail _ he ih =>
    obtain ⟨u', hu, hr⟩ := ih
    obtain ⟨v', hv, hr', -⟩ := proj_step hnd hcl hI he hu hst
    exact ⟨v', hv, hr.trans hr'⟩

/-- Splitting critical edges keeps a CFG acyclic from its entry, when every successor is a label
    and the entry is one. -/
theorem split_acyclic (hnd : (p.blocks.map (·.1)).Nodup)
    (hcl : ∀ lb ∈ p.blocks, ∀ s ∈ lb.2.succs, s ∈ p.blocks.map (·.1))
    (hent : p.entry ∈ p.blocks.map (·.1)) (hac : CFG.Acyclic p.succMap p.entry) :
    CFG.Acyclic (splitCriticalEdges p).succMap (splitCriticalEdges p).entry := by
  have hst := splitCriticalEdges_eq p
  generalize hR : p.blocks.foldl (splitBlock p)
      (Std.HashSet.ofList (p.blocks.flatMap fun (l, b) => l :: b.succs), #[])
    = st at hst
  have hI : OuterInv p p.blocks st := hR ▸ outerInv_fold p hnd p.blocks [] _ rfl
    ⟨fun x hx => by
      obtain ⟨b, hb⟩ := by simpa using hx
      simpa using ⟨x, b, hb, .inl rfl⟩, by simp, by simp, by simp, by simp, by simp⟩
  have hb : (splitCriticalEdges p).blocks = st.2.toList := by rw [hst]
  have he : (splitCriticalEdges p).entry = p.entry := by rw [hst]
  rw [he]
  have hO : ∀ z ∈ p.blocks.map (·.1), ∀ w,
      CFG.Reaches (splitCriticalEdges p).succMap p.entry z →
      CFG.Edge (splitCriticalEdges p).succMap z w →
      CFG.Reaches (splitCriticalEdges p).succMap w z → False := by
    intro z hz w h1 h2 h3
    obtain ⟨z', hz', hr⟩ := proj_reaches hnd hcl hI hb (.inl ⟨hent, rfl⟩) h1
    obtain rfl : z' = z := hz'.elim (·.2) fun h => absurd hz h.1
    obtain ⟨w', hw', -, hzw⟩ := proj_step hnd hcl hI h2 (.inl ⟨hz, rfl⟩) hb
    obtain ⟨z'', hz'', hr'⟩ := proj_reaches hnd hcl hI hb hw' h3
    obtain rfl : z'' = z' := hz''.elim (·.2) fun h => absurd hz h.1
    exact hac _ _ hr (hzw hz) hr'
  intro x y h1 h2 h3
  by_cases hx : x ∈ p.blocks.map (·.1)
  · exact hO x hx y h1 h2 h3
  · obtain ⟨-, -, h3', -, -, h6⟩ := hI
    obtain ⟨b', hb', hv⟩ := (edge_succMap_iff (hb ▸ h3')).1 h2
    rw [hb] at hb'
    rcases h6 _ hb' with ⟨b, hbp, -⟩ | ⟨-, b0, hb0, t, ht, rfl⟩
    · exact hx (List.mem_map_of_mem (f := (·.1)) hbp)
    · have hv' : y = t := by simpa [mkBlock, PBlock.succs, TransferCmd.targets] using hv
      subst hv'
      rcases CFG.Reaches.head h3 with rfl | ⟨c, hc, hr⟩
      · exact hx (hcl _ hb0 _ ht)
      · exact hO _ (hcl _ hb0 _ ht) c (h1.tail h2) hc (hr.tail h2)
end split

section marks
open CFG.Kosaraju

/-- A reversed neighbour in `predsOf succs rpo` is a node of `rpo`. -/
private theorem predsOf_sub (succs : Std.HashMap String (List String)) (rpo : List String)
    {u s : String} (h : u ∈ (predsOf succs rpo).getD s []) : u ∈ rpo := by
  unfold predsOf at h
  have hm := (edgeFold_mem (fun l => succs.getD l []) (rpo.map fun l => (l, l)) ∅ u s).1
    (by rw [List.foldl_map]; exact h)
  rcases hm with h | ⟨b, hb, -⟩
  · simp at h
  · obtain ⟨l, hl, he⟩ := List.mem_map.1 hb
    cases he; exact hl

/-- Pushing neighbours that satisfy `S` onto a work list that does keeps a work list whose
    nodes satisfy `S`. -/
private theorem pushStep_fold_sub (S : String → Prop) :
    ∀ (L : List String) (st : Std.HashSet String × List String), (∀ x ∈ L, S x) →
      (∀ x ∈ st.2, S x) → ∀ x ∈ (L.foldl pushStep st).2, S x
  | [], _, _, h => h
  | a :: L, st, hL, h => by
    rw [List.foldl_cons]
    refine pushStep_fold_sub S L _ (fun x hx => hL x (by simp [hx])) ?_
    unfold pushStep
    split
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hL _ (by simp)
      · exact h x hx
    · exact h

/-- The flood adds to a component only nodes satisfying `S`, when every reversed neighbour
    satisfies `S` and so do the component and the work list it starts from. -/
private theorem floodGo_sub (preds : Std.HashMap String (List String)) (S : String → Prop)
    (hp : ∀ u v, v ∈ preds.getD u [] → S v) :
    ∀ (n : Nat) (st : Std.HashSet String × List String × List String),
      (∀ x ∈ st.2.1, S x) → (∀ x ∈ st.2.2, S x) → ∀ x ∈ (floodGo preds n st).2.1, S x
  | 0, _, h, _ => h
  | _ + 1, (_, _, []), h, _ => h
  | n + 1, (a, c, u :: rest), h1, h2 => by
    simp only [floodGo]
    refine floodGo_sub preds S hp n _ (fun x hx => ?_)
      (pushStep_fold_sub S _ _ (fun v hv => hp u v hv) fun x hx => h2 x (by simp [hx]))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2 _ (by simp)
    · exact h1 x hx

/-- A node marked after marking over `L` was marked before or is a node of `L`. -/
private theorem markStep_fold_sub (succs : Std.HashMap String (List String)) (comp : List String) :
    ∀ (L : List String) (oc : Std.HashSet String) (x : String),
      (L.foldl (markStep succs comp) oc).contains x = true → oc.contains x = true ∨ x ∈ L
  | [], _, _, h => .inl h
  | u :: L, oc, x, h => by
    rw [List.foldl_cons] at h
    rcases markStep_fold_sub succs comp L _ x h with h | h
    · by_cases hc : u = x
      · exact .inr (by simp [hc])
      · refine .inl ?_
        unfold markStep at h
        rw [apply_ite (fun s : Std.HashSet String => s.contains x),
          Std.HashSet.contains_insert] at h
        simpa [hc] using h
    · exact .inr (by simp [h])

/-- A node marked after the component pass over roots satisfying `S` was marked before or
    satisfies `S`, when every reversed neighbour satisfies `S`. -/
private theorem rootStep_fold_sub (succs preds : Std.HashMap String (List String)) (fuel : Nat)
    (S : String → Prop) (hp : ∀ u v, v ∈ preds.getD u [] → S v) :
    ∀ (L : List String) (st : Std.HashSet String × Std.HashSet String) (x : String),
      (∀ y ∈ L, S y) → (L.foldl (rootStep succs preds fuel) st).2.contains x = true →
      st.2.contains x = true ∨ S x
  | [], _, _, _, h => .inl h
  | r :: L, st, x, hL, h => by
    rw [List.foldl_cons] at h
    rcases rootStep_fold_sub succs preds fuel S hp L _ x (fun y hy => hL y (by simp [hy])) h with
      h | h
    · unfold rootStep at h
      split at h
      · exact .inl h
      · rcases markStep_fold_sub succs _ _ _ x h with h | h
        · exact .inl h
        · exact .inr (floodGo_sub preds S hp fuel _ (by simp)
            (by simpa using hL r (by simp)) x h)
    · exact .inr h

/-- A label `cycleLabelsWith` marks from `r` is a key of `succs`. -/
private theorem cycleLabelsWith_key {succs : Std.HashMap String (List String)} {r x : String}
    (h : (CFG.cycleLabelsWith succs [r]).contains x = true) : succs.contains x = true := by
  rw [cycleLabelsWith_eq] at h
  by_cases hr : succs.contains r = true
  · have hmem := CFG.reversePostorderFrom_mem_iff hr
    rcases rootStep_fold_sub succs _ _ (· ∈ CFG.reversePostorderFrom succs [r])
      (fun _ _ hv => predsOf_sub succs _ hv) _ (∅, ∅) x (fun _ h => h) h with h | h
    · simp at h
    · exact ((hmem x).1 h).1
  · rw [CFG.reversePostorderFrom_of_not_contains (by simpa using hr)] at h
    simp at h

/-- **`cycleLabelsWith` is sound**, keys only: when it marks no key of `succs` from the root
    `r`, no node reachable from `r` lies on a cycle. -/
theorem acyclic_of_cycleLabelsWith_keys {succs : Std.HashMap String (List String)} {r : String}
    (h : ∀ x, succs.contains x = true → (CFG.cycleLabelsWith succs [r]).contains x = false) :
    CFG.Acyclic succs r :=
  acyclic_of_cycleLabelsWith fun x => Bool.eq_false_iff.2 fun hc =>
    absurd (h x (cycleLabelsWith_key hc)) (by simp [hc])

end marks

section bfs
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

/-- The successor loop of one frontier label `u` keeps `RoundSpec`, with the successors of `u`
    added to those already visited: the visited set still contains `V` and every visited
    successor, each node of the next frontier is a successor of the frontier newly visited, and
    every visited node is in `V` or in the next frontier. -/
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

/-- One round of the breadth-first search satisfies `RoundSpec`: the new visited set adds to
    `V` the successors of the frontier `F`, and the next frontier lists the added ones. -/
private theorem round_spec (succs : Std.HashMap String (List String)) (V : Std.HashSet String)
    (F : List String) :
    RoundSpec succs V F (F.flatMap fun u => succs.getD u [])
      (Id.run (forIn F (V, ([] : List String)) (bfsOuter succs))).1
      (Id.run (forIn F (V, ([] : List String)) (bfsOuter succs))).2 := by
  have hfact := forIn_id_inv (fun pre (st : Std.HashSet String × List String) =>
    RoundSpec succs V F (pre.flatMap fun u => succs.getD u []) st.1 st.2) (bfsOuter succs) F []
    (V, []) ⟨fun _ h => h, by simp, by simp, fun _ h => .inl h⟩ ?_
  · simpa using hfact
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
    · have hfact := ih hx
      cases hSa : S.contains a <;> cases hS'a : S'.contains a
      · simpa using hfact
      · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
      · exact absurd (h a hSa) (by simp [hS'a])
      · simp only [ite_true, List.length_cons]; omega

/-- The invariant of the rounds of the breadth-first search from `e`, after `k` rounds, with the
    visited set `V` and the frontier `F`; `L` lists every label with a successor. -/
private def BfsInv (succs : Std.HashMap String (List String)) (e : String) (L : List String)
    (k : Nat) (V : Std.HashSet String) (F : List String) : Prop :=
  (∀ x, V.contains x = Bool.true → ReflTrans (CFG.Edge succs) e x) ∧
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
  have hfact := forIn_id_inv (fun pre (st : Std.HashSet String × List String) =>
    BfsInv succs e L pre.length st.1 st.2) (bfsRound succs) (List.range' 0 fuel) []
    (Std.HashSet.ofList (succs.getD e []), succs.getD e []) ?_ ?_
  · simpa using hfact
  · refine ⟨fun x hx => ?_, fun x hx => by simp [hx], fun u hu => .inl ?_, fun s hs => by simp [hs],
      fun ⟨u, hu, hne⟩ => ?_⟩
    · simp only [Std.HashSet.contains_ofList, List.elem_eq_mem, decide_eq_true_eq] at hx
      exact .step _ _ _ hx (.refl _)
    · simpa using hu
    · have h0 : cntIn L ∅ = 0 := by simp [cntIn]
      have hfact := cntIn_lt (L := L) (S := ∅) (S' := Std.HashSet.ofList (succs.getD e []))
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
      have hfact := cntIn_lt r1 (hL u hne) hV hV'
      simp only [List.length_append, List.length_singleton]
      dsimp only [Id.run] at *
      omega

/-- The breadth-first search visits every label a walk from `e` reaches, when it runs for as
    many rounds as there are labels with a successor, listed without repeats. -/
theorem bfs_complete (succs : Std.HashMap String (List String)) (e : String)
    (L : List String) (hL : ∀ u, succs.getD u [] ≠ [] → u ∈ L) {v : String}
    (hv : ReflTrans (CFG.Edge succs) e v) :
    v = e ∨ (CFG.reachableSetFromSuccsWith succs L.length e).contains v = Bool.true := by
  rw [reachableSetFromSuccsWith_eq]
  obtain ⟨-, -, h3, h4, h5⟩ := bfs_inv succs e L hL L.length
  generalize (Id.run (forIn (List.range' 0 L.length) _ (bfsRound succs))) = st at h3 h4 h5 ⊢
  obtain ⟨V, F⟩ := st
  have hdead : ∀ u ∈ F, succs.getD u [] = [] := by
    intro u hu
    refine Classical.byContradiction fun hne => ?_
    have hfact := h5 ⟨u, hu, hne⟩
    have hle : cntIn L V ≤ L.length := List.length_filter_le _ _
    dsimp only at hfact
    omega
  have key : ∀ a, (a = e ∨ V.contains a = Bool.true) → ∀ b, ReflTrans (CFG.Edge succs) a b →
      b = e ∨ V.contains b = Bool.true := by
    intro a ha b hab
    induction hab with
    | refl => exact ha
    | step x y z hxy _ ih =>
      refine ih (.inr ?_)
      rcases ha with rfl | hx
      · exact h4 y hxy
      · rcases h3 x hx with hF | hs
        · simp [CFG.Edge, hdead x hF] at hxy
        · exact hs y hxy
  exact key e (.inl rfl) v hv

end bfs

/-- When the duplicate-label loop over `L` from the seen set `seen` finds no repeat, no key of `L`
    is in `seen` and the keys of `L` are distinct. -/
private theorem repeatedLabel_loop {B : Type} :
    ∀ (L : List (String × B)) (seen : Std.HashSet String),
    (forIn (m := Id) L ((none : Option (Option String)), seen) fun x s =>
      if s.snd.contains x.fst = true then pure (ForInStep.done (some (some x.fst), s.snd))
      else pure (ForInStep.yield (none, s.snd.insert x.fst))).1.bind id = none →
    (∀ y ∈ L.map (·.1), seen.contains y = false) ∧ (L.map (·.1)).Nodup
  | [], _, _ => by simp
  | x :: L, seen, h => by
    rw [List.forIn_cons] at h
    by_cases hc : seen.contains x.1 = true
    · simp only [hc, ↓reduceIte, Std.HashSet.contains_iff_mem, pure_bind, Option.bind_eq_none_iff,
        id_eq] at h
      exact absurd (h _ rfl) (by simp)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := repeatedLabel_loop L _ h
      refine ⟨fun y hy => ?_, List.nodup_cons.2 ⟨fun hx => by simpa using h1 _ hx, h2⟩⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · simpa using hc
      · have hfact := h1 y hy
        rw [Std.HashSet.contains_insert] at hfact
        simp_all
/-- A CFG whose label check `repeatedLabel?` passes has distinct labels. -/
theorem nodup_of_repeatedLabel {P : PureExpr} {p : PCFG P} (h : p.repeatedLabel? = none) :
    (p.blocks.map (·.1)).Nodup := by
  unfold PCFG.repeatedLabel? at h
  simp only [Id.run] at h
  refine (repeatedLabel_loop p.blocks ∅ ?_).2
  revert h
  generalize (forIn (m := Id) p.blocks _ _) = r
  rcases r with ⟨_ | _ | _, _⟩ <;> simp [Option.bind]

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- A walk along the blocks of `bm` from `entry` to the start of `l`, through the blocks `π`. -/
inductive QWalk {P : PureExpr} (bm : Std.HashMap String (PBlock P)) (entry : String) :
    List String → String → Prop
  | nil : QWalk bm entry [] entry
  | snoc {π m l b} : QWalk bm entry π m → bm.get? m = some b → l ∈ b.succs →
      QWalk bm entry (π ++ [m]) l

/-- A feasible path of the passive CFG is a walk along its successors (`QWalk`). -/
theorem QWalk.of_feasPath {F : Expression.Factory} {σ : SemanticStore Expression}
    {bm : Std.HashMap String (PBlock Expression)} {entry : String} {π : List String} {l : String}
    (h : FeasPath F σ bm entry π l) : QWalk bm entry π l := by
  induction h with
  | nil => exact .nil
  | snoc _ hb _ hl ih => exact .snoc ih hb hl

/-- A key found after inserting the pairs of `L` into `m` maps to a value of `L` or of `m`. -/
private theorem foldl_insert_get {B : Type} :
    ∀ (L : List (String × B)) (m : Std.HashMap String B) (k : String) (b : B),
      (L.foldl (fun m (x : String × B) => m.insert x.1 x.2) m).get? k = some b →
      (k, b) ∈ L ∨ m.get? k = some b
  | [], _, _, _, h => .inr h
  | x :: L, m, k, b, h => by
    rw [List.foldl_cons] at h
    rcases foldl_insert_get L _ k b h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i he; cases h; cases beq_iff_eq.1 he; exact .inl (by simp)
      · exact .inr (by rwa [Std.HashMap.get?_eq_getElem?])

/-- Inserting the pairs of `L` does not change the lookup of a key that `L` does not have. -/
private theorem foldl_insert_get_of_not_mem {B : Type} :
    ∀ (L : List (String × B)) (m : Std.HashMap String B) (k : String), k ∉ L.map (·.1) →
      (L.foldl (fun m (x : String × B) => m.insert x.1 x.2) m).get? k = m.get? k
  | [], _, _, _ => rfl
  | x :: L, m, k, h => by
    rw [List.foldl_cons, foldl_insert_get_of_not_mem L _ k (fun h' => h (by simp [h'])),
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.get?_eq_getElem?]
    have hfact : (x.1 == k) = false := by simpa using fun he : x.1 = k => h (by simp [he])
    simp [hfact]

/-- Inserting the pairs of `L`, whose keys are distinct, maps each key of `L` to its value. -/
theorem foldl_insert_get_of_mem {B : Type} :
    ∀ (L : List (String × B)) (m : Std.HashMap String B) (k : String) (b : B),
      (L.map (·.1)).Nodup → (k, b) ∈ L →
      (L.foldl (fun m (x : String × B) => m.insert x.1 x.2) m).get? k = some b
  | [], _, _, _, _, h => by cases h
  | x :: L, m, k, b, hnd, h => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with rfl | h
    · rw [foldl_insert_get_of_not_mem L _ _ hnd.1]; simp
    · exact foldl_insert_get_of_mem L _ k b hnd.2 h

/-- A block found in the block map of a CFG is one of its blocks. -/
theorem blockMap_get {P : PureExpr} {q : PCFG P} {k : String} {b : PBlock P} :
    q.blockMap.get? k = some b → (k, b) ∈ q.blocks := fun h =>
  (foldl_insert_get q.blocks {} k b h).resolve_right (by simp)

/-- In a CFG with distinct labels, the block map finds every block under its label. -/
theorem blockMap_get_of_mem {P : PureExpr} {q : PCFG P} (hnd : (q.blocks.map (·.1)).Nodup)
    {k : String} {b : PBlock P} (h : (k, b) ∈ q.blocks) : q.blockMap.get? k = some b :=
  foldl_insert_get_of_mem q.blocks {} k b hnd h

/-- In a list without repeats split as `pre ++ l :: rest`, a node listed before `l` is in
    `pre`. -/
theorem mem_pre_of_idxOf {l m : String} {pre rest : List String}
    (hnd : (pre ++ l :: rest).Nodup)
    (hlt : (pre ++ l :: rest).idxOf m < (pre ++ l :: rest).idxOf l) : m ∈ pre := by
  have hl : l ∉ pre := fun h => (List.nodup_append.1 hnd).2.2 l h l (by simp) rfl
  refine Classical.byContradiction fun hmp => ?_
  rw [List.idxOf_append, List.idxOf_append, ite_eq_right hl, ite_eq_right hmp] at hlt
  simp at hlt
  omega

section glue
variable {P : PureExpr} [ToString P.Ident] [HasIdent P] [HasFvar P] [HasFvars P] [HasSubstFvar P]
  [HasBool P] [HasInt P] [HasIntOps P]

/-- What `passifyWith` returns when it succeeds: the passification of the split CFG, after the
    label and cycle checks passed. -/
theorem passifyWith_ok {p : PCFG P} {inline : P.Ty → Bool} {sameDef : P.Expr → P.Expr → Bool}
    {dbu : Bool} {nm : Naming} {pq : Passified P}
    (h : passifyWith p inline sameDef dbu nm = .ok pq) :
    p.repeatedLabel? = none ∧ reachableCycleLabels p = [] ∧
    pq = (let q := splitCriticalEdges p
      let order := topoOrder q
      let blocks := q.blockMap
      let preds := q.predMap
      let idom := CFG.computeIdomsDag order preds q.entry
      let st := order.foldl
        (passifyLabel nm (collectTypes q) inline sameDef dbu blocks preds idom)
        { counter := 1, exits := {}, counters := {}, bodies := {} }
      let sm : Std.HashMap String P.Expr :=
        st.inlined.foldl (fun sm (v, e) => sm.insert (toString v) (substInlined sm e)) {}
      let body := fun (l : String) =>
        let cs := (st.bodies.getD l #[]).toList
        if sm.isEmpty then cs else cs.map (Cmd.substInlined sm)
      { cfg := { entry := q.entry,
                 blocks := order.filterMap fun l => (blocks.get? l).map fun b =>
                   (l, { b with cmds := body l }) },
        order, preds, idom, choices := st.choices }) := by
  unfold passifyWith at h
  split at h
  · cases h
  · rename_i hr
    dsimp only at h
    split at h
    · cases h
    · rename_i hc
      refine ⟨?_, by simpa using hc, ?_⟩
      · cases hq : p.repeatedLabel? with
        | none => rfl
        | some l => exact absurd hq (hr l)
      · cases h; rfl

end glue

section dag
variable {P : PureExpr}

/-- The split CFG's invariant, with its blocks as the output. -/
theorem split_outerInv {p : PCFG P} (hnd : (p.blocks.map (·.1)).Nodup) :
    ∃ T, OuterInv p p.blocks (T, (splitCriticalEdges p).blocks.toArray) := by
  have hst := splitCriticalEdges_eq p
  have hI := outerInv_fold p hnd p.blocks []
      (Std.HashSet.ofList (p.blocks.flatMap fun (l, b) => l :: b.succs), #[]) rfl
    ⟨fun x hx => by
      obtain ⟨b, hb⟩ := by simpa using hx
      simpa using ⟨x, b, hb, .inl rfl⟩, by simp, by simp, by simp, by simp, by simp⟩
  rw [hst]
  exact ⟨_, by simpa using hI⟩

/-- The predecessor map of a CFG holds exactly its edges. -/
theorem predMap_iff {q : PCFG P} {u v : String} :
    u ∈ q.predMap.getD v [] ↔ ∃ b, (u, b) ∈ q.blocks ∧ v ∈ b.succs :=
  predMapWith_mem _ _ _ _

/-- In a CFG with distinct labels, a node reachable from `a` is reached by a walk along the
    predecessor map from `a`. -/
theorem walkTo_of_reaches {q : PCFG P} (hnd : (q.blocks.map (·.1)).Nodup) {a x : String}
    (h : CFG.Reaches q.succMap a x) : ∃ π, CFG.Idom.WalkTo q.predMap a π x := by
  induction h using CFG.Reaches.rec_tail with
  | refl => exact ⟨[], .nil⟩
  | tail _ he ih =>
    obtain ⟨π, hπ⟩ := ih
    exact ⟨_, .snoc hπ (predMap_iff.2 ((edge_succMap_iff hnd).1 he))⟩

/-- In a CFG with distinct labels, a walk along the predecessor map from `a` ends at a node
    reachable from `a`. -/
theorem reaches_of_walkTo {q : PCFG P} (hnd : (q.blocks.map (·.1)).Nodup) {a x : String}
    {π : List String} (h : CFG.Idom.WalkTo q.predMap a π x) : CFG.Reaches q.succMap a x := by
  induction h with
  | nil => exact .refl _
  | snoc _ hu ih => exact .tail ih ((edge_succMap_iff hnd).2 (predMap_iff.1 hu))

/-- The reverse postorder of an acyclic graph from a key `r` starts at `r`. -/
theorem rpo_head {succs : Std.HashMap String (List String)} {r : String}
    (hr : succs.contains r = true) (hac : CFG.Acyclic succs r) :
    ∃ rest, CFG.reversePostorderFrom succs [r] = r :: rest := by
  have hnd := CFG.reversePostorderFrom_nodup hr
  have hmem := CFG.reversePostorderFrom_mem_iff hr
  have htopo := CFG.reversePostorderFrom_topo hr hac
  generalize hO : CFG.reversePostorderFrom succs [r] = order at hnd hmem htopo
  rcases order with _ | ⟨a, rest⟩
  · exact absurd ((hmem r).2 ⟨hr, .refl _⟩) (by simp)
  · refine ⟨rest, ?_⟩
    obtain ⟨-, hra⟩ := (hmem a).1 (by simp)
    obtain ⟨ls, hw⟩ := hra
    cases hw with
    | refl => rfl
    | step hw he =>
      rename_i u _
      have hu := (hmem u).2 ⟨CFG.contains_of_edge he, _, hw⟩
      have hfact := (htopo u hu _ he ((hmem _).1 (by simp)).1).2
      simp at hfact

/-- **The graph facts of passification**, on a split CFG `q` with unique labels, every successor
    a label, the entry a label, and acyclic from the entry, for any block map `bm` whose blocks
    are blocks of `q` (up to their commands) at labels of the order: the order lists its labels
    once each, each after every block of `bm` that jumps to it; the predecessor map holds every
    edge of `bm`; every walk through `bm` from the entry passes through the immediate dominator
    of its end, and its blocks are ancestors of its end. -/
theorem dag_graph (q : PCFG P) (hnd : (q.blocks.map (·.1)).Nodup)
    (hcl : ∀ lb ∈ q.blocks, ∀ s ∈ lb.2.succs, s ∈ q.blocks.map (·.1))
    (hent : q.entry ∈ q.blocks.map (·.1)) (hac : CFG.Acyclic q.succMap q.entry)
    (bm : Std.HashMap String (PBlock P))
    (hbm : ∀ m b, bm.get? m = some b → m ∈ topoOrder q ∧
      ∃ b0, (m, b0) ∈ q.blocks ∧ b.succs = b0.succs) :
    (topoOrder q).Nodup ∧
    (∀ pre l rest, pre ++ l :: rest = topoOrder q → ∀ m b, bm.get? m = some b →
      l ∈ b.succs → m ∈ pre) ∧
    (∀ m b l, bm.get? m = some b → l ∈ b.succs → m ∈ q.predMap.getD l []) ∧
    (∀ l b, bm.get? l = some b → l ∈ topoOrder q) ∧
    (∀ π l, QWalk bm q.entry π l → l ≠ q.entry →
      (CFG.computeIdomsDag (topoOrder q) q.predMap q.entry).getD l q.entry ∈ π) ∧
    (∀ π l, QWalk bm q.entry π l → ∀ m ∈ π ++ [l], (ancestorsOf q.predMap l).contains m) := by
  have hr : q.succMap.contains q.entry = true := contains_succMap_iff.2 hent
  have hnd' := CFG.reversePostorderFrom_nodup hr
  have hmem := CFG.reversePostorderFrom_mem_iff hr
  have htopo := CFG.reversePostorderFrom_topo hr hac
  obtain ⟨rest0, hhead⟩ := rpo_head hr hac
  unfold topoOrder
  have hedge : ∀ {m b l}, bm.get? m = some b → l ∈ b.succs →
      ∃ b0, (m, b0) ∈ q.blocks ∧ l ∈ b0.succs := fun hb hl => by
    obtain ⟨-, b0, hb0, he⟩ := hbm _ _ hb
    exact ⟨b0, hb0, he ▸ hl⟩
  have hpred : ∀ {m b l}, bm.get? m = some b → l ∈ b.succs → m ∈ q.predMap.getD l [] :=
    fun hb hl => predMap_iff.2 (hedge hb hl)
  have hreach : ∀ {π l}, QWalk bm q.entry π l → CFG.Reaches q.succMap q.entry l := by
    intro π l h
    induction h with
    | nil => exact .refl _
    | snoc _ hb hl ih => exact .tail ih ((edge_succMap_iff hnd).2 (hedge hb hl))
  have hinord : ∀ {π l}, QWalk bm q.entry π l → l ≠ q.entry →
      l ∈ CFG.reversePostorderFrom q.succMap [q.entry] := by
    intro π l h hne
    cases h with
    | nil => exact absurd rfl hne
    | snoc h' hb hl =>
      obtain ⟨b0, hb0, hl0⟩ := hedge hb hl
      exact (hmem l).2 ⟨contains_succMap_iff.2 (hcl _ hb0 _ hl0), hreach (.snoc h' hb hl)⟩
  refine ⟨hnd', fun pre l rest hpl m b hb hl => ?_, fun m b l hb hl => hpred hb hl,
    fun l b hb => by simpa [topoOrder] using (hbm l b hb).1, fun π l hw hne => ?_,
    fun π l hw m hm => ?_⟩
  · obtain ⟨b0, hb0, hl0⟩ := hedge hb hl
    have hmo : m ∈ CFG.reversePostorderFrom q.succMap [q.entry] := by
      simpa [topoOrder] using (hbm m b hb).1
    have hlt := (htopo m hmo l ((edge_succMap_iff hnd).2 ⟨b0, hb0, hl0⟩)
      (contains_succMap_iff.2 (hcl _ hb0 _ hl0))).2
    rw [← hpl] at hmo hlt hnd'
    exact mem_pre_of_idxOf hnd' hlt
  · have hlo := hinord hw hne
    have htree := CFG.Idom.computeIdomsDag_tree hhead hnd'
      (fun x hx => walkTo_of_reaches hnd ((hmem x).1 hx).2)
      (fun pre l' post hp u π' hw' hu => by
        obtain ⟨b0, hb0, hl0⟩ := predMap_iff.1 hu
        have huo := (hmem u).2 ⟨contains_succMap_iff.2 (List.mem_map_of_mem (f := (·.1)) hb0),
          reaches_of_walkTo hnd hw'⟩
        have hl'o : l' ∈ CFG.reversePostorderFrom q.succMap [q.entry] := by simp [← hp]
        have hlt := (htopo u huo l' ((edge_succMap_iff hnd).2 ⟨b0, hb0, hl0⟩)
          (contains_succMap_iff.2 (hcl _ hb0 _ hl0))).2
        rw [← hp] at huo hlt hnd'
        exact mem_pre_of_idxOf hnd' hlt)
    generalize hI : CFG.computeIdomsDag (CFG.reversePostorderFrom q.succMap [q.entry]) q.predMap
      q.entry = idom at htree
    obtain ⟨-, hne'⟩ := htree.1 l hlo hne
    have hdom := (htree.2 l hlo (idom.getD l l)).1 (.up hne (.refl _))
    have hgd : idom.getD l q.entry = idom.getD l l := by
      simp only [Std.HashMap.getD_eq_getD_getElem?] at hne' ⊢
      cases h : idom[l]? with
      | none => rw [h] at hne'; exact absurd rfl hne'
      | some v => rfl
    rw [hgd]
    have hwt : CFG.Idom.WalkTo q.predMap q.entry π l := by
      clear hgd hdom hne' hlo hne
      induction hw with
      | nil => exact .nil
      | snoc _ hb hl ih => exact .snoc ih (hpred hb hl)
    exact hdom.elim (fun h => absurd h hne') fun h => h π hwt
  · have hback : ∀ {π l}, QWalk bm q.entry π l → ∀ m ∈ π,
        ReflTrans (CFG.Edge q.predMap) l m := by
      intro π l h
      induction h with
      | nil => intro m hm; cases hm
      | snoc _ hb hl ih =>
        intro m hm
        rcases List.mem_append.1 hm with hm | hm
        · exact .step _ _ _ (hpred hb hl) (ih m hm)
        · rcases List.mem_singleton.1 hm with rfl
          exact .step _ _ _ (hpred hb hl) (.refl _)
    unfold ancestorsOf
    rw [Std.HashSet.contains_insert]
    rcases List.mem_append.1 hm with hm | hm
    · have hb := bfs_complete q.predMap l (q.predMap.keys ++ [l]) (fun u hu => by
        refine List.mem_append_left _ (Std.HashMap.mem_keys.2 ?_)
        refine Std.HashMap.mem_iff_contains.2 (Classical.byContradiction fun hc => hu ?_)
        rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_eq_none (by simpa using hc)]
        rfl) (hback hw m hm)
      rw [List.length_append, Std.HashMap.length_keys, List.length_singleton] at hb
      rcases hb with rfl | hb
      · simp
      · simp [hb]
    · simp [List.mem_singleton.1 hm]

/-- The labels of `p` are labels of the split CFG, and when every successor of `p` is a label of
    `p`, every successor of the split CFG is a label of it. -/
theorem split_labels {p : PCFG P} {T : Std.HashSet String}
    (hI : OuterInv p p.blocks (T, (splitCriticalEdges p).blocks.toArray)) :
    (∀ x ∈ p.blocks.map (·.1), x ∈ (splitCriticalEdges p).blocks.map (·.1)) ∧
    ((∀ lb ∈ p.blocks, ∀ s ∈ lb.2.succs, s ∈ p.blocks.map (·.1)) →
      ∀ lb ∈ (splitCriticalEdges p).blocks, ∀ s ∈ lb.2.succs,
        s ∈ (splitCriticalEdges p).blocks.map (·.1)) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := hI
  simp only at h5 h6
  have hO : ∀ x ∈ p.blocks.map (·.1), x ∈ (splitCriticalEdges p).blocks.map (·.1) := by
    intro x hx
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', hb', -⟩ := h5 lb hlb
    exact List.mem_map_of_mem (f := (·.1)) hb'
  refine ⟨hO, fun hcl lb hlb s hs => ?_⟩
  rcases h6 lb hlb with ⟨b, hb, -, hss⟩ | ⟨-, b0, hb0, t, ht, he⟩
  · rcases hss s hs with h | ⟨-, t, -, hR⟩
    · exact hO s (hcl _ hb s h)
    · exact List.mem_map_of_mem (f := (·.1)) hR
  · rw [he] at hs
    have hfact : s = t := by simpa [mkBlock, PBlock.succs, TransferCmd.targets] using hs
    exact hO s (hfact ▸ hcl _ hb0 t ht)

end dag

section final
variable {P : PureExpr} [ToString P.Ident] [HasIdent P] [HasFvar P] [HasFvars P] [HasSubstFvar P]
  [HasBool P] [HasInt P] [HasIntOps P]

/-- **The graph facts of a successful passification** (`dag_graph` for the passive CFG), for a
    CFG whose every successor is a label and whose entry is a label. -/
theorem passifyWith_graph {p : PCFG P} {inline : P.Ty → Bool}
    {sameDef : P.Expr → P.Expr → Bool} {dbu : Bool} {nm : Naming} {pq : Passified P}
    (h : passifyWith p inline sameDef dbu nm = .ok pq)
    (hcl : ∀ lb ∈ p.blocks, ∀ s ∈ lb.2.succs, s ∈ p.blocks.map (·.1))
    (hent : p.entry ∈ p.blocks.map (·.1)) :
    pq.order.Nodup ∧
    (∀ pre l rest, pre ++ l :: rest = pq.order → ∀ m b, pq.cfg.blockMap.get? m = some b →
      l ∈ b.succs → m ∈ pre) ∧
    (∀ m b l, pq.cfg.blockMap.get? m = some b → l ∈ b.succs → m ∈ pq.preds.getD l []) ∧
    (∀ l b, pq.cfg.blockMap.get? l = some b → l ∈ pq.order) ∧
    (∀ π l, QWalk pq.cfg.blockMap pq.cfg.entry π l → l ≠ pq.cfg.entry →
      pq.idom.getD l pq.cfg.entry ∈ π) ∧
    (∀ π l, QWalk pq.cfg.blockMap pq.cfg.entry π l → ∀ m ∈ π ++ [l],
      (ancestorsOf pq.preds l).contains m) := by
  obtain ⟨hrl, hcyc, rfl⟩ := passifyWith_ok h
  have hnd := nodup_of_repeatedLabel hrl
  have hac : CFG.Acyclic p.succMap p.entry := by
    refine acyclic_of_cycleLabelsWith_keys fun x hx => Bool.eq_false_iff.2 fun hm => ?_
    have hxO := contains_succMap_iff.1 hx
    have hfact : x ∈ reachableCycleLabels p := by
      unfold reachableCycleLabels; exact List.mem_filter.2 ⟨hxO, hm⟩
    rw [hcyc] at hfact; cases hfact
  obtain ⟨T, hI⟩ := split_outerInv (P := P) hnd
  have hqnd : ((splitCriticalEdges p).blocks.map (·.1)).Nodup := by
    simpa using hI.2.2.1
  obtain ⟨hO, hqcl⟩ := split_labels hI
  have hqe : (splitCriticalEdges p).entry = p.entry := by rw [splitCriticalEdges_eq]
  have hqac := split_acyclic hnd hcl hent hac
  refine dag_graph (splitCriticalEdges p) hqnd (hqcl hcl) (hqe ▸ hO _ hent) hqac _ ?_
  intro m b hb
  have hmem := blockMap_get hb
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at hmem
  obtain ⟨l, hl, b0, hb0, rfl, rfl⟩ := hmem
  exact ⟨hl, b0, blockMap_get hb0, rfl⟩

end final

/-- **The definitional obligations are sound for the passive CFG** (`defObligations_claim`), with
    its graph hypotheses discharged, for a CFG whose every successor is a label and whose entry is
    a label. -/
theorem defObligations_claim_closed {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {naming : Naming}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true naming = .ok vc)
    (hcl : ∀ lb ∈ p.blocks, ∀ s ∈ lb.2.succs, s ∈ p.blocks.map (·.1))
    (hent : p.entry ∈ p.blocks.map (·.1)) :
    ∃ pq, passifyWith p inline sameDef true naming = .ok pq ∧
    ∀ {F : Expression.Factory} {σ : SemanticStore Expression},
      WellFormedSemanticEvalVar (P := Expression) F → WellFormedStore σ F →
      BoolConnectivesResolved F →
      (∀ l ∈ pq.order, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CondBool F σ c) →
      DefsSat F σ vc.defs → (∀ o ∈ vc.obligations, DefsSat F σ o.goalDefs) →
      ∀ x ∈ p.blocks, ∀ qb, pq.cfg.blockMap.get? x.1 = some qb →
      ∀ π, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π x.1 →
      ∀ cs₁ c cs₂, qb.cmds = cs₁ ++ c :: cs₂ → AssumesHold F σ cs₁ → CheckFails F σ c →
      ∃ (j : Nat) (o : DefObligation Expression), vc.obligations[j]? = some o ∧ ObFor o c ∧
        EvB F σ o.facts true ∧ EvB F σ o.pre true ∧ EvB F σ o.goal o.isCover := by
  obtain ⟨pq, hpq, hcl'⟩ := defObligations_claim h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := passifyWith_graph hpq hcl hent
  refine ⟨pq, hpq, fun hV hσ hBC hcb hD hgd x hx qb hq π hp => hcl' hV hσ hBC g1 g2 g3 g4
    (fun π l hp hne => g5 π l (.of_feasPath hp) hne) hcb hD hgd x hx qb hq π hp
    (fun _ m hm => g6 π _ (.of_feasPath hp) m hm)⟩

end
end Core.PassiveVC
