/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Step
public import Strata.Languages.Core.PathExplorerFresh
public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.Triple
public import Strata.Languages.Core.Interpreter
public import Strata.Transform.DefInlineRewriteCorrect
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.StateMProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! # The path explorer's tree under one step

The facts about the tree that the loop invariant of `TreeRun.TreeAny` is built from. Trees agree
up to the nodes' statuses (`Strip`). A step of one outcome adds the outcome's obligations to the
path's node; a step of several adds one child per outcome, starting at the outcome's point, with
the outcome's obligations. For a step whose outcomes record nothing when there are several,
`placeInTree` keeps the tree `TreeShaped` and puts each target at a leaf whose last point the
target's extends (`placeInTree_shape`); its nodes are the tree's or start at an outcome's
point (`placeInTree_content`), and it keeps the start of every node (`placeInTree_start_lt`). A
tree whose obligations are each replaced by one at the same point stays `TreeShaped`
(`TreeShaped.map_obls`).
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## The tree -/

/-- A node without its status. -/
private def strip (n : Node) :
    Option Nat × Option Expression.Expr × Snap × Array Obl × Option Nat :=
  (n.parent, n.cond, n.startSnap, n.obls, n.cont)

/-- Two trees that agree at every index up to the nodes' statuses. -/
private def Strip (a b : Array Node) : Prop := ∀ k : Nat, a[k]?.map strip = b[k]?.map strip

/-- `Strip` is reflexive. -/
private theorem Strip.refl (a : Array Node) : Strip a a := fun _ => rfl

/-- `Strip` is symmetric. -/
private theorem Strip.symm {a b : Array Node} (h : Strip a b) : Strip b a := fun k => (h k).symm

/-- `Strip` is transitive. -/
private theorem Strip.trans {a b c : Array Node} (h₁ : Strip a b) (h₂ : Strip b c) : Strip a c :=
  fun k => (h₁ k).trans (h₂ k)

/-- A node of `a` has a node of `b` at its index with the same parts. -/
private theorem Strip.get {a b : Array Node} (h : Strip a b) {k : Nat} {n : Node}
    (hk : a[k]? = some n) : ∃ m, b[k]? = some m ∧ strip m = strip n := by
  have := h k
  rw [hk] at this
  cases hb : b[k]? with
  | none => rw [hb] at this; cases this
  | some m => rw [hb] at this; exact ⟨m, rfl, (Option.some.inj this).symm⟩

/-- Nodes with the same parts have the same parent, points, obligations and continuation. -/
private theorem strip_eq {m n : Node} (h : strip m = strip n) :
    m.parent = n.parent ∧ m.startSnap = n.startSnap ∧ m.obls = n.obls ∧ m.cont = n.cont ∧
      m.lastSnap = n.lastSnap := by
  simp only [strip, Prod.mk.injEq] at h
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  exact ⟨h1, h3, h4, h5, by simp only [Node.lastSnap, h3, h4]⟩

/-- Setting a status keeps the parts of every node. -/
private theorem strip_setStatus (nodes : Array Node) (i : Nat) (st : NodeStatus) :
    Strip (setStatus nodes i st) nodes := by
  intro k
  unfold setStatus
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; cases nodes[i]? <;> rfl
  · rfl

/-- `IsLeaf` depends only on the nodes' parts. -/
private theorem IsLeaf.strip {a b : Array Node} (h : Strip a b) {i : Nat} (hb : IsLeaf b i) :
    IsLeaf a i := fun k n hk => by
  obtain ⟨m, hm, he⟩ := h.get hk
  exact (strip_eq he).1 ▸ hb k m hm

/-- `TreeShaped` depends only on the nodes' parts. -/
private theorem TreeShaped.strip {a b : Array Node} (h : Strip a b) (hb : TreeShaped b) :
    TreeShaped a where
  inNode i n hi := by
    obtain ⟨m, hm, he⟩ := h.get hi
    obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
    have := hb.inNode i m hm
    rw [h2, h3] at this
    exact this
  parent i n p hi hp := by
    obtain ⟨m, hm, he⟩ := h.get hi
    obtain ⟨h1, h2, -, -, -⟩ := strip_eq he
    obtain ⟨hlt, np, hnp, hx⟩ := hb.parent i m p hm (h1 ▸ hp)
    obtain ⟨na, hna, hea⟩ := h.symm.get hnp
    exact ⟨hlt, na, hna, (strip_eq hea).2.2.2.2 ▸ h2 ▸ hx⟩
  cont i n c hi hc := by
    obtain ⟨m, hm, he⟩ := h.get hi
    obtain ⟨-, -, -, h4, h5⟩ := strip_eq he
    obtain ⟨hlt, nc, hnc, hp, hx⟩ := hb.cont i m c hm (h4 ▸ hc)
    obtain ⟨na, hna, hea⟩ := h.symm.get hnc
    obtain ⟨g1, g2, -, -, -⟩ := strip_eq hea
    exact ⟨hlt, na, hna, g1 ▸ hp, g2 ▸ h5 ▸ hx⟩
  roots i n hi hp := by
    obtain ⟨m, hm, he⟩ := h.get hi
    rcases hb.roots i m hm ((strip_eq he).1 ▸ hp) with h0 | ⟨j, nj, hj, hc⟩
    · exact Or.inl h0
    · obtain ⟨na, hna, hea⟩ := h.symm.get hj
      exact Or.inr ⟨j, na, hna, (strip_eq hea).2.2.2.1 ▸ hc⟩

/-! ### Chains of points -/

/-- Each point of the list extends the one before. -/
private def Chained : List Snap → Prop
  | [] | [_] => True
  | a :: b :: l => SnapExt a b ∧ Chained (b :: l)

/-- `Chained` is `TreeShaped.inNode`'s form. -/
private theorem chained_iff : ∀ l : List Snap,
    Chained l ↔ ∀ a b, (a, b) ∈ l.zip l.tail → SnapExt a b
  | [] => by simp [Chained]
  | [_] => by simp [Chained]
  | a :: b :: l => by
    rw [Chained, chained_iff (b :: l)]
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩ x y (⟨rfl, rfl⟩ | h)
      · exact h1
      · exact h2 x y h
    · intro h
      exact ⟨h a b (Or.inl ⟨rfl, rfl⟩), fun x y hxy => h x y (Or.inr hxy)⟩

/-- A chain stays one with a point at its end that extends its last. -/
private theorem chained_append_single : ∀ (l : List Snap) (x : Snap), Chained l →
    (∀ y, l.getLast? = some y → SnapExt y x) → Chained (l ++ [x])
  | [], _, _, _ => trivial
  | [a], x, _, h => ⟨h a rfl, trivial⟩
  | a :: b :: l, x, hc, h => ⟨hc.1, chained_append_single (b :: l) x hc.2 fun y hy =>
      h y (by rw [List.getLast?_cons_cons]; exact hy)⟩

/-- The obligations of a chain from `a` to `b`, oldest first, extend a chain whose last point
    `a` extends; the result's last point `b` extends. -/
private theorem chained_seg : ∀ (os : List Obl) (l : List Snap) (y a b : Snap), Chained l →
    l.getLast? = some y → SnapExt y a → SegChain a os b →
    Chained (l ++ os.reverse.map Obl.snap) ∧
      ∃ z, (l ++ os.reverse.map Obl.snap).getLast? = some z ∧ SnapExt z b
  | [], l, y, a, b, hc, hy, hya, hs => ⟨by simpa using hc, y, by simpa using hy, hya.trans hs⟩
  | o :: os, l, y, a, b, hc, hy, hya, hs => by
    obtain ⟨h1, z, hz, hzo⟩ := chained_seg os l y a o.snap hc hy hya hs.1
    have he : l ++ (o :: os).reverse.map Obl.snap =
        (l ++ os.reverse.map Obl.snap) ++ [o.snap] := by simp
    rw [he]
    refine ⟨chained_append_single _ _ h1 fun y' hy' => ?_, o.snap, by simp, hs.2⟩
    rw [hz] at hy'
    cases hy'
    exact hzo

/-- The points of a node: its start, then its obligations' in order. -/
private def Node.pts (n : Node) : List Snap := n.startSnap :: n.obls.toList.map Obl.snap

/-- A node's last point is the last of its points. -/
private theorem pts_getLast (n : Node) : n.pts.getLast? = some n.lastSnap := by
  simp only [Node.pts, Node.lastSnap, List.getLast?_cons, ← Array.getLast?_toList,
    List.getLast?_map]

/-! ### Changes to the tree -/

/-- Adding obligations `os` to node `i`. -/
private theorem getElem?_addObls (nodes : Array Node) (i : Nat) (os : List Obl) (k : Nat) :
    (addObls nodes i os)[k]? =
      if i = k then nodes[k]?.map fun n => { n with obls := n.obls ++ os.reverse.toArray }
      else nodes[k]? := by
  unfold addObls
  rw [Array.getElem?_modify]

/-- Adding obligations to a leaf with no merged continuation, when the leaf's points and theirs
    form a chain, keeps `TreeShaped`. -/
private theorem addObls_tree {nodes : Array Node} {i : Nat} {os : List Obl} {nd : Node}
    (hts : TreeShaped nodes) (hle : IsLeaf nodes i)
    (hnd : nodes[i]? = some nd) (hc : nd.cont = none)
    (hch : Chained (nd.pts ++ os.reverse.map Obl.snap)) :
    TreeShaped (addObls nodes i os) := by
  have hget : ∀ (k : Nat) n, (addObls nodes i os)[k]? = some n →
      (k = i ∧ n = { nd with obls := nd.obls ++ os.reverse.toArray }) ∨
        (k ≠ i ∧ nodes[k]? = some n) := by
    intro k n hk
    rw [getElem?_addObls] at hk
    split at hk
    · rename_i h; subst h
      rw [hnd] at hk
      exact Or.inl ⟨rfl, (Option.some.inj hk).symm⟩
    · rename_i h; exact Or.inr ⟨fun h' => h h'.symm, hk⟩
  have hback : ∀ (k : Nat) n, nodes[k]? = some n → k ≠ i → (addObls nodes i os)[k]? = some n := by
    intro k n hk hne
    rw [getElem?_addObls]
    simp only [show ¬ i = k from fun h => hne h.symm, ↓reduceIte, hk]
  have hat : (addObls nodes i os)[i]? = some { nd with obls := nd.obls ++ os.reverse.toArray } := by
    rw [getElem?_addObls]; simp [hnd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k n hk
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · have : ({ nd with obls := nd.obls ++ os.reverse.toArray } : Node).startSnap ::
          (nd.obls ++ os.reverse.toArray).toList.map Obl.snap =
          nd.pts ++ os.reverse.map Obl.snap := by simp [Node.pts, Node.startSnap]
      dsimp only
      rw [this]
      exact (chained_iff _).1 hch
    · exact hts.inNode k n h
  · intro k n p hk hp
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · obtain ⟨hlt, np, hnp, hx⟩ := hts.parent _ nd p hnd hp
      exact ⟨hlt, np, hback p np hnp (by omega), hx⟩
    · obtain ⟨hlt, np, hnp, hx⟩ := hts.parent k n p h hp
      have hpi : p ≠ i := fun hpi => hle k n h (hpi ▸ hp)
      exact ⟨hlt, np, hback p np hnp hpi, hx⟩
  · intro k n c hk hcn
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · rw [hc] at hcn; cases hcn
    · obtain ⟨hlt, nc, hnc, hp, hx⟩ := hts.cont k n c h hcn
      by_cases hci : c = i
      · subst hci
        rw [hnd] at hnc; cases hnc
        exact ⟨hlt, _, hat, hp, hx⟩
      · exact ⟨hlt, nc, hback c nc hnc hci, hp, hx⟩
  · intro k n hk hp
    have hroot : ∀ m : Node, nodes[k]? = some m → m.parent = none →
        k = 0 ∨ ∃ (j : Nat) (nj : Node), (addObls nodes i os)[j]? = some nj ∧ nj.cont = some k := by
      intro m hm hpm
      rcases hts.roots k m hm hpm with h0 | ⟨j, nj, hj, hcj⟩
      · exact Or.inl h0
      · by_cases hji : j = i
        · subst hji
          rw [hnd] at hj; cases hj
          exact Or.inr ⟨_, _, hat, hcj⟩
        · exact Or.inr ⟨j, nj, hback j nj hj hji, hcj⟩
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hroot nd hnd hp
    · exact hroot n h hp

/-- Adding a node with no obligations or continuation whose start extends its parent's last
    point keeps `TreeShaped`. -/
private theorem push_tree {nodes : Array Node} {nd np : Node} {p : Nat} (hts : TreeShaped nodes)
    (hpar : nd.parent = some p) (hp : nodes[p]? = some np)
    (hx : SnapExt np.lastSnap nd.startSnap) (hob : nd.obls = #[]) (hco : nd.cont = none) :
    TreeShaped (nodes.push nd) := by
  have hpl : p < nodes.size := by
    rcases Nat.lt_or_ge p nodes.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hp; cases hp
  have hget : ∀ (k : Nat) n, (nodes.push nd)[k]? = some n →
      (k = nodes.size ∧ n = nd) ∨ (k < nodes.size ∧ nodes[k]? = some n) := by
    intro k n hk
    rw [Array.getElem?_push] at hk
    split at hk
    · rename_i h; exact Or.inl ⟨h, (Option.some.inj hk).symm⟩
    · rename_i h
      refine Or.inr ⟨?_, hk⟩
      rcases Nat.lt_or_ge k nodes.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hk; cases hk
  have hback : ∀ (k : Nat) n, nodes[k]? = some n → (nodes.push nd)[k]? = some n := by
    intro k n hk
    have : k < nodes.size := by
      rcases Nat.lt_or_ge k nodes.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hk; cases hk
    rw [Array.getElem?_push]
    simp only [show ¬ k = nodes.size by omega, ↓reduceIte, hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k n hk
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · simp [hob]
    · exact hts.inNode k n h
  · intro k n q hk hq
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · rw [hpar] at hq; cases hq
      exact ⟨hpl, np, hback _ _ hp, hx⟩
    · obtain ⟨hlt, nq, hnq, hx'⟩ := hts.parent k n q h hq
      exact ⟨hlt, nq, hback _ _ hnq, hx'⟩
  · intro k n c hk hc
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · rw [hco] at hc; cases hc
    · obtain ⟨hlt, nc, hnc, hp', hx'⟩ := hts.cont k n c h hc
      exact ⟨hlt, nc, hback _ _ hnc, hp', hx'⟩
  · intro k n hk hq
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · rw [hpar] at hq; cases hq
    · rcases hts.roots k n h hq with h0 | ⟨j, nj, hj, hc⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, nj, hback _ _ hj, hc⟩

/-- Adding no obligations keeps every node's parts. -/
private theorem strip_addObls_nil (nodes : Array Node) (i : Nat) :
    Strip (addObls nodes i []) nodes := by
  intro k
  rw [getElem?_addObls]
  split
  · cases nodes[k]? <;> simp [strip]
  · rfl

/-- Adding obligations keeps every node's parent. -/
private theorem parent_addObls {nodes : Array Node} {i : Nat} {os : List Obl} {k : Nat} {n : Node}
    (hk : (addObls nodes i os)[k]? = some n) : ∃ m, nodes[k]? = some m ∧ m.parent = n.parent := by
  rw [getElem?_addObls] at hk
  split at hk
  · cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; cases hk; exact ⟨m, rfl, rfl⟩
  · exact ⟨n, hk, rfl⟩

section Place

variable {C σ : Type}

/-- The fold of `placeInTree` over several outcomes, none with obligations, each at a point
    extending the forking node's last point: it adds one leaf child per outcome, at the
    outcome's point, after the nodes before it, and keeps those up to status. -/
private theorem placeFold_shape (nodes : Array Node) (e : Entry C σ) {nd : Node}
    (hnd : nodes[e.node]? = some nd) :
    ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      (∀ x ∈ l, x.1.2.segment = [] ∧ SnapExt nd.lastSnap x.1.2.snap) →
      TreeShaped ns → nodes.size ≤ ns.size →
      (∀ j < nodes.size, ns[j]?.map strip = nodes[j]?.map strip) →
      (∀ (k : Nat) n, ns[k]? = some n → nodes.size ≤ k → n.parent = some e.node) →
      (∀ t ∈ ts, nodes.size ≤ t.2.2.1 ∧ ∃ n, ns[t.2.2.1]? = some n ∧ n.lastSnap = t.2.1.snap) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      TreeShaped r.1 ∧
        (∀ j < nodes.size, r.1[j]?.map strip = nodes[j]?.map strip) ∧
        (∀ (k : Nat) n, r.1[k]? = some n → nodes.size ≤ k → n.parent = some e.node) ∧
        ∀ t ∈ r.2, nodes.size ≤ t.2.2.1 ∧ ∃ n, r.1[t.2.2.1]? = some n ∧ n.lastSnap = t.2.1.snap
  | [], _, _, _, h1, _, h4, h5, h6 => ⟨h1, h4, h5, h6⟩
  | x :: l, ns, ts, hl, h1, h3, h4, h5, h6 => by
    simp only [List.foldl_cons]
    have hx := hl x (List.mem_cons_self ..)
    have hlt : e.node < nodes.size := by
      rcases Nat.lt_or_ge e.node nodes.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hnd; cases hnd
    obtain ⟨np, hnp, hsp⟩ : ∃ np, ns[e.node]? = some np ∧ strip np = strip nd := by
      have := h4 e.node hlt
      rw [hnd] at this
      cases hm : ns[e.node]? with
      | none => rw [hm] at this; cases this
      | some m => rw [hm] at this; exact ⟨m, rfl, Option.some.inj this⟩
    let child : Node := { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                          startPc := x.1.2.pc, startDefs := x.1.2.defs }
    have t1 := push_tree (nd := child) h1 rfl hnp ((strip_eq hsp).2.2.2.2 ▸ hx.2) rfl rfl
    have hseg : x.1.2.segment = [] := hx.1
    rw [hseg]
    have hS := strip_addObls_nil (ns.push child) ns.size
    have hpush : ∀ (k : Nat), k ≠ ns.size → (ns.push child)[k]? = ns[k]? := by
      intro k hk
      rw [Array.getElem?_push]
      simp only [hk, ↓reduceIte]
    refine placeFold_shape nodes e hnd l _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (t1.strip hS)
      (by simp only [addObls, Array.size_modify, Array.size_push]; omega)
      (fun j hj => ?_) (fun k n hk hk' => ?_)
      (fun t ht => ?_)
    · rw [hS j, hpush j (by omega)]; exact h4 j hj
    · obtain ⟨m, hm, he⟩ := hS.get hk
      rw [← (strip_eq he).1]
      rw [Array.getElem?_push] at hm
      split at hm
      · cases hm; rfl
      · exact h5 k m hm hk'
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨g1, n, hn, hl⟩ := h6 t ht
        have hne : t.2.2.1 ≠ ns.size := by
          intro h; rw [h, Array.getElem?_eq_none (Nat.le_refl _)] at hn; cases hn
        obtain ⟨m, hm, he⟩ := hS.symm.get (hpush _ hne ▸ hn)
        exact ⟨g1, m, hm, (strip_eq he).2.2.2.2.trans hl⟩
      · simp only [List.mem_singleton] at ht
        subst ht
        obtain ⟨m, hm, he⟩ := hS.symm.get (by
          rw [Array.getElem?_push]; simp only [↓reduceIte] : (ns.push child)[ns.size]? = some child)
        refine ⟨Nat.le_trans h3 (Nat.le_refl _), m, hm, ?_⟩
        rw [(strip_eq he).2.2.2.2]
        rfl

/-- What `placeInTree` does to the tree's shape, for a step from a leaf `e.node` whose last point
    the path's extends, whose outcomes grow from the path (`SegChain`) and record nothing when
    there are several, and which has no merged continuation: the tree stays `TreeShaped`, keeps
    every other node of the tree up to status, keeps every other leaf a leaf, puts each target at
    a leaf whose last point the target's extends, and keeps the path's node up to status unless
    the step has one outcome. -/
private theorem placeInTree_shape (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (hts : TreeShaped nodes) {nd : Node} (hnd : nodes[e.node]? = some nd) (hc : nd.cont = none)
    (hext : SnapExt nd.lastSnap e.st.snap) (hle : IsLeaf nodes e.node)
    (hg : ∀ x ∈ outs, SegChain e.st.snap x.2.segment x.2.snap)
    (h1 : outs.length ≤ 1 ∨ ∀ x ∈ outs, x.2.segment = []) :
    TreeShaped (placeInTree nodes e outs).1 ∧
      (∀ j < nodes.size, j ≠ e.node →
        (placeInTree nodes e outs).1[j]?.map strip = nodes[j]?.map strip) ∧
      (∀ j, j ≠ e.node → IsLeaf nodes j → IsLeaf (placeInTree nodes e outs).1 j) ∧
      (∀ t ∈ (placeInTree nodes e outs).2, ∃ n, (placeInTree nodes e outs).1[t.2.2.1]? = some n ∧
        SnapExt n.lastSnap t.2.1.snap ∧ IsLeaf (placeInTree nodes e outs).1 t.2.2.1) ∧
      (outs.length ≠ 1 →
        (placeInTree nodes e outs).1[e.node]?.map strip = nodes[e.node]?.map strip) := by
  have hlt : e.node < nodes.size := by
    rcases Nat.lt_or_ge e.node nodes.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hnd; cases hnd
  unfold placeInTree
  split
  · rename_i o st
    have hpts : Chained nd.pts := (chained_iff _).2 (hts.inNode _ nd hnd)
    obtain ⟨hch, z, hz, hzb⟩ := chained_seg st.segment nd.pts nd.lastSnap e.st.snap st.snap
      hpts (pts_getLast nd) hext (hg _ (List.mem_singleton_self _))
    have t1 := addObls_tree hts hle hnd hc hch
    have hleaf : ∀ j, IsLeaf nodes j → IsLeaf (addObls nodes e.node st.segment) j :=
      fun j hj k n hk => by
        obtain ⟨m, hm, hp⟩ := parent_addObls hk
        exact hp ▸ hj k m hm
    refine ⟨t1, fun j _ hj => ?_, fun j _ hj => hleaf j hj, fun t ht => ?_,
      fun h => absurd rfl h⟩
    · rw [getElem?_addObls]
      simp only [show ¬ e.node = j from fun h => hj h.symm, ↓reduceIte]
    · simp only [List.mem_singleton] at ht
      subst ht
      refine ⟨{ nd with obls := nd.obls ++ st.segment.reverse.toArray }, ?_, ?_, hleaf _ hle⟩
      · rw [getElem?_addObls]; simp [hnd]
      · have hp : ({ nd with obls := nd.obls ++ st.segment.reverse.toArray } : Node).pts =
            nd.pts ++ st.segment.reverse.map Obl.snap := by simp [Node.pts, Node.startSnap]
        have := pts_getLast { nd with obls := nd.obls ++ st.segment.reverse.toArray }
        rw [hp, hz] at this
        cases this
        exact hzb
  · rename_i hns
    have hseg : ∀ x ∈ outs, x.2.segment = [] := by
      rcases h1 with h | h
      · match outs, h, hns with
        | [], _, _ => intro x hx; cases hx
        | [(o, st)], _, hns => exact absurd rfl (hns o st)
      · exact h
    have hS0 := strip_setStatus nodes e.node .forked
    obtain ⟨np, hnp, hsp⟩ := hS0.symm.get hnd
    obtain ⟨g1, g3, g4, g5⟩ := placeFold_shape nodes e hnd outs.zipIdx _ []
      (fun x hx => by
        have hm := List.fst_mem_of_mem_zipIdx hx
        have hs := hseg _ hm
        refine ⟨hs, hext.trans ?_⟩
        have := hg _ hm
        rw [hs] at this
        exact this)
      (hts.strip hS0) (by simp [setStatus]) (fun j _ => hS0 j)
      (fun k n hk hk' => by
        rcases Nat.lt_or_ge k nodes.size with h | h
        · omega
        · rw [Array.getElem?_eq_none (by simpa [setStatus] using h)] at hk; cases hk)
      (fun t ht => by cases ht)
    have hleaf : ∀ j < nodes.size, j ≠ e.node → IsLeaf nodes j →
        IsLeaf (outs.zipIdx.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
          (x : (Out C × PathState) × Nat) =>
            let i := acc.1.size
            let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                   startPc := x.1.2.pc, startDefs := x.1.2.defs }
            (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)]))
          (setStatus nodes e.node .forked, [])).1 j := by
      intro j _ hj hl k n hk hp
      rcases Nat.lt_or_ge k nodes.size with h | h
      · have := g3 k h
        rw [hk] at this
        cases hm : nodes[k]? with
        | none => rw [hm] at this; cases this
        | some m =>
          rw [hm] at this
          exact hl k m hm ((strip_eq (Option.some.inj this)).1 ▸ hp)
      · rw [g4 k n hk h] at hp; exact hj (Option.some.inj hp).symm
    refine ⟨g1, fun j hj _ => g3 j hj, fun j hj hl => ?_, fun t ht => ?_,
      fun _ => g3 _ hlt⟩
    · rcases Nat.lt_or_ge j nodes.size with h | h
      · exact hleaf j h hj hl
      · intro k n hk hp
        have hpk : n.parent = some e.node := by
          rcases Nat.lt_or_ge k nodes.size with h' | h'
          · have := g3 k h'
            rw [hk] at this
            cases hm : nodes[k]? with
            | none => rw [hm] at this; cases this
            | some m =>
              rw [hm] at this
              obtain ⟨hlt', -⟩ := hts.parent k m j hm ((strip_eq (Option.some.inj this)).1 ▸ hp)
              omega
          · exact g4 k n hk h'
        rw [hpk] at hp; exact hj (Option.some.inj hp).symm
    · obtain ⟨hge, n, hn, hl⟩ := g5 t ht
      refine ⟨n, hn, hl ▸ SnapExt.refl _, fun k m hk hp => ?_⟩
      rcases Nat.lt_or_ge k nodes.size with h' | h'
      · have := g3 k h'
        rw [hk] at this
        cases hm : nodes[k]? with
        | none => rw [hm] at this; cases this
        | some m' =>
          rw [hm] at this
          obtain ⟨hlt', -⟩ := hts.parent k m' t.2.2.1 hm
            ((strip_eq (Option.some.inj this)).1 ▸ hp)
          omega
      · rw [g4 k m hk h'] at hp
        have := Option.some.inj hp
        omega

end Place

/-! ## The explorer's loop -/

section Loop

variable {scfg : ExploreCfg} {C σ : Type}

/-- Recording the paths still to run when the run stops early keeps the tree up to status. -/
private theorem markUnfinished_strip (sh : ProcBodyShape scfg C) (s : DState C σ)
    (status : NodeStatus) : Strip (markUnfinished sh s status true).nodes s.nodes := by
  have key : ∀ (l : List (Entry C σ)) (t : DState C σ),
      Strip (l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := if true then s.ended.push (Ended.ofEntry sh e status)
                   else s.ended }) t).nodes t.nodes := by
    intro l
    induction l with
    | nil => intro t; exact Strip.refl _
    | cons y l ih =>
      intro t
      simp only [List.foldl_cons]
      exact (ih _).trans (strip_setStatus _ _ _)
  exact key _ s

/-- The run's result from the explorer's state, as `exploreWith` builds it. -/
private def finT (s : DState C σ) : Explored σ :=
  { result := done s, ended := s.ended, obls := s.obls, next := s.next }

/-- What `placeInTree` puts in the tree: each node is one of the tree's, with the same start
    and its obligations or the outcomes', or a new one starting at an outcome's point with that
    outcome's obligations; and each target is an outcome. -/
private theorem placeInTree_content (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C) :
    (∀ (j : Nat) n', (placeInTree nodes e outs).1[j]? = some n' →
      (∃ n, nodes[j]? = some n ∧ n'.startSnap = n.startSnap ∧
        ∀ o ∈ n'.obls.toList, o ∈ n.obls.toList ∨ ∃ t ∈ outs, o ∈ t.2.segment) ∨
      (∃ t ∈ outs, n'.startSnap = t.2.snap ∧ ∀ o ∈ n'.obls.toList, o ∈ t.2.segment)) ∧
    ∀ t ∈ (placeInTree nodes e outs).2, (t.1, t.2.1) ∈ outs := by
  let P : Array Node → Prop := fun ns => ∀ (j : Nat) n', ns[j]? = some n' →
      (∃ n, nodes[j]? = some n ∧ n'.startSnap = n.startSnap ∧
        ∀ o ∈ n'.obls.toList, o ∈ n.obls.toList ∨ ∃ t ∈ outs, o ∈ t.2.segment) ∨
      (∃ t ∈ outs, n'.startSnap = t.2.snap ∧ ∀ o ∈ n'.obls.toList, o ∈ t.2.segment)
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)), (∀ x ∈ l, x.1 ∈ outs) →
      P ns → (∀ t ∈ ts, (t.1, t.2.1) ∈ outs) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      P r.1 ∧ ∀ t ∈ r.2, (t.1, t.2.1) ∈ outs := by
    intro l
    induction l with
    | nil => intro ns ts _ h1 h2; exact ⟨h1, h2⟩
    | cons x l ih =>
      intro ns ts hl h1 h2
      simp only [List.foldl_cons]
      have hx := hl x (List.mem_cons_self ..)
      refine ih _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun j n' hj => ?_)
        (fun t ht => ?_)
      · rw [getElem?_addObls] at hj
        split at hj
        · rename_i hij
          subst hij
          rw [Array.getElem?_push] at hj
          simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hj
          subst hj
          refine Or.inr ⟨x.1, hx, rfl, fun o ho => ?_⟩
          simpa using ho
        · rename_i hij
          rw [Array.getElem?_push] at hj
          split at hj
          · rename_i h; exact absurd h.symm hij
          · exact h1 j n' hj
      · rcases List.mem_append.1 ht with ht | ht
        · exact h2 t ht
        · simp only [List.mem_singleton] at ht
          subst ht
          exact hx
  unfold placeInTree
  split
  · rename_i o st
    refine ⟨fun j n' hj => ?_, fun t ht => ?_⟩
    · rw [getElem?_addObls] at hj
      split at hj
      · rename_i hij
        subst hij
        cases hn : nodes[e.node]? with
        | none => rw [hn] at hj; cases hj
        | some n =>
          rw [hn] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          subst hj
          refine Or.inl ⟨n, rfl, rfl, fun ob hob => ?_⟩
          simp only [Array.toList_append, List.mem_append,
            List.mem_reverse] at hob
          rcases hob with h | h
          · exact Or.inl h
          · exact Or.inr ⟨(o, st), List.mem_singleton_self _, h⟩
      · exact Or.inl ⟨n', hj, rfl, fun ob hob => Or.inl hob⟩
    · simp only [List.mem_singleton] at ht
      subst ht
      exact List.mem_singleton_self _
  · exact hfold outs.zipIdx _ [] (fun x hx => List.fst_mem_of_mem_zipIdx hx)
      (fun j n' hj => by
        obtain ⟨m, hm, he⟩ := (strip_setStatus nodes e.node .forked).get hj
        obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
        exact Or.inl ⟨m, hm, h2.symm, fun ob hob => Or.inl (h3 ▸ hob)⟩)
      (by simp)

/-! ### The root's start -/

/-- `placeInTree` keeps the start of every node of the tree. -/
private theorem placeInTree_start_lt (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C) :
    ∀ j < nodes.size,
      (placeInTree nodes e outs).1[j]?.map (·.startSnap) = nodes[j]?.map (·.startSnap) := by
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)), nodes.size ≤ ns.size →
      (∀ j < nodes.size, ns[j]?.map (·.startSnap) = nodes[j]?.map (·.startSnap)) →
      ∀ j < nodes.size, (l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)).1[j]?.map
          (·.startSnap) = nodes[j]?.map (·.startSnap) := by
    intro l
    induction l with
    | nil => intro ns ts _ h; exact h
    | cons x l ih =>
      intro ns ts hsz h
      simp only [List.foldl_cons]
      refine ih _ _ (by simp only [addObls, Array.size_modify, Array.size_push]; omega)
        fun j hj => ?_
      rw [getElem?_addObls, Array.getElem?_push]
      simp only [show ¬ ns.size = j by omega, show ¬ j = ns.size by omega, ↓reduceIte]
      exact h j hj
  unfold placeInTree
  split
  · intro j _
    rw [getElem?_addObls]
    split
    · rename_i h; subst h; cases nodes[e.node]? <;> rfl
    · rfl
  · refine hfold _ _ [] (by simp [setStatus]) fun j _ => ?_
    unfold setStatus
    rw [Array.getElem?_modify]
    split
    · rename_i h; subst h; cases nodes[e.node]? <;> rfl
    · rfl

/-- The tree has a root, and it starts at the empty point. -/
private def RootEmpty (nodes : Array Node) : Prop :=
  ∃ n, nodes[0]? = some n ∧ n.startSnap = ([], [])

end Loop

/-! ## Procedures -/

/-- Adding the checks no path reached keeps the tree. -/
private theorem addUnreached_nodes (r : Result) (checks : List Obl) :
    (r.addUnreached checks).nodes = r.nodes := by
  unfold Result.addUnreached
  split <;> rfl

/-- A tree whose obligations are each replaced by one at the same point stays `TreeShaped`. -/
public theorem TreeShaped.map_obls {nodes : Array Node} (f : Obl → Obl)
    (hf : ∀ o, (f o).snap = o.snap) (hts : TreeShaped nodes) :
    TreeShaped (nodes.map fun n => { n with obls := n.obls.map f }) := by
  have hmap : (Obl.snap ∘ f) = Obl.snap := funext hf
  have hget : ∀ (k : Nat) n, (nodes.map fun n => { n with obls := n.obls.map f })[k]? = some n →
      ∃ m, nodes[k]? = some m ∧ n = { m with obls := m.obls.map f } := by
    intro k n hk
    rw [Array.getElem?_map] at hk
    cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; exact ⟨m, rfl, (Option.some.inj hk).symm⟩
  have hback : ∀ (k : Nat) m, nodes[k]? = some m →
      (nodes.map fun n => { n with obls := n.obls.map f })[k]? =
        some { m with obls := m.obls.map f } := by
    intro k m hm
    rw [Array.getElem?_map, hm]; rfl
  have hlast : ∀ m : Node, ({ m with obls := m.obls.map f } : Node).lastSnap = m.lastSnap := by
    intro m
    simp only [Node.lastSnap, Node.startSnap, Array.back?_map, Option.map_map, hmap]
  refine ⟨fun k n hk => ?_, fun k n q hk hq => ?_, fun k n c hk hc => ?_, fun k n hk hq => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    have := hts.inNode k m hm
    simp only [Array.toList_map, List.map_map, hmap]
    exact this
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    obtain ⟨hlt, np, hnp, hx⟩ := hts.parent k m q hm hq
    exact ⟨hlt, _, hback _ _ hnp, (hlast np).symm ▸ hx⟩
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    obtain ⟨hlt, nc, hnc, hpn, hx⟩ := hts.cont k m c hm hc
    exact ⟨hlt, _, hback _ _ hnc, hpn, (hlast m).symm ▸ hx⟩
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    rcases hts.roots k m hm hq with h0 | ⟨j, nj, hj, hc⟩
    · exact Or.inl h0
    · exact Or.inr ⟨j, _, hback _ _ hj, hc⟩

end Core.SymExec
