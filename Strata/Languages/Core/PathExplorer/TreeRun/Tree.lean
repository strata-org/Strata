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

/-! # The path explorer's runs have the tree shape the obligation program relies on

Under the policy that never merges, the tree of an `exploreWith` run of a body whose steps grow
the path (`StepGrows`) is `TreeShaped` and has no merged continuations (`exploreWith_treeShaped`),
and its root starts at the empty point (`exploreWith_rootEmpty`); both are private. Every path
still to run is at a leaf of the tree, no two at the same node, and its point extends its node's
last point. A step of one outcome adds the outcome's obligations to the path's node; a step of
several adds one child per outcome, starting at the outcome's point, with no obligations.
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

/-- `NoCont` depends only on the nodes' parts. -/
private theorem NoCont.strip {a b : Array Node} (h : Strip a b) (hb : NoCont b) : NoCont a :=
  fun i n hi => by
    obtain ⟨m, hm, he⟩ := h.get hi
    exact (strip_eq he).2.2.2.1 ▸ hb i m hm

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

/-- Adding obligations to a leaf whose points then still form a chain keeps `TreeShaped` and
    `NoCont`. -/
private theorem addObls_tree {nodes : Array Node} {i : Nat} {os : List Obl} {nd : Node}
    (hts : TreeShaped nodes) (hnc : NoCont nodes) (hle : IsLeaf nodes i)
    (hnd : nodes[i]? = some nd) (hch : Chained (nd.pts ++ os.reverse.map Obl.snap)) :
    TreeShaped (addObls nodes i os) ∧ NoCont (addObls nodes i os) := by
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
  have hnc' : NoCont (addObls nodes i os) := fun k n hk => by
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hnc _ nd hnd
    · exact hnc k n h
  refine ⟨⟨?_, ?_, fun k n c hk hc => absurd (hnc' k n hk) (by simp [hc]), ?_⟩, hnc'⟩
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
  · intro k n hk hp
    have hp' : ∀ m : Node, nodes[k]? = some m → m.parent = n.parent → k = 0 := by
      intro m hm hpm
      rcases hts.roots k m hm (hpm ▸ hp) with h0 | ⟨j, nj, hj, hc⟩
      · exact h0
      · exact absurd (hnc j nj hj) (by simp [hc])
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact Or.inl (hp' nd hnd rfl)
    · exact Or.inl (hp' n h rfl)

/-- Adding a node with no obligations or continuation whose start extends its parent's last
    point keeps `TreeShaped` and `NoCont`. -/
private theorem push_tree {nodes : Array Node} {nd np : Node} {p : Nat} (hts : TreeShaped nodes)
    (hnc : NoCont nodes) (hpar : nd.parent = some p) (hp : nodes[p]? = some np)
    (hx : SnapExt np.lastSnap nd.startSnap) (hob : nd.obls = #[]) (hco : nd.cont = none) :
    TreeShaped (nodes.push nd) ∧ NoCont (nodes.push nd) := by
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
  have hnc' : NoCont (nodes.push nd) := fun k n hk => by
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · exact hco
    · exact hnc k n h
  refine ⟨⟨?_, ?_, fun k n c hk hc => absurd (hnc' k n hk) (by simp [hc]), ?_⟩, hnc'⟩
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
  · intro k n hk hq
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · rw [hpar] at hq; cases hq
    · rcases hts.roots k n h hq with h0 | ⟨j, nj, hj, hc⟩
      · exact Or.inl h0
      · exact absurd (hnc j nj hj) (by simp [hc])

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
      TreeShaped ns → NoCont ns → nodes.size ≤ ns.size →
      (∀ j < nodes.size, ns[j]?.map strip = nodes[j]?.map strip) →
      (∀ (k : Nat) n, ns[k]? = some n → nodes.size ≤ k → n.parent = some e.node) →
      (∀ t ∈ ts, nodes.size ≤ t.2.2.1 ∧ ∃ n, ns[t.2.2.1]? = some n ∧ n.lastSnap = t.2.1.snap) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      TreeShaped r.1 ∧ NoCont r.1 ∧
        (∀ j < nodes.size, r.1[j]?.map strip = nodes[j]?.map strip) ∧
        (∀ (k : Nat) n, r.1[k]? = some n → nodes.size ≤ k → n.parent = some e.node) ∧
        ∀ t ∈ r.2, nodes.size ≤ t.2.2.1 ∧ ∃ n, r.1[t.2.2.1]? = some n ∧ n.lastSnap = t.2.1.snap
  | [], _, _, _, h1, h2, _, h4, h5, h6 => ⟨h1, h2, h4, h5, h6⟩
  | x :: l, ns, ts, hl, h1, h2, h3, h4, h5, h6 => by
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
    obtain ⟨t1, n1⟩ := push_tree (nd := child) h1 h2 rfl hnp
      ((strip_eq hsp).2.2.2.2 ▸ hx.2) rfl rfl
    have hseg : x.1.2.segment = [] := hx.1
    rw [hseg]
    have hS := strip_addObls_nil (ns.push child) ns.size
    have hpush : ∀ (k : Nat), k ≠ ns.size → (ns.push child)[k]? = ns[k]? := by
      intro k hk
      rw [Array.getElem?_push]
      simp only [hk, ↓reduceIte]
    refine placeFold_shape nodes e hnd l _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (t1.strip hS) (n1.strip hS)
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
    there are several: the tree stays `TreeShaped` without merged continuations, keeps every
    other node of the tree up to status, keeps every other leaf a leaf, and puts each target at
    a leaf whose last point the target's extends. -/
private theorem placeInTree_shape (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (hts : TreeShaped nodes) (hnc : NoCont nodes) {nd : Node} (hnd : nodes[e.node]? = some nd)
    (hext : SnapExt nd.lastSnap e.st.snap) (hle : IsLeaf nodes e.node)
    (hg : ∀ x ∈ outs, SegChain e.st.snap x.2.segment x.2.snap)
    (h1 : outs.length ≤ 1 ∨ ∀ x ∈ outs, x.2.segment = []) :
    TreeShaped (placeInTree nodes e outs).1 ∧ NoCont (placeInTree nodes e outs).1 ∧
      (∀ j < nodes.size, j ≠ e.node →
        (placeInTree nodes e outs).1[j]?.map strip = nodes[j]?.map strip) ∧
      (∀ j, j ≠ e.node → IsLeaf nodes j → IsLeaf (placeInTree nodes e outs).1 j) ∧
      ∀ t ∈ (placeInTree nodes e outs).2, ∃ n, (placeInTree nodes e outs).1[t.2.2.1]? = some n ∧
        SnapExt n.lastSnap t.2.1.snap ∧ IsLeaf (placeInTree nodes e outs).1 t.2.2.1 := by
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
    obtain ⟨t1, n1⟩ := addObls_tree hts hnc hle hnd hch
    have hleaf : ∀ j, IsLeaf nodes j → IsLeaf (addObls nodes e.node st.segment) j :=
      fun j hj k n hk => by
        obtain ⟨m, hm, hp⟩ := parent_addObls hk
        exact hp ▸ hj k m hm
    refine ⟨t1, n1, fun j _ hj => ?_, fun j _ hj => hleaf j hj, fun t ht => ?_⟩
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
    obtain ⟨g1, g2, g3, g4, g5⟩ := placeFold_shape nodes e hnd outs.zipIdx _ []
      (fun x hx => by
        have hm := List.fst_mem_of_mem_zipIdx hx
        have hs := hseg _ hm
        refine ⟨hs, hext.trans ?_⟩
        have := hg _ hm
        rw [hs] at this
        exact this)
      (hts.strip hS0) (hnc.strip hS0) (by simp [setStatus]) (fun j _ => hS0 j)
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
    refine ⟨g1, g2, fun j hj _ => g3 j hj, fun j hj hl => ?_, fun t ht => ?_⟩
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

/-- The explorer's state keeps the tree shaped: the tree is `TreeShaped` with no merged
    continuations, no two paths still to run are at the same node, and each is at a leaf whose
    last point its own point extends. -/
private def TreeInv (s : DState C σ) : Prop :=
  TreeShaped s.nodes ∧ NoCont s.nodes ∧ (s.liveKeys.map (·.2.2)).Nodup ∧
    ∀ k ∈ s.liveKeys, ∃ n, s.nodes[k.2.2]? = some n ∧ SnapExt n.lastSnap k.2.1.snap ∧
      IsLeaf s.nodes k.2.2

/-- `TreeInv` carries over to a state with the same tree up to status and the same paths still
    to run up to order. -/
private theorem TreeInv.transfer {s u : DState C σ} (hn : Strip u.nodes s.nodes)
    (hk : u.liveKeys.Perm s.liveKeys) (h : TreeInv s) : TreeInv u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.strip hn, h2.strip hn, (hk.map _).nodup_iff.2 h3, fun k hk' => ?_⟩
  obtain ⟨n, hn', hx, hl⟩ := h4 k (hk.mem_iff.1 hk')
  obtain ⟨m, hm, he⟩ := hn.symm.get hn'
  exact ⟨m, hm, (strip_eq he).2.2.2.2 ▸ hx, hl.strip hn⟩

/-- Under the policy that never merges, placing an outcome keeps the tree up to status. -/
private theorem placeOutcome_strip {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (b : Nat) (joins : List Join)
    (o : Out C) (st : PathState) (i : Nat) (client : σ) (regions : List OpenRegion) (hs : s.WF)
    (hj : ∀ j ∈ joins, j.fork < s.waiting.size) :
    Strip (placeOutcome R s e b joins o st i client regions).nodes s.nodes := by
  have hend : ∀ (e' : Entry C σ) status, Strip (endPath R s e' status).nodes s.nodes :=
    fun e' status => by
      rw [(endPath_keys hpol hcol s e' status hs).1]; exact strip_setStatus _ _ _
  unfold placeOutcome
  cases o with
  | ok c' =>
    cases infeasibleStatus e.st.pc st with
    | none =>
      simp only [place]
      rw [(placeF_live hpol (·.key) (fun _ _ => rfl) _ s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } hs hj).1]
      exact Strip.refl _
    | some status => exact hend _ _
  | stop r => exact hend _ _

/-- Under the policy that never merges, placing a target keeps the tree up to status. -/
private theorem placeTarget_strip {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat) (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) (hw : u.WF) (hz : u.waiting.size = N) :
    Strip (placeTarget R e b outs mkJoin rid t u).nodes u.nodes := by
  obtain ⟨o, st, i, side⟩ := t
  have key := fun X client regions => placeOutcome_strip hpol hcol { u with obls := X } e b
    (mkJoin side) o st i client regions hw (fun j h => hz ▸ hj side j h)
  unfold placeTarget
  dsimp only
  simp only [hcol, ↓reduceIte]
  split
  · exact key _ _ _
  · exact key _ _ _

/-- Under the policy that never merges, placing the targets of a step keeps the tree up to
    status. -/
private theorem foldr_strip {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat) (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), u.WF →
    u.waiting.size = N → Strip (T.foldr (placeTarget R e b outs mkJoin rid) u).nodes u.nodes
  | [], _, _, _ => Strip.refl _
  | t :: T, u, hw, hz => by
    have h1 := foldr_strip hpol hcol e b outs mkJoin rid N hj T u hw hz
    obtain ⟨_, hw', hzw', _⟩ := foldr_kept (E := fun _ _ => True) (N := N)
      (fun _ _ _ _ _ => trivial) T
      (fun t' _ u' hu hzu =>
        let h := placeTarget_ok hpol hcol e b outs mkJoin rid N hj t' u' hu hzu
        ⟨h.1, h.2.1, h.2.2.1, trivial⟩) u hw hz
    simp only [List.foldr_cons]
    exact (placeTarget_strip hpol hcol e b outs mkJoin rid N hj t _ hw' hzw').trans h1

/-- The nodes of the keys the targets are placed with are among the targets' nodes, in order;
    each key is a target's, at its node and point. -/
private theorem outKeys_facts (pc : List PCEntry) :
    ∀ T : List (Out C × PathState × Nat × Bool),
      ((T.flatMap fun t => outKeys pc t.1 t.2.1 t.2.2.1).map (·.2.2)).Sublist
        (T.map (·.2.2.1)) ∧
      ∀ k ∈ T.flatMap (fun t => outKeys pc t.1 t.2.1 t.2.2.1),
        ∃ t ∈ T, k.2.2 = t.2.2.1 ∧ k.2.1.snap = t.2.1.snap
  | [] => ⟨by simp, fun k hk => by simp at hk⟩
  | t :: T => by
    obtain ⟨ih1, ih2⟩ := outKeys_facts pc T
    obtain ⟨o, st, i, side⟩ := t
    have hk : ((outKeys pc o st i).map (·.2.2)).Sublist [i] ∧
        ∀ k ∈ outKeys pc o st i, k.2.2 = i ∧ k.2.1.snap = st.snap := by
      unfold outKeys
      cases o with
      | ok c' =>
        cases infeasibleStatus pc st with
        | none =>
          exact ⟨by simp, fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact ⟨rfl, rfl⟩⟩
        | some _ => exact ⟨by simp, fun k hk => by simp at hk⟩
      | stop _ => exact ⟨by simp, fun k hk => by simp at hk⟩
    refine ⟨?_, fun k hk' => ?_⟩
    · simp only [List.flatMap_cons, List.map_append, List.map_cons]
      exact hk.1.append ih1
    · simp only [List.flatMap_cons, List.mem_append] at hk'
      rcases hk' with h | h
      · obtain ⟨a, b⟩ := hk.2 k h
        exact ⟨_, List.mem_cons_self .., a, b⟩
      · obtain ⟨t', ht', a, b⟩ := ih2 k h
        exact ⟨t', List.mem_cons_of_mem _ ht', a, b⟩

/-- Under the policy that never merges, advancing a path at a leaf whose last point it extends,
    at a node no other path still to run is at, keeps `TreeInv`, when the body's steps grow the
    path (`StepGrows`). -/
private theorem stepPath_tree {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (hgr : StepGrows R.sh) (s : DState C σ) (e : Entry C σ)
    (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hI : TreeInv s)
    (hE : ∃ n, s.nodes[e.node]? = some n ∧ SnapExt n.lastSnap e.st.snap ∧ IsLeaf s.nodes e.node)
    (hfe : e.node ∉ s.liveKeys.map (·.2.2)) :
    TreeInv (stepPath R s e) := by
  have hend : ∀ status, TreeInv (endPath R s e status) := fun status => by
    obtain ⟨hn, -, hl⟩ := endPath_keys hpol hcol s e status hs
    exact hI.transfer (hn ▸ strip_setStatus _ _ _) hl
  unfold stepPath
  split
  · exact hend _
  · split
    · exact hend _
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact hend _
      obtain ⟨hgrow, hone⟩ := hgr (b + 1) e.cfg e.st s.next
      rw [houts] at hgrow hone
      have hg : ∀ x ∈ outs, SegChain e.st.snap x.2.segment x.2.snap := fun x hx => by
        obtain ⟨new, h1, h2⟩ := hgrow x hx
        have : x.2.segment = new := by rw [h1]; exact List.append_nil _
        rw [this]; exact h2
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 hk3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 hk3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      obtain ⟨nd, hnd, hext, hle⟩ := hE
      obtain ⟨hts, hnc, hnd', hkeys⟩ := hI
      have hlt : e.node < s.nodes.size := by
        rcases Nat.lt_or_ge e.node s.nodes.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hnd; cases hnd
      obtain ⟨p1, p2, p3, p4, p5⟩ :=
        placeInTree_shape s.nodes e outs hts hnc hnd hext hle hg hone
      obtain ⟨-, -, q3, q4⟩ := placeInTree_tree s.nodes e outs hlt
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at p1 p2 p3 p4 p5 q3 q4
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at p1 p2 p3 p4 p5 q3 q4 ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      obtain ⟨-, -, -, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f4 ⊢
      have hk4 : u.liveKeys.Perm
          (targets.flatMap (fun t => outKeys e.st.pc t.1 t.2.1 t.2.2.1) ++ s.liveKeys) := by
        have : ({ s3 with nodes } : DState C σ).liveKeys = s3.liveKeys := rfl
        rw [this, hk3'] at f4
        exact f4
      obtain ⟨o1, o2⟩ := outKeys_facts e.st.pc targets
      have hold : ∀ k ∈ s.liveKeys, k.2.2 < s.nodes.size ∧ k.2.2 ≠ e.node := fun k hk => by
        obtain ⟨n, hn, -, -⟩ := hkeys k hk
        refine ⟨?_, fun h => hfe (List.mem_map.2 ⟨k, hk, h⟩)⟩
        rcases Nat.lt_or_ge k.2.2 s.nodes.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hn; cases hn
      refine ⟨p1.strip f1, p2.strip f1, (hk4.map _).nodup_iff.2 ?_, fun k hk => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨o1.nodup q3, hnd', fun a ha b hb hab => ?_⟩
        subst hab
        obtain ⟨t, ht, hte⟩ := List.mem_map.1 (o1.subset ha)
        obtain ⟨k', hk', hke⟩ := List.mem_map.1 hb
        obtain ⟨g1, g2⟩ := hold k' hk'
        rcases (q4 t ht).2 with h | h
        · exact g2 (hke.trans (hte.symm.trans h))
        · omega
      · have hpick : ∃ n, nodes[k.2.2]? = some n ∧ SnapExt n.lastSnap k.2.1.snap ∧
            IsLeaf nodes k.2.2 := by
          rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
          · obtain ⟨t, ht, a, b⟩ := o2 k h
            obtain ⟨n, hn, hx, hl⟩ := p5 t ht
            exact ⟨n, a ▸ hn, b ▸ hx, a ▸ hl⟩
          · obtain ⟨n, hn, hx, hl⟩ := hkeys k h
            obtain ⟨g1, g2⟩ := hold k h
            have := p3 _ g1 g2
            rw [hn] at this
            cases hm : nodes[k.2.2]? with
            | none => rw [hm] at this; cases this
            | some m =>
              rw [hm] at this
              exact ⟨m, rfl, (strip_eq (Option.some.inj this)).2.2.2.2 ▸ hx, p4 _ g2 hl⟩
        obtain ⟨n, hn, hx, hl⟩ := hpick
        obtain ⟨m, hm, hem⟩ := f1.symm.get hn
        exact ⟨m, hm, (strip_eq hem).2.2.2.2 ▸ hx, hl.strip f1⟩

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

/-- Under the policy that never merges, with steps that grow the path, the explorer's loop
    keeps `TreeInv` to its end, where the tree is `TreeShaped` with no merged continuations. -/
private theorem go_tree {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (hgr : StepGrows R.sh) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → TreeInv s →
      TreeShaped (exploreWith.go R.sh R finT fuel s).result.nodes ∧
        NoCont (exploreWith.go R.sh R finT fuel s).result.nodes := by
  have hfin : ∀ (s : DState C σ) status, TreeInv s →
      TreeShaped (markUnfinished R.sh s status true).nodes ∧
        NoCont (markUnfinished R.sh s status true).nodes := fun s status hI =>
    ⟨hI.1.strip (markUnfinished_strip _ _ _), hI.2.1.strip (markUnfinished_strip _ _ _)⟩
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hI
    simp only [exploreWith.go, hcol]
    exact hfin s _ hI
  | succ fuel ih =>
    intro s hs hI
    simp only [exploreWith.go, hcol]
    split
    · exact hfin s _ hI
    · split
      · rename_i hwork
        split
        · exact ⟨hI.1, hI.2.1⟩
        · obtain ⟨hn, -, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2 (hI.transfer (hn ▸ Strip.refl _) hl)
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hls : s.liveKeys = e.key :: s0.liveKeys := by
          simp [DState.liveKeys, DState.live, hwork, s0]
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        obtain ⟨h1, h2, h3, h4⟩ := hI
        rw [hls, List.map_cons, List.nodup_cons] at h3
        have hI0 : TreeInv s0 :=
          ⟨h1, h2, h3.2, fun k hk => h4 k (hls ▸ List.mem_cons_of_mem _ hk)⟩
        have hE := h4 e.key (hls ▸ List.mem_cons_self ..)
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        exact ih _ hw1 (stepPath_tree hpol hcol hgr s0 e hs0 he hI0 hE h3.1)

/-- **The explorer's tree is shaped** for a body whose steps grow the path (`StepGrows`):
    under the policy that never merges, from a start with no open joins, the run's
    tree is `TreeShaped` and has no merged continuations. -/
private theorem exploreWith_treeShaped {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} (hgr : StepGrows sh)
    (hj : start.joins = []) :
    TreeShaped (exploreWith sh maxSteps start cl .never proc).result.nodes ∧
      NoCont (exploreWith sh maxSteps start cl .never proc).result.nodes := by
  have hroot : ∀ (k : Nat) (n : Node),
      (#[{ parent := none, cond := none }] : Array Node)[k]? = some n →
      k = 0 ∧ n = { parent := none, cond := none } := by
    intro k n hk
    cases k with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | succ k => simp at hk
  have hm := go_tree (R := { sh, cl, pol := .never, proc }) rfl rfl hgr maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨⟨fun k n hk => (by
        obtain ⟨-, rfl⟩ := hroot k n hk
        simp [Node.startSnap]),
      fun k n p hk hp => (by obtain ⟨-, rfl⟩ := hroot k n hk; cases hp),
      fun k n c hk hc => (by obtain ⟨-, rfl⟩ := hroot k n hk; cases hc),
      fun k n hk _ => Or.inl (hroot k n hk).1⟩,
     fun k n hk => (by obtain ⟨-, rfl⟩ := hroot k n hk; rfl),
     by simp [DState.liveKeys, DState.live],
     fun k hk => by
       simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
         List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
       subst hk
       refine ⟨{ parent := none, cond := none }, by simp [Entry.key], ?_, ?_⟩
       · exact ⟨List.nil_suffix, List.nil_suffix⟩
       · intro k' n hk' hp
         obtain ⟨-, rfl⟩ := hroot k' n hk'
         cases hp⟩
  unfold exploreWith
  exact hm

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

/-- `RootEmpty` depends only on the nodes' parts. -/
private theorem RootEmpty.strip {a b : Array Node} (h : Strip a b) (hb : RootEmpty b) :
    RootEmpty a := by
  obtain ⟨m, hm, he⟩ := hb
  obtain ⟨n, hn, hs⟩ := h.symm.get hm
  exact ⟨n, hn, (strip_eq hs).2.1 ▸ he⟩

/-- Under the policy that never merges, advancing a path keeps `RootEmpty`. -/
private theorem stepPath_root {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hr : RootEmpty s.nodes) :
    RootEmpty (stepPath R s e).nodes := by
  have hend : ∀ status, RootEmpty (endPath R s e status).nodes := fun status => by
    rw [(endPath_keys hpol hcol s e status hs).1]
    exact hr.strip (strip_setStatus _ _ _)
  unfold stepPath
  split
  · exact hend _
  · split
    · exact hend _
    · rename_i b _
      dsimp only
      generalize R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next) = outs
      split
      · exact hend _
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, _⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hpt := placeInTree_start_lt s.nodes e outs
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at hpt
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at hpt ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      refine RootEmpty.strip f1 ?_
      obtain ⟨m, hm, hme⟩ := hr
      have h0 : 0 < s.nodes.size := by
        rcases Nat.lt_or_ge 0 s.nodes.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hm; cases hm
      have := hpt 0 h0
      rw [hm] at this
      cases hn : nodes[0]? with
      | none => rw [hn] at this; cases this
      | some n =>
        rw [hn] at this
        exact ⟨n, hn, (Option.some.inj this).trans hme⟩

/-- Under the policy that never merges, the explorer's loop keeps `RootEmpty`. -/
private theorem go_root {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → RootEmpty s.nodes →
      RootEmpty (exploreWith.go R.sh R finT fuel s).result.nodes := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hr
    simp only [exploreWith.go, hcol]
    exact hr.strip (markUnfinished_strip _ _ _)
  | succ fuel ih =>
    intro s hs hr
    simp only [exploreWith.go, hcol]
    split
    · exact hr.strip (markUnfinished_strip _ _ _)
    · split
      · split
        · exact hr
        · obtain ⟨hn, -, -⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2 (hn ▸ hr)
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        exact ih _ hw1 (stepPath_root hpol hcol s0 e hs0 he hr)

/-- **The root of the explorer's tree starts at the empty point**, under the policy that never
    merges. -/
private theorem exploreWith_rootEmpty {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} (hj : start.joins = []) :
    ∀ n, (exploreWith sh maxSteps start cl .never proc).result.nodes[0]? = some n →
      n.startSnap = ([], []) := by
  have hm := go_root (R := { sh, cl, pol := .never, proc }) rfl rfl maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨_, rfl, rfl⟩
  obtain ⟨m, hm, hme⟩ := hm
  intro n hn
  have hn' : (exploreWith.go sh { sh, cl, pol := .never, proc } finT maxSteps
      { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
        next := start.st.next }).result.nodes[0]? = some n := hn
  rw [hm] at hn'
  cases hn'
  exact hme

end Loop

/-! ## Procedures -/

/-- Adding the checks no path reached keeps the tree. -/
private theorem addUnreached_nodes (r : Result) (checks : List Obl) :
    (r.addUnreached checks).nodes = r.nodes := by
  unfold Result.addUnreached
  split <;> rfl

/-- A tree whose obligations are each replaced by one at the same point stays `TreeShaped`
    without merged continuations. -/
public theorem treeShaped_map_obls {nodes : Array Node} (f : Obl → Obl)
    (hf : ∀ o, (f o).snap = o.snap) (hts : TreeShaped nodes) (hnc : NoCont nodes) :
    TreeShaped (nodes.map fun n => { n with obls := n.obls.map f }) ∧
      NoCont (nodes.map fun n => { n with obls := n.obls.map f }) := by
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
  have hnc' : NoCont (nodes.map fun n => { n with obls := n.obls.map f }) := fun k n hk => by
    obtain ⟨m, hm, rfl⟩ := hget k n hk
    exact hnc k m hm
  refine ⟨⟨fun k n hk => ?_, fun k n q hk hq => ?_,
    fun k n c hk hc => absurd (hnc' k n hk) (by simp [hc]), fun k n hk hq => ?_⟩, hnc'⟩
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    have := hts.inNode k m hm
    simp only [Array.toList_map, List.map_map, hmap]
    exact this
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    obtain ⟨hlt, np, hnp, hx⟩ := hts.parent k m q hm hq
    exact ⟨hlt, _, hback _ _ hnp, (hlast np).symm ▸ hx⟩
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    rcases hts.roots k m hm hq with h0 | ⟨j, nj, hj, hc⟩
    · exact Or.inl h0
    · exact absurd (hnc j nj hj) (by simp [hc])

end Core.SymExec
