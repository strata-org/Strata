/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete

/-! # The obligations on a covering path

Under the merge policy that never merges, the obligations the tree holds on the way from its root
to a path's node (`chainObls`) are the obligations that path's steps recorded, in the order
recorded. So the coverage argument of `PathExplorerCoverage` (its pictures) goes through with the
followed path also carrying the obligations `os` on the way to it: `P` and `B` are properties of a
configuration, a path state and `os` (`StepClosedObls`; `StepClosed` is the case that ignores
`os`, `StepClosed.obls`). `exploreWith_covers_obls`: in a complete run, some path finishes at a
configuration with `P` for the obligations on the way to its node, or `B` holds at a
configuration with `P`, for obligations that start the way to some node of the tree.

What a step does to the tree and to `os`:

```
  node 0 : os0                       one outcome: its obligations are appended to the path's
    |                                own node, and to os
  fork
  +-- node 1 : seg1                  two outcomes: each starts a child holding its own
  +-- node 2 : seg2                  obligations
                                     chainObls(node 1) = os0 ++ seg1 = the then-path's os
```

The invariant (`OWit`) is `PathExplorerCoverage`'s (`Witness`) with (a) strengthened: the followed
path's `os` is `chainObls` of its node. A step keeps it as the picture shows, and because no node
has the node of a path still to run as its parent (`IsLeaf`), appending to one path's node
changes the way to no other path's node.

Under a model `H`, the invariant also tracks the fork conditions on the way to a node
(`chainConds`, `Node.cond`), and has two more cases:

```
  (a) the followed path also has a node whose fork conditions all hold under H (ChainHolds)
  (d) or a path still to run, or an ended path, is at such a node, and its path condition ends
      with an entry that fails under H, the one E gives for a step (TiedAt, TieData)
```

(d) starts at the step the explorer takes from the followed path, at the step budget and symbol
seed it uses, when no outcome of that step satisfies `H`. Only a step at a configuration with `A`
has no such outcome (`StepTotal`), and it adds just the entry `E` gives (`StepAssumeAdds`), which
then fails. For structured and CFG bodies, `A` is "runs an `assume`" and `E` is the `assume`'s
entry (`stmtAssumeEntry`, `blockAssumeEntry`). A later step
keeps (d): it only adds entries in front (`StepExt`), and at a fork one outcome's new condition
holds (`StepForks`), so its child node is again one whose conditions hold.

`exploreWith_covers_obls_model` is the instance for a model, for the property "reached by a run
the model follows" (`ObReach`, at fresh seeds): some path of a complete run finishes at the end of
such a run, and the obligations on the way to its node are exactly those the run recorded; or
some ended path is blocked at an `assume` on the model's own way through the tree (`BlockedAt`).
A property every step keeps holds along every such run (`StepKeeps.obReach`).
`structured_covers_obls` and `cfg_covers_obls` state it for structured and CFG bodies, and
`structured_proc_covers_model`, `cfg_proc_covers_model` and their `_denote` versions for a
procedure's run.
-/

namespace Core.SymExec

open Imperative Lambda

public section

variable {scfg : ExploreCfg} {C σ : Type}

/-! ## The obligations on the way to a node -/

/-- The obligations on the way from the root of the tree `nodes` to node `i`: those of each node
    on the way, the root's first, each node's in the order it holds them. The way follows
    `Node.parent` and stops at a parent that is not below its child (none is in the explorer's
    trees) or at a node past the end. -/
def chainObls (nodes : Array Node) (i : Nat) : List Obl :=
  match nodes[i]? with
  | none => []
  | some n =>
    (match n.parent with
     | some p => if _h : p < i then chainObls nodes p else []
     | none => []) ++ n.obls.toList
termination_by i

/-- The conditions on the way from the root of the tree `nodes` to node `i`: the condition each
    fork child on the way was created with (`Node.cond`), the root's side first. The way follows
    `Node.parent` as `chainObls` does. -/
def chainConds (nodes : Array Node) (i : Nat) : List Expression.Expr :=
  match nodes[i]? with
  | none => []
  | some n =>
    (match n.parent with
     | some p => if _h : p < i then chainConds nodes p else []
     | none => []) ++ n.cond.toList
termination_by i

/-- Every condition on the way to node `i` of `nodes` (`chainConds`) holds under `holds`: a run
    under that model takes the side of each fork on the way that the node's ancestors took. -/
def ChainHolds (holds : Expression.Expr → Prop) (nodes : Array Node) (i : Nat) : Prop :=
  ∀ g ∈ chainConds nodes i, holds g

/-- The configurations and path states the engine reaches from `c0` with path state `st0`, as
    `SymReach`, through continuing outcomes whose path condition holds under `holds`, at any
    step budget and any symbol seed at or above the path state's counter per step, with the
    obligations the steps recorded on the way, in the order recorded: each step's obligations
    (`PathState.segment`, newest first) are appended oldest first. -/
inductive ObReach (sh : ProcBodyShape scfg C) (holds : Expression.Expr → Prop) (c0 : C)
    (st0 : PathState) : C → PathState → List Obl → Prop
  | start : ObReach sh holds c0 st0 c0 st0 []
  | step {c : C} {st : PathState} {os : List Obl} {c' : C} {st' : PathState} (fuel seed : Nat) :
      ObReach sh holds c0 st0 c st os → st.next ≤ seed →
      (Out.ok c', st') ∈ sh.step fuel c scfg (stepInput sh c st seed) →
      PCHolds holds st' →
      ObReach sh holds c0 st0 c' { st' with segment := [] } (os ++ st'.segment.reverse)

/-- A property `P` of a path's configuration, path state and the obligations recorded on the
    way to it, that each step keeps: from a configuration with `P` that has not ended, at any
    step budget and any symbol seed at or above the path state's counter, the step has an
    outcome that continues with `P` (its path state without the step's obligations, which are
    appended to the obligations oldest first) or stops; or `B` holds there. -/
def StepClosedObls (sh : ProcBodyShape scfg C) (P B : C → PathState → List Obl → Prop) : Prop :=
  ∀ c st os, P c st os → sh.ended c = none → ∀ fuel seed, st.next ≤ seed →
    B c st os ∨ ∃ x ∈ sh.step fuel c scfg (stepInput sh c st seed),
      (∃ c', x.1 = .ok c' ∧ P c' { x.2 with segment := [] } (os ++ x.2.segment.reverse)) ∨
        ∃ r, x.1 = .stop r

/-- A property that steps keep unless `B` holds (`StepClosed`) is one that ignores the
    obligations (`StepClosedObls`). -/
theorem StepClosed.obls {sh : ProcBodyShape scfg C} {P B : C → PathState → Prop}
    (h : StepClosed sh P B) :
    StepClosedObls sh (fun c st _ => P c st) (fun c st _ => B c st) :=
  fun c st _ hp hend fuel seed hseed => h c st hp hend fuel seed hseed

/-- A property `Q` of a path's configuration and path state that every continuing outcome of
    every step at any symbol seed at or above the path state's counter keeps. -/
def StepKeeps (sh : ProcBodyShape scfg C) (Q : C → PathState → Prop) : Prop :=
  ∀ c st, Q c st → ∀ fuel seed, st.next ≤ seed →
    ∀ x ∈ sh.step fuel c scfg (stepInput sh c st seed),
      ∀ c', x.1 = .ok c' → Q c' { x.2 with segment := [] }

/-- A property every step keeps (`StepKeeps`) that holds at the start holds at every
    configuration and path state a run the model follows reaches (`ObReach`). -/
theorem StepKeeps.obReach {sh : ProcBodyShape scfg C} {Q : C → PathState → Prop}
    (hQ : StepKeeps sh Q) {holds : Expression.Expr → Prop} {c0 : C} {st0 : PathState}
    (h0 : Q c0 st0) {c : C} {st : PathState} {os : List Obl}
    (h : ObReach sh holds c0 st0 c st os) : Q c st := by
  induction h with
  | start => exact h0
  | step fuel seed _ hs hx _ ih => exact hQ _ _ ih fuel seed hs _ hx _ rfl

/-- If every step keeps `Q` (`StepKeeps`), and from a configuration with `P` and `Q` each step
    at a fresh seed has an outcome that continues with `P` or stops, unless `B` holds, then
    steps keep `P` and `Q` unless `B` and `Q` hold (`StepClosedObls`). -/
theorem StepClosedObls.and {sh : ProcBodyShape scfg C} {P B : C → PathState → List Obl → Prop}
    {Q : C → PathState → Prop}
    (hP : ∀ c st os, P c st os → Q c st → sh.ended c = none → ∀ fuel seed, st.next ≤ seed →
      B c st os ∨ ∃ x ∈ sh.step fuel c scfg (stepInput sh c st seed),
        (∃ c', x.1 = .ok c' ∧ P c' { x.2 with segment := [] } (os ++ x.2.segment.reverse)) ∨
          ∃ r, x.1 = .stop r)
    (hQ : StepKeeps sh Q) :
    StepClosedObls sh (fun c st os => P c st os ∧ Q c st)
      (fun c st os => B c st os ∧ Q c st) := by
  intro c st os ⟨hp, hq⟩ hend fuel seed hseed
  rcases hP c st os hp hq hend fuel seed hseed with hb | ⟨x, hx, ⟨c', hc', hpc⟩ | hr⟩
  · exact Or.inl ⟨hb, hq⟩
  · exact Or.inr ⟨x, hx, Or.inl ⟨c', hc', hpc, hQ c st hq fuel seed hseed x hx c' hc'⟩⟩
  · exact Or.inr ⟨x, hx, Or.inr hr⟩

/-! ## Tree facts -/

/-- The parent, the condition and the obligations of node `k`, if it is in the tree. -/
private def po (nodes : Array Node) (k : Nat) :
    Option (Option Nat × Option Expression.Expr × Array Obl) :=
  nodes[k]?.map fun n => (n.parent, n.cond, n.obls)

/-- Two trees whose nodes agree on parents, conditions and obligations at every index. -/
private def SameTree (a b : Array Node) : Prop := ∀ k, po a k = po b k

/-- Every node's parent is below it. -/
private def ParentLt (nodes : Array Node) : Prop :=
  ∀ (k : Nat) (n : Node) p, nodes[k]? = some n → n.parent = some p → p < k

/-- No node of the tree has node `i` as its parent. -/
private def IsLeaf (nodes : Array Node) (i : Nat) : Prop :=
  ∀ (k : Nat) (n : Node), nodes[k]? = some n → n.parent ≠ some i

/-- `SameTree` is transitive. -/
private theorem SameTree.trans {a b c : Array Node} (h₁ : SameTree a b) (h₂ : SameTree b c) :
    SameTree a c := fun k => (h₁ k).trans (h₂ k)

/-- Trees that agree on parents and obligations have the same size. -/
private theorem SameTree.size {a b : Array Node} (h : SameTree a b) : a.size = b.size := by
  have key : ∀ {x y : Array Node}, SameTree x y → x.size ≤ y.size := by
    intro x y hxy
    refine Nat.le_of_not_lt fun hlt => ?_
    have hpo := hxy y.size
    simp only [po, Array.getElem?_eq_getElem hlt, Option.map_some,
      Array.getElem?_eq_none (Nat.le_refl _), Option.map_none] at hpo
    cases hpo
  exact Nat.le_antisymm (key h) (key fun k => (h k).symm)

/-- Setting a node's status keeps every node's parent and obligations. -/
private theorem po_setStatus (nodes : Array Node) (i : Nat) (st : NodeStatus) (k : Nat) :
    po (setStatus nodes i st) k = po nodes k := by
  unfold po setStatus
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; cases nodes[i]? <;> rfl
  · rfl

/-- Adding obligations to node `i` keeps every other node's parent and obligations. -/
private theorem po_addObls_ne (nodes : Array Node) (i : Nat) (os : List Obl) {k : Nat}
    (hk : k ≠ i) : po (addObls nodes i os) k = po nodes k := by
  unfold po addObls
  rw [Array.getElem?_modify]
  split
  · rename_i h; exact absurd h.symm hk
  · rfl

/-- Pushing a node keeps every earlier node's parent and obligations. -/
private theorem po_push_lt (nodes : Array Node) (n : Node) {k : Nat} (hk : k < nodes.size) :
    po (nodes.push n) k = po nodes k := by
  unfold po
  have hne : k ≠ nodes.size := by omega
  simp only [Array.getElem?_push, hne, ↓reduceIte]

/-- The obligations on the way to node `j` depend only on the parents and obligations of the
    nodes up to `j`. -/
private theorem chain_congr {a b : Array Node} :
    ∀ j, (∀ k ≤ j, po a k = po b k) → chainObls a j = chainObls b j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro h
  have hj := h j (Nat.le_refl _)
  rw [chainObls.eq_def a j, chainObls.eq_def b j]
  cases ha : a[j]? with
  | none =>
    cases hb : b[j]? with
    | none => rfl
    | some nb => simp [po, ha, hb] at hj
  | some na =>
    cases hb : b[j]? with
    | none => simp [po, ha, hb] at hj
    | some nb =>
      simp only [po, ha, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨hp, -, ho⟩ := hj
      simp only [hp, ho]
      cases nb.parent with
      | none => rfl
      | some p =>
        simp only
        split
        · rename_i hlt; rw [ih p hlt (fun k hk => h k (by omega))]
        · rfl

/-- Trees that agree on parents and obligations have the same obligations on the way to every
    node. -/
private theorem SameTree.chain {a b : Array Node} (h : SameTree a b) (j : Nat) :
    chainObls a j = chainObls b j :=
  chain_congr j fun k _ => h k

/-- The parent and the condition of node `k`, if it is in the tree. -/
private def pcd (nodes : Array Node) (k : Nat) : Option (Option Nat × Option Expression.Expr) :=
  nodes[k]?.map fun n => (n.parent, n.cond)

/-- The conditions on the way to node `j` depend only on the parents and conditions of the nodes
    up to `j`. -/
private theorem conds_congr {a b : Array Node} :
    ∀ j, (∀ k ≤ j, pcd a k = pcd b k) → chainConds a j = chainConds b j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro h
  have hj := h j (Nat.le_refl _)
  rw [chainConds.eq_def a j, chainConds.eq_def b j]
  cases ha : a[j]? with
  | none =>
    cases hb : b[j]? with
    | none => rfl
    | some nb => simp [pcd, ha, hb] at hj
  | some na =>
    cases hb : b[j]? with
    | none => simp [pcd, ha, hb] at hj
    | some nb =>
      simp only [pcd, ha, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨hp, hc⟩ := hj
      simp only [hp, hc]
      cases nb.parent with
      | none => rfl
      | some p =>
        simp only
        split
        · rename_i hlt; rw [ih p hlt (fun k hk => h k (by omega))]
        · rfl

/-- Nodes that agree on parents, conditions and obligations agree on parents and conditions. -/
private theorem pcd_of_po {a b : Array Node} {k : Nat} (h : po a k = po b k) :
    pcd a k = pcd b k := by
  unfold po at h
  unfold pcd
  cases ha : a[k]? <;> cases hb : b[k]? <;> simp_all

/-- Trees that agree on parents, conditions and obligations have the same conditions on the way
    to every node. -/
private theorem SameTree.conds {a b : Array Node} (h : SameTree a b) (j : Nat) :
    chainConds a j = chainConds b j :=
  conds_congr j fun k _ => pcd_of_po (h k)

/-- Adding obligations to a node keeps every node's parent and condition. -/
private theorem pcd_addObls (nodes : Array Node) (i : Nat) (os : List Obl) (k : Nat) :
    pcd (addObls nodes i os) k = pcd nodes k := by
  unfold pcd addObls
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; cases nodes[i]? <;> rfl
  · rfl

/-- Pushing a node keeps every earlier node's parent and condition. -/
private theorem pcd_push_lt (nodes : Array Node) (n : Node) {k : Nat} (hk : k < nodes.size) :
    pcd (nodes.push n) k = pcd nodes k := by
  unfold pcd
  have hne : k ≠ nodes.size := by omega
  simp only [Array.getElem?_push, hne, ↓reduceIte]

/-- The conditions on the way to a node with parent `p` below it and condition `c`: those on the
    way to `p`, then `c`. -/
private theorem chainConds_child {a : Array Node} {k p : Nat} {c : Option Expression.Expr}
    (h : pcd a k = some (some p, c)) (hp : p < k) :
    chainConds a k = chainConds a p ++ c.toList := by
  unfold pcd at h
  cases hk : a[k]? with
  | none => simp [hk] at h
  | some n =>
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [chainConds.eq_def]
    simp only [hk, h1, h2, hp, ↓reduceDIte]

/-- The tree `b` extends the tree `a`: it has at least as many nodes, and the obligations on the
    way to each node of `a` start with those on the way to it in `a`. -/
private def Extends (a b : Array Node) : Prop :=
  a.size ≤ b.size ∧ ∀ i < a.size, chainObls a i <+: chainObls b i

/-- `Extends` is transitive. -/
private theorem Extends.trans {a b c : Array Node} (h₁ : Extends a b) (h₂ : Extends b c) :
    Extends a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun i hi => (h₁.2 i hi).trans (h₂.2 i (Nat.lt_of_lt_of_le hi h₁.1))⟩

/-- A tree that agrees with `a` on parents and obligations extends it. -/
private theorem SameTree.extends {a b : Array Node} (h : SameTree b a) : Extends a b :=
  ⟨Nat.le_of_eq h.size.symm, fun i _ => by rw [h.chain i]; exact List.prefix_refl _⟩

/-- Adding obligations `os` (newest first) to node `i` of the tree appends them, oldest first, to
    the obligations on the way to `i`. -/
private theorem chain_addObls_self (nodes : Array Node) (i : Nat) (os : List Obl)
    (hi : i < nodes.size) :
    chainObls (addObls nodes i os) i = chainObls nodes i ++ os.reverse := by
  have hn : nodes[i]? = some nodes[i] := Array.getElem?_eq_getElem hi
  have ha : (addObls nodes i os)[i]? =
      some { nodes[i] with obls := nodes[i].obls ++ os.reverse.toArray } := by
    simp [addObls, Array.getElem?_modify, hn]
  rw [chainObls.eq_def (addObls nodes i os) i, chainObls.eq_def nodes i, ha, hn]
  simp only
  have hup : (match nodes[i].parent with
      | some p => if _h : p < i then chainObls (addObls nodes i os) p else []
      | none => []) =
      (match nodes[i].parent with
      | some p => if _h : p < i then chainObls nodes p else []
      | none => []) := by
    cases nodes[i].parent with
    | none => rfl
    | some p =>
      simp only
      split
      · rename_i hlt
        exact chain_congr p fun k hk => po_addObls_ne nodes i os (by omega)
      · rfl
  rw [hup]
  simp [List.append_assoc]

/-- Adding obligations to a node no node has as its parent keeps the obligations on the way to
    every other node. -/
private theorem chain_addObls_leaf (nodes : Array Node) (i : Nat) (os : List Obl)
    (hl : IsLeaf nodes i) : ∀ j, j ≠ i → chainObls (addObls nodes i os) j = chainObls nodes j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro hj
  have ha : (addObls nodes i os)[j]? = nodes[j]? := by
    simp only [addObls, Array.getElem?_modify]
    split
    · rename_i h; exact absurd h.symm hj
    · rfl
  rw [chainObls.eq_def (addObls nodes i os) j, chainObls.eq_def nodes j, ha]
  cases hn : nodes[j]? with
  | none => rfl
  | some n =>
    simp only
    have hp := hl j n hn
    cases hpar : n.parent with
    | none => rfl
    | some p =>
      simp only
      split
      · rename_i hlt
        exact congrArg (· ++ n.obls.toList)
          (ih p hlt fun h => hp (hpar.trans (congrArg some h)))
      · rfl

/-- A tree that agrees on parents with one where every parent is below its child has the same
    property. -/
private theorem SameTree.parentLt {a b : Array Node} (h : SameTree a b) (hb : ParentLt b) :
    ParentLt a := by
  intro k n p ha hp
  have hpo := h k
  simp only [po, ha, Option.map_some] at hpo
  cases hk : b[k]? with
  | none => simp [hk] at hpo
  | some m =>
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
    exact hb k m p hk (hpo.1 ▸ hp)

/-- A node no node has as its parent in a tree is so in a tree that agrees on parents. -/
private theorem SameTree.isLeaf {a b : Array Node} (h : SameTree a b) {i : Nat}
    (hb : IsLeaf b i) : IsLeaf a i := by
  intro k n ha hp
  have hpo := h k
  simp only [po, ha, Option.map_some] at hpo
  cases hk : b[k]? with
  | none => simp [hk] at hpo
  | some m =>
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
    exact hb k m hk (hpo.1 ▸ hp)

/-- Every node of `a` is a node of `b` with the same parent. -/
private def SameParents (a b : Array Node) : Prop :=
  ∀ (k : Nat) (n : Node), a[k]? = some n → ∃ m, b[k]? = some m ∧ m.parent = n.parent

/-- Trees that agree on parents and obligations agree on parents. -/
private theorem SameTree.sameParents {a b : Array Node} (h : SameTree a b) : SameParents a b := by
  intro k n ha
  have hpo := h k
  simp only [po, ha, Option.map_some] at hpo
  cases hk : b[k]? with
  | none => simp [hk] at hpo
  | some m =>
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
    exact ⟨m, rfl, hpo.1.symm⟩

/-- Every parent is below its child in a tree whose nodes are nodes of such a tree with the same
    parents. -/
private theorem SameParents.parentLt {a b : Array Node} (h : SameParents a b) (hb : ParentLt b) :
    ParentLt a := by
  intro k n p ha hp
  obtain ⟨m, hm, hmp⟩ := h k n ha
  exact hb k m p hm (hmp ▸ hp)

/-- A node no node has as its parent in `b` is so in a tree whose nodes are nodes of `b` with the
    same parents. -/
private theorem SameParents.isLeaf {a b : Array Node} (h : SameParents a b) {i : Nat}
    (hb : IsLeaf b i) : IsLeaf a i := by
  intro k n ha hp
  obtain ⟨m, hm, hmp⟩ := h k n ha
  exact hb k m hm (hmp ▸ hp)

/-- Adding obligations to a node keeps every node's parent. -/
private theorem sameParents_addObls (nodes : Array Node) (i : Nat) (os : List Obl) :
    SameParents (addObls nodes i os) nodes := by
  intro k n ha
  simp only [addObls, Array.getElem?_modify] at ha
  split at ha
  · cases hk : nodes[k]? with
    | none => simp [hk] at ha
    | some m =>
      simp only [hk, Option.map_some, Option.some.injEq] at ha
      exact ⟨m, rfl, by rw [← ha]⟩
  · exact ⟨n, ha, rfl⟩

/-! ## Placing paths keeps them at their nodes -/

/-- An entry's configuration, path state and node. -/
private def Entry.key (x : Entry C σ) : C × PathState × Nat := (x.cfg, x.st, x.node)

/-- The configurations, path states and nodes of the paths still to run. -/
private def DState.liveKeys (s : DState C σ) : List (C × PathState × Nat) := s.live.map (·.key)

/-- The nodes of the paths still to run are those of their keys. -/
private theorem liveNodes_eq_keys (s : DState C σ) :
    s.liveNodes = s.liveKeys.map (·.2.2) := by
  simp [DState.liveNodes, DState.liveKeys, List.map_map, Function.comp_def, Entry.key]

/-- Under the policy that never merges, ending a path sets its node's status, records it, and
    keeps the keys of the paths still to run. -/
private theorem endPath_keys {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF) :
    (endPath R s e status).nodes = setStatus s.nodes e.node status ∧
      (endPath R s e status).ended = s.ended.push (endedOf R e status) ∧
      (endPath R s e status).liveKeys.Perm s.liveKeys := by
  unfold endPath
  dsimp only
  simp only [hcol, ↓reduceIte]
  exact foldl_join_live hpol (·.key) (fun _ _ => rfl) _ e.joins _ hs

/-! ## Placing outcomes -/

/-- The key a continuing outcome `o` with path state `st` at node `i`, of a step from path
    condition `before`, is placed with: its configuration, its path state without the step's
    obligations, and `i`. A stopped or infeasible (`infeasibleStatus`) outcome has none. -/
private def outKeys (before : List (String × Expression.Expr)) (o : Out C) (st : PathState)
    (i : Nat) : List (C × PathState × Nat) :=
  match o with
  | .ok c' =>
    match infeasibleStatus before st with
    | none => [(c', { st with segment := [] }, i)]
    | some _ => []
  | .stop _ => []

/-- What placing an outcome at node `i` does, from `s` to `u`: the tree's parents and obligations
    stay, every ended path stays and any new one is at `i`, and the keys of the paths still to
    run gain the outcome's key `ks`. -/
private def PlacedAt (s u : DState C σ) (i : Nat) (ks : List (C × PathState × Nat)) : Prop :=
  SameTree u.nodes s.nodes ∧ (∀ x ∈ s.ended, x ∈ u.ended) ∧
    (∀ en ∈ u.ended, en ∈ s.ended ∨ en.node = i) ∧ u.liveKeys.Perm (ks ++ s.liveKeys)

/-- Under the policy that never merges, placing an outcome at
    node `i` keeps the tree's parents and obligations, keeps the ended paths and adds at most one
    at `i`, and adds the outcome's key. -/
private theorem placeOutcome_keys {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ)
    (e : Entry C σ) (b : Nat)
    (joins : List Join) (o : Out C) (st : PathState) (i : Nat) (client : σ)
    (regions : List OpenRegion) (hs : s.WF) (hj : ∀ j ∈ joins, j.fork < s.waiting.size) :
    PlacedAt s (placeOutcome R s e b joins o st i client regions) i (outKeys e.st.pc o st i) := by
  -- Ending the outcome's path at node `i` is `PlacedAt` `i` with no key.
  have hend : ∀ (e' : Entry C σ) status, e'.node = i →
      PlacedAt s (endPath R s e' status) i [] := by
    intro e' status hi
    obtain ⟨hn, he, hl⟩ := endPath_keys hpol hcol s e' status hs
    refine ⟨fun k => by rw [hn]; exact po_setStatus _ _ _ _, fun x hx => ?_, fun en hen => ?_, ?_⟩
    · rw [he]; exact Array.mem_push.2 (Or.inl hx)
    · rw [he] at hen
      rcases Array.mem_push.1 hen with h | rfl
      · exact Or.inl h
      · exact Or.inr hi
    · simpa using hl
  unfold placeOutcome
  cases o with
  | ok c' =>
    cases hinf : infeasibleStatus e.st.pc st with
    | none =>
      simp only [outKeys, hinf, place]
      obtain ⟨hn, he, hl⟩ := placeF_live hpol (·.key) (fun _ _ => rfl) _ s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } hs hj
      exact ⟨fun k => by rw [hn], fun x hx => he ▸ hx, fun en hen => Or.inl (he ▸ hen), hl⟩
    | some status =>
      simp only [outKeys, hinf]
      exact hend _ status rfl
  | stop r => exact hend _ (.stopped r) rfl

/-- Under the policy that never merges, placing a target of a
    step is `PlacedAt` its node with its outcome's key. -/
private theorem placeTarget_keys {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) (hw : u.WF) (hz : u.waiting.size = N) :
    PlacedAt u (placeTarget R e b outs mkJoin rid t u) t.2.2.1
      (outKeys e.st.pc t.1 t.2.1 t.2.2.1) := by
  obtain ⟨o, st, i, side⟩ := t
  have key := fun X client regions => placeOutcome_keys hpol hcol { u with obls := X } e b
    (mkJoin side) o st i client regions hw (fun j h => hz ▸ hj side j h)
  unfold placeTarget
  dsimp only
  simp only [hcol, ↓reduceIte]
  split
  · exact key _ _ _
  · exact key _ _ _

/-- Under the policy that never merges, placing the targets of
    a step keeps the tree's parents and obligations and the ended paths, adds ended paths only at
    the targets' nodes, and adds the targets' keys. -/
private theorem foldr_keys {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), u.WF →
    u.waiting.size = N →
    SameTree (T.foldr (placeTarget R e b outs mkJoin rid) u).nodes u.nodes ∧
      (∀ x ∈ u.ended, x ∈ (T.foldr (placeTarget R e b outs mkJoin rid) u).ended) ∧
      (∀ en ∈ (T.foldr (placeTarget R e b outs mkJoin rid) u).ended,
        en ∈ u.ended ∨ en.node ∈ T.map (·.2.2.1)) ∧
      (T.foldr (placeTarget R e b outs mkJoin rid) u).liveKeys.Perm
        (T.flatMap (fun t => outKeys e.st.pc t.1 t.2.1 t.2.2.1) ++ u.liveKeys)
  | [], u, _, _ => ⟨fun _ => rfl, fun _ h => h, fun en h => Or.inl h, by simp⟩
  | t :: T, u, hw, hz => by
    obtain ⟨h1, h2, h3, h4⟩ := foldr_keys hpol hcol e b outs mkJoin rid N hj T u hw hz
    obtain ⟨_, hw', hzw', _⟩ := foldr_kept (E := fun _ _ => True) (N := N)
      (fun _ _ _ _ _ => trivial) T
      (fun t' _ u' hu hzu =>
        let h := placeTarget_ok hpol hcol e b outs mkJoin rid N hj t' u' hu hzu
        ⟨h.1, h.2.1, h.2.2.1, trivial⟩) u hw hz
    obtain ⟨g1, g2, g3, g4⟩ := placeTarget_keys hpol hcol e b outs mkJoin rid N hj t _ hw' hzw'
    simp only [List.foldr_cons]
    refine ⟨g1.trans h1, fun x hx => g2 x (h2 x hx), fun en hen => ?_, ?_⟩
    · rcases g3 en hen with h | h
      · rcases h3 en h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')
      · exact Or.inr (h ▸ List.mem_cons_self ..)
    · refine g4.trans ?_
      simp only [List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ h4

/-- A node of `a` at an index where `a` and `b` agree on parents and obligations is a node of `b`
    with the same parent. -/
private theorem parent_of_po {a b : Array Node} {k : Nat} {n : Node} (h : po a k = po b k)
    (ha : a[k]? = some n) : ∃ m, b[k]? = some m ∧ m.parent = n.parent := by
  simp only [po, ha, Option.map_some] at h
  cases hk : b[k]? with
  | none => simp [hk] at h
  | some m =>
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨m, rfl, h.1.symm⟩

/-! ## Putting a step's outcomes in the tree -/

/-- What `placeInTree` does to the obligations on the way to each node, for an entry at a node no
    node has as its parent: every parent stays below its child; the way to every other node of
    the tree keeps its obligations, and a node no node has as its parent stays so; and the way
    to each outcome's node holds the obligations on the way to the entry's node followed by the
    outcome's, oldest first, at a node no node has as its parent. -/
private theorem placeInTree_chain (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (he : e.node < nodes.size) (hpl : ParentLt nodes) (hle : IsLeaf nodes e.node) :
    ParentLt (placeInTree nodes e outs).1 ∧
      (∀ j < nodes.size, j ≠ e.node →
        chainObls (placeInTree nodes e outs).1 j = chainObls nodes j) ∧
      (∀ j < nodes.size, j ≠ e.node → IsLeaf nodes j → IsLeaf (placeInTree nodes e outs).1 j) ∧
      nodes.size ≤ (placeInTree nodes e outs).1.size ∧
      chainObls nodes e.node <+: chainObls (placeInTree nodes e outs).1 e.node ∧
      ∀ t ∈ (placeInTree nodes e outs).2,
        chainObls (placeInTree nodes e outs).1 t.2.2.1 =
          chainObls nodes e.node ++ t.2.1.segment.reverse ∧
        IsLeaf (placeInTree nodes e outs).1 t.2.2.1 := by
  -- The fold over the indexed outcomes pushes one child of the entry's node per outcome.
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      nodes.size ≤ ns.size → (∀ k < nodes.size, po ns k = po nodes k) → ParentLt ns →
      (∀ (k : Nat) (n : Node), nodes.size ≤ k → ns[k]? = some n → n.parent = some e.node) →
      (∀ t ∈ ts, nodes.size ≤ t.2.2.1 ∧ t.2.2.1 < ns.size ∧
        chainObls ns t.2.2.1 = chainObls nodes e.node ++ t.2.1.segment.reverse) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      nodes.size ≤ r.1.size ∧ (∀ k < nodes.size, po r.1 k = po nodes k) ∧ ParentLt r.1 ∧
        (∀ (k : Nat) (n : Node), nodes.size ≤ k → r.1[k]? = some n → n.parent = some e.node) ∧
        (∀ t ∈ r.2, nodes.size ≤ t.2.2.1 ∧ t.2.2.1 < r.1.size ∧
          chainObls r.1 t.2.2.1 = chainObls nodes e.node ++ t.2.1.segment.reverse) := by
    intro l
    induction l with
    | nil => intro ns ts h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩
    | cons x l ih =>
      intro ns ts h1 h2 h3 h4 h5
      simp only [List.foldl_cons]
      let nd : Node := { parent := some e.node, cond := x.1.2.pc.head?.map (·.2),
                         startPc := x.1.2.pc, startDefs := x.1.2.defs }
      have hsz : (addObls (ns.push nd) ns.size x.1.2.segment).size = ns.size + 1 := by
        simp [size_addObls]
      -- Indices below `ns.size` keep their parents and obligations.
      have hpo : ∀ k < ns.size, po (addObls (ns.push nd) ns.size x.1.2.segment) k = po ns k := by
        intro k hk
        rw [po_addObls_ne _ _ _ (by omega), po_push_lt _ _ hk]
      have hpar : SameParents (addObls (ns.push nd) ns.size x.1.2.segment) (ns.push nd) :=
        sameParents_addObls _ _ _
      have hpush : ∀ (k : Nat) (n : Node), (ns.push nd)[k]? = some n →
          (k = ns.size ∧ n = nd) ∨ (k < ns.size ∧ ns[k]? = some n) := by
        intro k n hk
        rw [Array.getElem?_push] at hk
        split at hk
        · rename_i h; exact Or.inl ⟨h, (Option.some.inj hk).symm⟩
        · exact Or.inr ⟨(Array.getElem?_eq_some_iff.1 hk).1, hk⟩
      refine ih (addObls (ns.push nd) ns.size x.1.2.segment)
        (ts ++ [(x.1.1, x.1.2, ns.size, x.2 == 0)]) ?_ ?_ ?_ ?_ ?_
      · omega
      · intro k hk; rw [hpo k (by omega)]; exact h2 k hk
      · intro k n p hk hp
        obtain ⟨m, hm, hmp⟩ := hpar k n hk
        rcases hpush k m hm with ⟨hk', hmnd⟩ | ⟨_, hm'⟩
        · have h' : nd.parent = some p := hmnd ▸ hmp.trans hp
          have hnode : e.node = p := Option.some.inj h'
          omega
        · exact h3 k m p hm' (hmp ▸ hp)
      · intro k n hk hn
        obtain ⟨m, hm, hmp⟩ := hpar k n hn
        rcases hpush k m hm with ⟨_, hmnd⟩ | ⟨_, hm'⟩
        · rw [← hmp, hmnd]
        · exact hmp ▸ h4 k m hk hm'
      · intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · obtain ⟨a, b', c⟩ := h5 t ht
          refine ⟨a, by omega, ?_⟩
          rw [chain_congr t.2.2.1 fun k hk => hpo k (by omega)]
          exact c
        · refine ⟨h1, by dsimp only; omega, ?_⟩
          dsimp only
          rw [chain_addObls_self _ _ _ (by simp)]
          congr 1
          rw [chainObls.eq_def (ns.push nd) ns.size]
          simp only [Array.getElem?_push, ↓reduceIte, nd]
          have hlt : e.node < ns.size := by omega
          simp only [hlt, ↓reduceDIte, List.append_nil]
          rw [chain_congr e.node fun k hk => po_push_lt _ _ (by omega),
            chain_congr e.node fun k hk => h2 k (by omega)]
  unfold placeInTree
  split
  · rename_i o st
    refine ⟨(sameParents_addObls _ _ _).parentLt hpl,
      fun j _ hj => chain_addObls_leaf _ _ _ hle j hj,
      fun j _ _ hl => (sameParents_addObls _ _ _).isLeaf hl, by simp [size_addObls],
      by rw [chain_addObls_self _ _ _ he]; exact List.prefix_append _ _, ?_⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨chain_addObls_self _ _ _ he, (sameParents_addObls _ _ _).isLeaf hle⟩
  · have hst : SameTree (setStatus nodes e.node .forked) nodes := po_setStatus _ _ _
    obtain ⟨h1, h2, h3, h4, h5⟩ := hfold outs.zipIdx (setStatus nodes e.node .forked) []
      (by simp [size_setStatus]) (fun k _ => hst k) (hst.sameParents.parentLt hpl)
      (fun k n hk hn => by
        have hsz : (setStatus nodes e.node .forked).size = nodes.size := size_setStatus _ _ _
        rw [Array.getElem?_eq_none (by omega)] at hn; cases hn)
      (by simp)
    refine ⟨h3, fun j hj _ => chain_congr j fun k hk => h2 k (by omega), ?_,
      by simpa [size_setStatus] using h1,
      by rw [chain_congr e.node fun k hk => h2 k (by omega)]; exact List.prefix_refl _, ?_⟩
    · intro j hj hne hl k n hk hp
      by_cases hkn : k < nodes.size
      · obtain ⟨m, hm, hmp⟩ := parent_of_po (h2 k hkn) hk
        exact hl k m hm (hmp ▸ hp)
      · have := h4 k n (by omega) hk
        rw [this] at hp
        exact hne (Option.some.inj hp).symm
    · intro t ht
      obtain ⟨a, _, c⟩ := h5 t ht
      refine ⟨c, fun k n hk hp => ?_⟩
      by_cases hkn : k < nodes.size
      · have := h3 k n _ hk hp; omega
      · have hk' := h4 k n (by omega) hk
        rw [hk'] at hp
        have := Option.some.inj hp; omega

/-- What `placeInTree` does to the conditions on the way to each node: every node of the tree
    keeps them; and either the step had one outcome, placed at the entry's node, or each
    outcome's node is a new child of the entry's node whose condition is the newest entry of the
    outcome's path condition. -/
private theorem placeInTree_conds (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (he : e.node < nodes.size) :
    (∀ j < nodes.size, chainConds (placeInTree nodes e outs).1 j = chainConds nodes j) ∧
      ((outs.length = 1 ∧ ∀ t ∈ (placeInTree nodes e outs).2, t.2.2.1 = e.node) ∨
        (outs.length ≠ 1 ∧
          ∀ t ∈ (placeInTree nodes e outs).2, chainConds (placeInTree nodes e outs).1 t.2.2.1 =
            chainConds nodes e.node ++ (t.2.1.pc.head?.map (·.2)).toList)) := by
  -- The fold over the indexed outcomes pushes one child of the entry's node per outcome.
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      nodes.size ≤ ns.size → (∀ k < nodes.size, pcd ns k = pcd nodes k) →
      (∀ t ∈ ts, nodes.size ≤ t.2.2.1 ∧ t.2.2.1 < ns.size ∧
        pcd ns t.2.2.1 = some (some e.node, t.2.1.pc.head?.map (·.2))) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      nodes.size ≤ r.1.size ∧ (∀ k < nodes.size, pcd r.1 k = pcd nodes k) ∧
        (∀ t ∈ r.2, nodes.size ≤ t.2.2.1 ∧ t.2.2.1 < r.1.size ∧
          pcd r.1 t.2.2.1 = some (some e.node, t.2.1.pc.head?.map (·.2))) := by
    intro l
    induction l with
    | nil => intro ns ts h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons x l ih =>
      intro ns ts h1 h2 h3
      simp only [List.foldl_cons]
      let nd : Node := { parent := some e.node, cond := x.1.2.pc.head?.map (·.2),
                         startPc := x.1.2.pc, startDefs := x.1.2.defs }
      have hpc : ∀ k < ns.size, pcd (addObls (ns.push nd) ns.size x.1.2.segment) k = pcd ns k :=
        fun k hk => by rw [pcd_addObls, pcd_push_lt _ _ hk]
      refine ih (addObls (ns.push nd) ns.size x.1.2.segment)
        (ts ++ [(x.1.1, x.1.2, ns.size, x.2 == 0)]) (by simp [size_addObls]; omega) ?_ ?_
      · intro k hk; rw [hpc k (by omega)]; exact h2 k hk
      · intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · obtain ⟨a, b, c⟩ := h3 t ht
          exact ⟨a, by simp [size_addObls]; omega, by rw [hpc _ b]; exact c⟩
        · refine ⟨h1, by simp [size_addObls], ?_⟩
          dsimp only
          rw [pcd_addObls]
          simp [pcd, nd]
  unfold placeInTree
  split
  · rename_i o st
    refine ⟨fun j _ => conds_congr j fun k _ => pcd_addObls _ _ _ _, Or.inl ⟨rfl, ?_⟩⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht; rfl
  · rename_i hne
    have hst : ∀ k, pcd (setStatus nodes e.node .forked) k = pcd nodes k :=
      fun k => pcd_of_po (po_setStatus _ _ _ _)
    obtain ⟨h1, h2, h3⟩ := hfold outs.zipIdx (setStatus nodes e.node .forked) []
      (by simp [size_setStatus]) (fun k _ => hst k) (by simp)
    have hl : outs.length ≠ 1 := fun hl => by
      match outs, hl with
      | [x], _ => exact hne x.1 x.2 rfl
    refine ⟨fun j hj => conds_congr j fun k hk => h2 k (by omega), Or.inr ⟨hl, fun t ht => ?_⟩⟩
    obtain ⟨a, _, c⟩ := h3 t ht
    rw [chainConds_child c (by omega), conds_congr e.node fun k hk => h2 k (by omega)]

/-! ## The invariant -/

/-- An ended path that, if it finished, finished at a configuration with `P` for the obligations
    on the way to its node in `nodes`, with that configuration's environment; and, if it is
    infeasible, is infeasible at a configuration with `P` for those obligations
    (`InfeasibleWith`). -/
private def EndsObls (sh : ProcBodyShape scfg C) (P : C → PathState → List Obl → Prop)
    (nodes : Array Node) (en : Ended σ) : Prop :=
  (en.status = .finished → ∃ c, P c en.st (chainObls nodes en.node) ∧
    en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∧
  ∀ l, en.status = .infeasible l →
    InfeasibleWith sh (fun c st => P c st (chainObls nodes en.node)) en l

/-- `EndsObls` depends on the tree only through the obligations on the way to the path's
    node. -/
private theorem EndsObls.congr {sh : ProcBodyShape scfg C} {P : C → PathState → List Obl → Prop}
    {a b : Array Node} {en : Ended σ} (h : chainObls b en.node = chainObls a en.node)
    (hf : EndsObls sh P a en) : EndsObls sh P b en := by
  refine ⟨fun hfin => ?_, fun l hl => ?_⟩
  · obtain ⟨c, hp, henv, hend⟩ := hf.1 hfin
    exact ⟨c, by rw [h]; exact hp, henv, hend⟩
  · obtain ⟨c, hp, hwhy⟩ := hf.2 l hl
    exact ⟨c, by rw [h]; exact hp, hwhy⟩

/-- A path condition `pc` that ends with an entry `(l, a)` a step at a configuration `c` added, at
    its step budget and a fresh seed, to the path condition of a path state `st0` with `P` for
    obligations `os` that start the way to node `i`: the entry `E` gives for `c` and `st0`, whose
    condition `a` fails under `H`; `pc` is that path condition with the entry and any later ones. -/
private def TieData (sh : ProcBodyShape scfg C) (P : C → PathState → List Obl → Prop)
    (H : Expression.Expr → Prop) (E : C → PathState → Option (String × Expression.Expr))
    (nodes : Array Node) (i : Nat) (pc : List (String × Expression.Expr)) : Prop :=
  ∃ c st0 os l a new, P c st0 os ∧ os <+: chainObls nodes i ∧ E c st0 = some (l, a) ∧ ¬ H a ∧
    pc = new ++ (l, a) :: st0.pc ∧ ∃ fuel seed, st0.next ≤ seed ∧
      ∃ x ∈ sh.step fuel c scfg (stepInput sh c st0 seed), x.2.pc = (l, a) :: st0.pc

/-- A path at node `i` with path state `st` that a run under the model `H` follows through the
    tree's forks (`ChainHolds`), with a path condition that ends with an entry that fails under
    `H`, added where `TieData` says. -/
private def TiedAt (sh : ProcBodyShape scfg C) (P : C → PathState → List Obl → Prop)
    (H : Expression.Expr → Prop) (E : C → PathState → Option (String × Expression.Expr))
    (nodes : Array Node) (i : Nat) (st : PathState) : Prop :=
  ChainHolds H nodes i ∧ TieData sh P H E nodes i st.pc

/-- `TieData` carries over to a tree in which the obligations on the way to the node start with
    those of the tree before. -/
private theorem TieData.mono {sh : ProcBodyShape scfg C} {P : C → PathState → List Obl → Prop}
    {H : Expression.Expr → Prop} {E : C → PathState → Option (String × Expression.Expr)}
    {a b : Array Node} {i j : Nat} {pc : List (String × Expression.Expr)}
    (h : chainObls a i <+: chainObls b j) (ht : TieData sh P H E a i pc) :
    TieData sh P H E b j pc := by
  obtain ⟨c, st0, os, l, x, new, hp, hos, rest⟩ := ht
  exact ⟨c, st0, os, l, x, new, hp, hos.trans h, rest⟩

/-- `TieData` carries over to a path condition with more entries in front. -/
private theorem TieData.ext {sh : ProcBodyShape scfg C} {P : C → PathState → List Obl → Prop}
    {H : Expression.Expr → Prop} {E : C → PathState → Option (String × Expression.Expr)}
    {nodes : Array Node} {i : Nat} {pc : List (String × Expression.Expr)}
    (ht : TieData sh P H E nodes i pc) (new' : List (String × Expression.Expr)) :
    TieData sh P H E nodes i (new' ++ pc) := by
  obtain ⟨c, st0, os, l, x, new, hp, hos, he, hx, hpc, rest⟩ := ht
  exact ⟨c, st0, os, l, x, new' ++ new, hp, hos, he, hx, by rw [hpc, List.append_assoc], rest⟩

/-- The invariant, for a model `H`: a path still to run has `P` for the obligations on the way
    to its node, a counter at most the explorer's, and a node `H` follows (`ChainHolds`); or an
    ended path is `EndsObls`; or `B` held at a configuration with `P` for obligations that start
    the way to some node of the tree; or a path still to run or an ended path is `TiedAt` its
    node. -/
private def OWit (sh : ProcBodyShape scfg C) (P B : C → PathState → List Obl → Prop)
    (H : Expression.Expr → Prop) (E : C → PathState → Option (String × Expression.Expr))
    (s : DState C σ) : Prop :=
  (∃ y ∈ s.live, P y.cfg y.st (chainObls s.nodes y.node) ∧ y.st.next ≤ s.next ∧
      ChainHolds H s.nodes y.node) ∨
    (∃ en ∈ s.ended, EndsObls sh P s.nodes en) ∨
    (∃ c st os, P c st os ∧ B c st os ∧ ∃ i < s.nodes.size, os <+: chainObls s.nodes i) ∨
    (∃ y ∈ s.live, TiedAt sh P H E s.nodes y.node y.st) ∨
    ∃ en ∈ s.ended, TiedAt sh P H E s.nodes en.node en.st

/-- The invariant carries over to a state that keeps the keys of the paths still to run, keeps
    the ended paths, keeps the obligations and conditions on the way to their nodes, extends the
    tree, and does not lower the counter. -/
private theorem OWit.transfer {sh : ProcBodyShape scfg C} {P B : C → PathState → List Obl → Prop}
    {H : Expression.Expr → Prop} {E : C → PathState → Option (String × Expression.Expr)}
    {s s' : DState C σ} (hl : ∀ x ∈ s.live, ∃ y ∈ s'.live, x.key = y.key)
    (he : ∀ x ∈ s.ended, x ∈ s'.ended)
    (hcl : ∀ x ∈ s.live, chainObls s'.nodes x.node = chainObls s.nodes x.node)
    (hce : ∀ x ∈ s.ended, chainObls s'.nodes x.node = chainObls s.nodes x.node)
    (hdl : ∀ x ∈ s.live, chainConds s'.nodes x.node = chainConds s.nodes x.node)
    (hde : ∀ x ∈ s.ended, chainConds s'.nodes x.node = chainConds s.nodes x.node)
    (hx : Extends s.nodes s'.nodes)
    (hn : s.next ≤ s'.next) (h : OWit sh P B H E s) : OWit sh P B H E s' := by
  rcases h with ⟨x, hx, hp, hle, hc⟩ | ⟨en, hen, hf⟩ | hb | ⟨x, hx, hc, hnp⟩ |
      ⟨en, hen, hc, hnp⟩
  · obtain ⟨y, hy, hxy⟩ := hl x hx
    simp only [Entry.key, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    refine Or.inl ⟨y, hy, ?_, ?_, fun g hg => hc g ?_⟩
    · rw [← h1, ← h2, ← h3, hcl x hx]; exact hp
    · rw [← h2]; exact Nat.le_trans hle hn
    · rw [← hdl x hx, h3]; exact hg
  · exact Or.inr (Or.inl ⟨en, he en hen, hf.congr (hce en hen)⟩)
  · obtain ⟨c, st, os, hp, hb, i, hi, hpre⟩ := hb
    exact Or.inr (Or.inr (Or.inl ⟨c, st, os, hp, hb, i, Nat.lt_of_lt_of_le hi hx.1,
      hpre.trans (hx.2 i hi)⟩))
  · obtain ⟨y, hy, hxy⟩ := hl x hx
    simp only [Entry.key, Prod.mk.injEq] at hxy
    obtain ⟨_, h2, h3⟩ := hxy
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, fun g hg => hc g ?_, ?_⟩)))
    · rw [← hdl x hx, h3]; exact hg
    · rw [← h2]
      exact hnp.mono (by rw [← h3, hcl x hx]; exact List.prefix_refl _)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨en, he en hen,
      fun g hg => hc g (by rw [← hde en hen]; exact hg),
      hnp.mono (by rw [hce en hen]; exact List.prefix_refl _)⟩)))

/-- `StepClosedObls`, with a third way out for a model `H`: every outcome of the step has a path
    condition that fails under `H`. -/
private def StepClosedOblsUnder (sh : ProcBodyShape scfg C) (P B : C → PathState → List Obl → Prop)
    (H : Expression.Expr → Prop) : Prop :=
  ∀ c st os, P c st os → sh.ended c = none → ∀ fuel seed, st.next ≤ seed →
    B c st os ∨ (∀ x ∈ sh.step fuel c scfg (stepInput sh c st seed), ¬ PCHolds H x.2) ∨
      ∃ x ∈ sh.step fuel c scfg (stepInput sh c st seed),
        (∃ c', x.1 = .ok c' ∧ P c' { x.2 with segment := [] } (os ++ x.2.segment.reverse)) ∨
          ∃ r, x.1 = .stop r

/-- A key among the keys of the paths still to run is some such path's key. -/
private theorem mem_liveKeys {s : DState C σ} {k : C × PathState × Nat} (h : k ∈ s.liveKeys) :
    ∃ y ∈ s.live, y.key = k := List.mem_map.1 h

/-- A path still to run has its key among the keys of the paths still to run. -/
private theorem key_mem_liveKeys {s : DState C σ} {x : Entry C σ} (h : x ∈ s.live) :
    x.key ∈ s.liveKeys := List.mem_map_of_mem h

/-- A node of a path still to run is the node of a key of the paths still to run. -/
private theorem mem_liveNodes_keys {s : DState C σ} {i : Nat} (h : i ∈ s.liveNodes) :
    ∃ k ∈ s.liveKeys, k.2.2 = i := by
  rw [liveNodes_eq_keys] at h; exact List.mem_map.1 h

/-- The key of a continuing outcome is at the outcome's node. -/
private theorem outKeys_node {before : List (String × Expression.Expr)} {o : Out C}
    {st : PathState} {i : Nat} {k : C × PathState × Nat}
    (h : k ∈ outKeys before o st i) : k.2.2 = i := by
  cases o with
  | ok c' =>
    simp only [outKeys] at h
    split at h
    · simp only [List.mem_singleton] at h; rw [h]
    · simp at h
  | stop r => simp [outKeys] at h

/-! ## A step keeps the invariant -/

/-- Under the policy that never merges, ending a path at a node no other path is at keeps every
    parent below its child and every live node one no node has as its parent; it keeps the
    invariant, and gives it if the path has `P` for the obligations on the way to its node and
    ends as `finished` only at a finished configuration, or if it is `TiedAt` its node. -/
private theorem endPath_obls {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {P B : C → PathState → List Obl → Prop}
    {H : Expression.Expr → Prop} {E : C → PathState → Option (String × Expression.Expr)}
    (s : DState C σ) (e : Entry C σ)
    (status : NodeStatus) (hs : s.WF) (hpl : ParentLt s.nodes)
    (hlf : ∀ i ∈ s.liveNodes, IsLeaf s.nodes i)
    (hfs : status = .finished → R.sh.ended e.cfg = some .finished)
    (hfi : ∀ l, status = .infeasible l → R.sh.ended e.cfg = some (.infeasible l)) :
    ParentLt (endPath R s e status).nodes ∧
      (∀ i ∈ (endPath R s e status).liveNodes, IsLeaf (endPath R s e status).nodes i) ∧
      (OWit R.sh P B H E s ∨ P e.cfg e.st (chainObls s.nodes e.node) ∨
          TiedAt R.sh P H E s.nodes e.node e.st →
        OWit R.sh P B H E (endPath R s e status)) := by
  obtain ⟨hn, hen, hl⟩ := endPath_keys hpol hcol s e status hs
  have hst : SameTree (endPath R s e status).nodes s.nodes := fun k => by
    rw [hn]; exact po_setStatus _ _ _ _
  refine ⟨hst.parentLt hpl, fun i hi => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_liveNodes_keys hi
    obtain ⟨y, hy, rfl⟩ := mem_liveKeys (hl.mem_iff.1 hk)
    exact hst.isLeaf (hlf _ (List.mem_map_of_mem hy))
  · rintro (hw | hp | ⟨hc, hnp⟩)
    · refine OWit.transfer (fun x hx => ?_) (fun x hx => hen ▸ Array.mem_push.2 (Or.inl hx))
        (fun _ _ => hst.chain _) (fun _ _ => hst.chain _) (fun _ _ => hst.conds _)
        (fun _ _ => hst.conds _) hst.extends
        (Nat.le_of_eq (endPath_frame (R := R) hpol s e status).2.symm) hw
      obtain ⟨y, hy, hk⟩ := mem_liveKeys (hl.mem_iff.2 (key_mem_liveKeys hx))
      exact ⟨y, hy, hk.symm⟩
    · have hp' : P e.cfg e.st (chainObls (endPath R s e status).nodes e.node) := by
        rw [hst.chain]; exact hp
      exact Or.inr (Or.inl ⟨endedOf R e status, hen ▸ Array.mem_push.2 (Or.inr rfl),
        fun hfin => ⟨e.cfg, hp', rfl, hfs hfin⟩, fun l hl => ⟨e.cfg, hp', Or.inl (hfi l hl)⟩⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨endedOf R e status,
        hen ▸ Array.mem_push.2 (Or.inr rfl), fun g hg => hc g ?_,
        hnp.mono (by rw [hst.chain]; exact List.prefix_refl _)⟩)))
      rw [hst.conds] at hg; exact hg

/-- Under the policy that never merges, advancing a path at a fresh node no node has as its
    parent keeps every parent below its child and every live node one no node has as its parent.
    For a `P` that implies the path condition holds under `H`; steps that add path-condition
    entries only at the front (`StepExt`, needed only if some condition fails under `H`), are
    `StepForks` and `StepTotal` under `H` away from configurations with `A`, and at those add
    only the entry `E` gives (`StepAssumeAdds`); and a `P` that steps keep unless `B` holds or
    every outcome fails `H` (`StepClosedOblsUnder`): it keeps the invariant, and gives it if the
    path has `P` for the obligations on the way to its node, a counter at most the explorer's and
    a node `H` follows, or if it is `TiedAt` its node. -/
private theorem stepPath_obls {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true)
    {P B : C → PathState → List Obl → Prop} {H : Expression.Expr → Prop} {A : C → Prop}
    {E : C → PathState → Option (String × Expression.Expr)}
    (hPH : ∀ c st os, P c st os → PCHolds H st) (hext : (∃ a, ¬ H a) → StepExt R.sh)
    (hforks : StepForks R.sh H) (htot : StepTotal R.sh H A) (hadds : StepAssumeAdds R.sh A E)
    (hcl : StepClosedOblsUnder R.sh P B H)
    (s : DState C σ) (e : Entry C σ) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hN : s.Nodes) (hfe : Fresh s e.node)
    (hpl : ParentLt s.nodes) (hlf : ∀ i ∈ s.liveNodes, IsLeaf s.nodes i)
    (hle : IsLeaf s.nodes e.node) :
    ParentLt (stepPath R s e).nodes ∧
      (∀ i ∈ (stepPath R s e).liveNodes, IsLeaf (stepPath R s e).nodes i) ∧
      (OWit R.sh P B H E s ∨ (P e.cfg e.st (chainObls s.nodes e.node) ∧ e.st.next ≤ s.next ∧
          ChainHolds H s.nodes e.node) ∨ TiedAt R.sh P H E s.nodes e.node e.st →
        OWit R.sh P B H E (stepPath R s e)) := by
  have hend' : ∀ status, (status = .finished → R.sh.ended e.cfg = some .finished) →
      (∀ l, status = .infeasible l → R.sh.ended e.cfg = some (.infeasible l)) →
      ParentLt (endPath R s e status).nodes ∧
      (∀ i ∈ (endPath R s e status).liveNodes, IsLeaf (endPath R s e status).nodes i) ∧
      (OWit R.sh P B H E s ∨ (P e.cfg e.st (chainObls s.nodes e.node) ∧ e.st.next ≤ s.next ∧
          ChainHolds H s.nodes e.node) ∨ TiedAt R.sh P H E s.nodes e.node e.st →
        OWit R.sh P B H E (endPath R s e status)) := fun status hfs hfi => by
    obtain ⟨a, b, c⟩ := endPath_obls (P := P) (B := B) (H := H) (E := E) hpol hcol s e status hs
      hpl hlf
      hfs hfi
    exact ⟨a, b, fun h => c (h.imp_right (Or.imp_left And.left))⟩
  unfold stepPath
  split
  · rename_i status hend
    exact hend' status (fun h => h ▸ hend) (fun _ h => h ▸ hend)
  · rename_i hend
    split
    · exact hend' _ (fun h => by cases h) (fun _ h => by cases h)
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact hend' _ (fun h => by cases h) (fun _ h => by cases h)
      rename_i hne
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, he3, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      have hf3 := (openJoin_frame R.sh (recordStep R s e outs) e outs).2
      have hRN := recordStep_next R s e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj
        at hw3 hj3 hn3 he3 hk3 hf3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 he3 hk3 hf3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have he3' : s3.ended = s.ended := he3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      obtain ⟨c1, c2, c3, c5, c6, c4⟩ := placeInTree_chain s3.nodes e outs (hn3' ▸ hfe.1)
        (hn3' ▸ hpl) (hn3' ▸ hle)
      have cc := placeInTree_conds s3.nodes e outs (hn3' ▸ hfe.1)
      have htg := placeInTree_targets s3.nodes e outs
      generalize hpt : placeInTree s3.nodes e outs = pt at c1 c2 c3 c5 c6 c4 cc htg
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at c1 c2 c3 c5 c6 c4 cc htg ⊢
      rw [hn3'] at c2 c3 c5 c6 c4 cc
      have hx1 : Extends s.nodes nodes := ⟨c5, fun j hj => by
        by_cases hje : j = e.node
        · subst hje; exact c6
        · rw [c2 j hj hje]; exact List.prefix_refl _⟩
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      obtain ⟨f1, f2, _, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      obtain ⟨_, _, _, hp5⟩ := foldr_kept (E := fun t s => Placed e.st.pc t.1 t.2.1 t.2.2.1 s)
        (N := s3.waiting.size) (placed_kept_target e.st.pc) targets
        (fun t _ =>
          placeTarget_ok hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 t)
        _ hw4 rfl
      have hun :=
        foldr_placeTarget_next R hpol e b outs mkJoin s.nextRegion targets { s3 with nodes }
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f2 f4 hp5 hun ⊢
      have hun' : u.next = (recordStep R s e outs).next := hun.trans hf3
      have hk4 : ({ s3 with nodes } : DState C σ).liveKeys = s.liveKeys := hk3'
      rw [hk4] at f4
      have hx : Extends s.nodes u.nodes := hx1.trans f1.extends
      -- The node of each outcome is one `H` follows if the entry's node is and, at a fork, the
      -- outcome's newest path-condition entry holds.
      have hct : ∀ t ∈ targets, ChainHolds H s.nodes e.node →
          (outs.length ≤ 1 ∨ ∀ p, t.2.1.pc.head? = some p → H p.2) →
          ChainHolds H u.nodes t.2.2.1 := by
        intro t ht hc hh g hg
        rw [f1.conds] at hg
        rcases cc.2 with ⟨_, hnode⟩ | ⟨hl1, hch⟩
        · rw [hnode t ht, cc.1 _ hfe.1] at hg; exact hc g hg
        · rw [hch t ht] at hg
          rcases List.mem_append.1 hg with hg | hg
          · exact hc g hg
          · rcases hh with hh | hh
            · exact absurd (Nat.le_antisymm hh
                (List.length_pos_iff.2 (by simpa using hne))) hl1
            · cases hp : t.2.1.pc.head? with
              | none => simp [hp] at hg
              | some p =>
                simp only [hp, Option.map_some, Option.toList_some, List.mem_singleton] at hg
                subst hg; exact hh p hp
      -- An outcome at a node `H` follows, with `TieData` at the entry's node, is `TiedAt` its node.
      have hplace : ∀ o st' i side, (o, st', i, side) ∈ targets → ChainHolds H u.nodes i →
          TieData R.sh P H E s.nodes e.node st'.pc → OWit R.sh P B H E u := by
        intro o st' i side hi hc htd
        have htd' : TieData R.sh P H E u.nodes i st'.pc :=
          htd.mono (by rw [f1.chain, (c4 _ hi).1]; exact List.prefix_append _ _)
        cases o with
        | ok c' =>
          cases hinf : infeasibleStatus e.st.pc st' with
          | none =>
            have hkey : (c', { st' with segment := [] }, i) ∈ u.liveKeys :=
              f4.mem_iff.2 (List.mem_append_left _
                (List.mem_flatMap.2 ⟨_, hi, by simp [outKeys, hinf]⟩))
            obtain ⟨y, hy, hyk⟩ := mem_liveKeys hkey
            simp only [Entry.key, Prod.mk.injEq] at hyk
            obtain ⟨_, h2, h3⟩ := hyk
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, h3 ▸ hc, h3 ▸ h2 ▸ htd'⟩)))
          | some status =>
            have hpl5 := hp5 _ hi
            simp only [Placed, hinf] at hpl5
            obtain ⟨en, hen, hn, hst, _⟩ := hpl5
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨en, hen, hn ▸ hc, hn ▸ hst ▸ htd'⟩)))
        | stop r =>
          have hpl5 := hp5 _ hi
          simp only [Placed] at hpl5
          obtain ⟨en, hen, hn, hst, _⟩ := hpl5
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨en, hen, hn ▸ hc, hn ▸ hst ▸ htd'⟩)))
      -- A step all of whose outcomes have `TieData`, from a node `H` follows, leaves a `TiedAt`
      -- path.
      have htied : (∀ x ∈ outs, TieData R.sh P H E s.nodes e.node x.2.pc) →
          ChainHolds H s.nodes e.node → OWit R.sh P B H E u := by
        intro hall hc
        have hf := hforks (b + 1) e.cfg (stepInput R.sh e.cfg e.st s.next)
        rw [houts] at hf
        rcases hf with hl | ⟨x, hx, hh⟩
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil outs (by simpa using hne)
          obtain ⟨i, side, hi⟩ := htg x hx
          exact hplace _ _ _ _ hi (hct _ hi hc (Or.inl hl)) (hall x hx)
        · obtain ⟨i, side, hi⟩ := htg x hx
          exact hplace _ _ _ _ hi (hct _ hi hc (Or.inr hh)) (hall x hx)
      refine ⟨f1.parentLt c1, fun i hi => ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := mem_liveNodes_keys hi
        rcases List.mem_append.1 (f4.mem_iff.1 hk) with hk | hk
        · obtain ⟨t, ht, hkt⟩ := List.mem_flatMap.1 hk
          rw [outKeys_node hkt]; exact f1.isLeaf (c4 t ht).2
        · obtain ⟨y, hy, rfl⟩ := mem_liveKeys hk
          have hyn : y.node ∈ s.liveNodes := List.mem_map_of_mem hy
          exact f1.isLeaf (c3 y.node (hN.2.1 _ hyn) (fun h => hfe.2.1 (h ▸ hyn)) (hlf _ hyn))
      · rintro (hw | ⟨hp, hlt, hc⟩ | ⟨hc, hnp⟩)
        · refine OWit.transfer (s := s) (fun x hx => ?_) (fun x hx => f2 x (he3' ▸ hx))
            (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) hx
            (by rw [hun']; exact hRN.1) hw
          · obtain ⟨y, hy, hk⟩ := mem_liveKeys
              (f4.mem_iff.2 (List.mem_append_right _ (key_mem_liveKeys hx)))
            exact ⟨y, hy, hk.symm⟩
          · have hxn : x.node ∈ s.liveNodes := List.mem_map_of_mem hx
            rw [f1.chain]; exact c2 _ (hN.2.1 _ hxn) (fun h => hfe.2.1 (h ▸ hxn))
          · rw [f1.chain]; exact c2 _ (hN.2.2 x hx).1 (fun h => hfe.2.2 x hx h)
          · have hxn : x.node ∈ s.liveNodes := List.mem_map_of_mem hx
            rw [f1.conds]; exact cc.1 _ (hN.2.1 _ hxn)
          · rw [f1.conds]; exact cc.1 _ (hN.2.2 x hx).1
        · rcases hcl e.cfg e.st _ hp hend (b + 1) s.next hlt with hb | hall |
              ⟨⟨o, st'⟩, hxo, hok⟩
          · exact Or.inr (Or.inr (Or.inl ⟨e.cfg, e.st, _, hp, hb, e.node,
              Nat.lt_of_lt_of_le hfe.1 hx.1, hx.2 _ hfe.1⟩))
          · -- No outcome satisfies `H`: the step runs at a configuration with `A` (`StepTotal`)
            -- and adds its entry `E` gives (`StepAssumeAdds`), which fails under `H`.
            have hpe : PCHolds H e.st := hPH _ _ _ hp
            have hall' : ∀ x ∈ outs, ¬ PCHolds H x.2 := fun x hx => hall x (houts ▸ hx)
            obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil outs (by simpa using hne)
            by_cases hA : A e.cfg
            · refine htied (fun x hx => ?_) hc
              rcases hadds (b + 1) e.cfg e.st s.next hA x (houts ▸ hx) with hpc | ⟨⟨l, a⟩, hE, hpc⟩
              · exact absurd (fun q hq => hpe q (hpc ▸ hq)) (hall' x hx)
              · have ha : ¬ H a := fun ha => hall' x hx fun q hq => by
                  rw [hpc] at hq
                  rcases List.mem_cons.1 hq with rfl | hq
                  · exact ha
                  · exact hpe q hq
                exact ⟨e.cfg, e.st, _, l, a, [], hp, List.prefix_refl _, hE, ha, hpc,
                  b + 1, s.next, hlt, x, houts ▸ hx, hpc⟩
            · rcases htot (b + 1) e.cfg e.st s.next hA hpe with h0 | ⟨x, hx, hpx⟩
              · rw [houts] at h0; exact absurd h0 (by simpa using hne)
              · exact absurd hpx (hall' x (houts ▸ hx))
          · rw [houts] at hxo
            obtain ⟨i, side, hi⟩ := htg _ hxo
            rcases hok with ⟨c', hc', hpc⟩ | ⟨r, hr⟩
            · simp only at hc'
              subst hc'
              cases hinf : infeasibleStatus e.st.pc st' with
              | none =>
                have hkey : (c', { st' with segment := [] }, i) ∈ u.liveKeys :=
                  f4.mem_iff.2 (List.mem_append_left _
                    (List.mem_flatMap.2 ⟨_, hi, by simp [outKeys, hinf]⟩))
                obtain ⟨y, hy, hyk⟩ := mem_liveKeys hkey
                simp only [Entry.key, Prod.mk.injEq] at hyk
                obtain ⟨h1, h2, h3⟩ := hyk
                refine Or.inl ⟨y, hy, ?_, ?_, ?_⟩
                · rw [h1, h2, h3, f1.chain, (c4 _ hi).1]; exact hpc
                · rw [h2, hun']; exact hRN.2 _ hxo
                · rw [h3]
                  exact hct _ hi hc (Or.inr fun p hp =>
                    hPH _ _ _ hpc p (List.mem_of_mem_head? hp))
              | some status =>
                have hpl5 := hp5 _ hi
                simp only [Placed, hinf] at hpl5
                obtain ⟨en, hen, hn, hens, hst⟩ := hpl5
                refine Or.inr (Or.inl ⟨en, hen, endsWith_infeasible (sh := R.sh)
                  (P := fun c st => P c st (chainObls u.nodes en.node)) (c := c') hinf hens hst ?_⟩)
                rw [hn, f1.chain, (c4 _ hi).1]; exact hpc
            · simp only at hr
              subst hr
              have hpl5 := hp5 _ hi
              simp only [Placed] at hpl5
              obtain ⟨en, hen, -, -, hens⟩ := hpl5
              exact Or.inr (Or.inl ⟨en, hen, fun hf => (by rw [hens] at hf; cases hf),
                fun _ hf => (by rw [hens] at hf; cases hf)⟩)
        · obtain ⟨_, _, _, _, a, _, _, _, _, ha, _⟩ := id hnp
          refine htied (fun x hx => ?_) hc
          obtain ⟨new', hn'⟩ :=
            hext ⟨a, ha⟩ (b + 1) e.cfg (stepInput R.sh e.cfg e.st s.next) x (houts ▸ hx)
          rw [hn']; exact hnp.ext new'

/-! ## The run keeps the invariant -/

/-- Recording the paths still to run when the run stops early keeps the tree's parents,
    conditions and obligations. -/
private theorem markUnfinished_tree (sh : ProcBodyShape scfg C) (s : DState C σ)
    (status : NodeStatus) : SameTree (markUnfinished sh s status).nodes s.nodes := by
  have h : ∀ (l : List (Entry C σ)) (t : DState C σ),
      SameTree (l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := s.ended.push (Ended.ofEntry sh e status) }) t).nodes t.nodes := by
    intro l
    induction l with
    | nil => intro t k; rfl
    | cons y l ih =>
      intro t
      simp only [List.foldl_cons]
      exact (ih _).trans fun k => po_setStatus _ _ _ _
  exact h _ s

/-- What the invariant gives once no path is left to run, for the tree `nodes` and the ended
    paths `ended`: an ended path is `EndsObls`; or `B` held at a configuration with `P` for
    obligations that start the way to some node; or an ended path is `TiedAt` its node. -/
private def Covered (sh : ProcBodyShape scfg C) (P B : C → PathState → List Obl → Prop)
    (H : Expression.Expr → Prop) (E : C → PathState → Option (String × Expression.Expr))
    (nodes : Array Node) (ended : Array (Ended σ)) : Prop :=
  (∃ en ∈ ended, EndsObls sh P nodes en) ∨
    (∃ c st os, P c st os ∧ B c st os ∧ ∃ i < nodes.size, os <+: chainObls nodes i) ∨
    ∃ en ∈ ended, TiedAt sh P H E nodes en.node en.st

/-- Recording the paths still to run when the run stops early, with a default status that is
    neither `finished` nor `infeasible`, turns the invariant into `Covered`. -/
private theorem markUnfinished_obls {sh : ProcBodyShape scfg C}
    {P B : C → PathState → List Obl → Prop} {H : Expression.Expr → Prop}
    {E : C → PathState → Option (String × Expression.Expr)} {s : DState C σ}
    {status : NodeStatus}
    (hd : status ≠ .finished) (hdi : ∀ l, status ≠ .infeasible l) (h : OWit sh P B H E s) :
    Covered sh P B H E (markUnfinished sh s status).nodes (markUnfinished sh s status).ended := by
  obtain ⟨h1, h2⟩ := markUnfinished_ended sh s status
  have ht := markUnfinished_tree sh s status
  rcases h with ⟨y, hy, hp, _⟩ | ⟨en, hen, hf⟩ | hb | ⟨y, hy, hc, hnp⟩ | ⟨en, hen, hc, hnp⟩
  · have hp' : P y.cfg y.st (chainObls (markUnfinished sh s status).nodes y.node) := by
      rw [ht.chain]; exact hp
    exact Or.inl ⟨_, h2 y hy, fun hfin => ⟨y.cfg, hp', rfl, getD_of_ne hd hfin⟩,
      fun l hl => ⟨y.cfg, hp', Or.inl (getD_of_ne (hdi l) hl)⟩⟩
  · exact Or.inl ⟨en, h1 en hen, hf.congr (ht.chain _)⟩
  · obtain ⟨c, st, os, hp, hb, i, hi, hpre⟩ := hb
    exact Or.inr (Or.inl ⟨c, st, os, hp, hb, i, Nat.lt_of_lt_of_le hi ht.extends.1,
      hpre.trans (ht.extends.2 i hi)⟩)
  · exact Or.inr (Or.inr ⟨_, h2 y hy, fun g hg => hc g (by rw [ht.conds] at hg; exact hg),
      hnp.mono (by rw [ht.chain]; exact List.prefix_refl _)⟩)
  · exact Or.inr (Or.inr ⟨en, h1 en hen, fun g hg => hc g (by rw [ht.conds] at hg; exact hg),
      hnp.mono (by rw [ht.chain]; exact List.prefix_refl _)⟩)

/-- Under the policy that never merges, with the hypotheses of `stepPath_obls`, the explorer's
    loop keeps the invariant to its end, where it
    gives `Covered` for the final tree and ended paths. -/
private theorem go_obls {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (hsh : EndsAllowed R.sh)
    {P B : C → PathState → List Obl → Prop} {H : Expression.Expr → Prop} {A : C → Prop}
    {E : C → PathState → Option (String × Expression.Expr)}
    (hPH : ∀ c st os, P c st os → PCHolds H st) (hext : (∃ a, ¬ H a) → StepExt R.sh)
    (hforks : StepForks R.sh H) (htot : StepTotal R.sh H A) (hadds : StepAssumeAdds R.sh A E)
    (hcl : StepClosedOblsUnder R.sh P B H) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → s.Nodes → ParentLt s.nodes →
      (∀ i ∈ s.liveNodes, IsLeaf s.nodes i) → OWit R.sh P B H E s →
      Covered R.sh P B H E
        (exploreWith.go R.sh R (fun s => { result := done s, ended := s.ended,
                                            obls := s.obls, next := s.next }) fuel s).result.nodes
        (exploreWith.go R.sh R (fun s => { result := done s, ended := s.ended,
                                            obls := s.obls, next := s.next }) fuel s).ended := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ _ _ _ hw
    simp only [exploreWith.go, hcol]
    exact markUnfinished_obls (by simp) (by simp) hw
  | succ fuel ih =>
    intro s hs hN hpl hlf hw
    simp only [exploreWith.go, hcol]
    split
    · exact markUnfinished_obls (by simp) (by simp) hw
    · split
      · rename_i hwork
        split
        · rename_i hnone
          have hnl : ∀ y, y ∉ s.live := fun y hy => by
            simp only [DState.live, hwork, List.nil_append, noneWaiting,
              List.isEmpty_iff] at hy hnone
            simp [hnone] at hy
          rcases hw with ⟨y, hy, _⟩ | h | h | ⟨y, hy, _⟩ | h
          · exact absurd hy (hnl y)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd hy (hnl y)
          · exact Or.inr (Or.inr h)
        · obtain ⟨hn, he, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          obtain ⟨_, _, hln⟩ := releaseWaiting_live (·.node) (fun _ _ => rfl) s hs
          refine ih _ (releaseWaiting_ok s hs).2 (Nodes.of_perm hN hn he hln) (hn ▸ hpl)
            (fun i hi => hn ▸ hlf i (hln.mem_iff.1 hi)) ?_
          refine OWit.transfer (fun x hx => ?_) (fun x hx => he ▸ hx)
            (fun _ _ => by rw [hn]) (fun _ _ => by rw [hn]) (fun _ _ => by rw [hn])
            (fun _ _ => by rw [hn])
            (by rw [hn]; exact ⟨Nat.le_refl _, fun _ _ => List.prefix_refl _⟩)
            (Nat.le_of_eq (releaseWaiting_frame s).2.symm) hw
          obtain ⟨y, hy, hk⟩ := mem_liveKeys (hl.mem_iff.2 (key_mem_liveKeys hx))
          exact ⟨y, hy, hk.symm⟩
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hls : s.liveNodes = e.node :: s0.liveNodes := by
          simp [DState.liveNodes, DState.live, hwork, s0]
        have hmem : ∀ x ∈ s.live, x = e ∨ x ∈ s0.live := by
          intro x hx
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        obtain ⟨h1, h2, h3⟩ := hN
        rw [hls, List.nodup_cons] at h1
        have hN0 : s0.Nodes := by
          refine ⟨h1.2, fun i hi => h2 i (hls ▸ List.mem_cons_of_mem _ hi), fun en hen => ?_⟩
          obtain ⟨a, b, c, d⟩ := h3 en hen
          exact ⟨a, b, fun hm => c (hls ▸ List.mem_cons_of_mem _ hm), d⟩
        have hfe : Fresh s0 e.node := by
          refine ⟨h2 _ (hls ▸ List.mem_cons_self ..), h1.1, fun en hen h => ?_⟩
          exact (h3 en hen).2.2.1 (hls ▸ h ▸ List.mem_cons_self ..)
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        have hlf0 : ∀ i ∈ s0.liveNodes, IsLeaf s0.nodes i :=
          fun i hi => hlf i (hls ▸ List.mem_cons_of_mem _ hi)
        have hle : IsLeaf s0.nodes e.node := hlf _ (hls ▸ List.mem_cons_self ..)
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        obtain ⟨g1, g2, g3⟩ :=
          stepPath_obls hpol hcol hPH hext hforks htot hadds hcl s0 e hs0 he hN0 hfe
          hpl hlf0 hle
        refine ih _ hw1 (stepPath_nodes hpol hcol hsh s0 e hs0 he hN0 hfe) g1 g2 (g3 ?_)
        rcases hw with ⟨y, hy, hp, hlt, hc⟩ | h | h | ⟨y, hy, ht⟩ | h
        · rcases hmem y hy with rfl | hy
          · exact Or.inr (Or.inl ⟨hp, hlt, hc⟩)
          · exact Or.inl (Or.inl ⟨y, hy, hp, hlt, hc⟩)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · rcases hmem y hy with rfl | hy
          · exact Or.inr (Or.inr ht)
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, ht⟩))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- `exploreWith` from a start at the root with no open joins, under the policy that never
    merges, gives `Covered` for its tree and ended paths: `go_obls` from the start, which has `P`
    for no obligations. -/
private theorem exploreWith_covered {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (hsh : EndsAllowed sh) (hj : start.joins = [])
    (hn0 : start.node = 0) {P B : C → PathState → List Obl → Prop} {H : Expression.Expr → Prop}
    {A : C → Prop} {E : C → PathState → Option (String × Expression.Expr)}
    (hPH : ∀ c st os, P c st os → PCHolds H st) (hext : (∃ a, ¬ H a) → StepExt sh)
    (hforks : StepForks sh H) (htot : StepTotal sh H A) (hadds : StepAssumeAdds sh A E)
    (hcl : StepClosedOblsUnder sh P B H)
    (hstart : P start.cfg start.st []) :
    Covered sh P B H E (exploreWith sh maxSteps start cl .never proc).result.nodes
      (exploreWith sh maxSteps start cl .never proc).ended := by
  have hm := go_obls (R := { sh, cl, pol := .never, proc }) rfl rfl hsh hPH hext hforks htot hadds
    hcl
    maxSteps
    { work := [start], nodes := #[{ parent := none, cond := none }], next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨by simp [DState.liveNodes, DState.live],
     fun i hi => by simp [DState.liveNodes, DState.live] at hi; simp [hi, hn0],
     fun en hen => by simp at hen⟩
    (fun k n p hk hp => by
      cases k with
      | zero => simp only [List.getElem?_toArray, List.getElem?_cons_zero,
          Option.some.injEq] at hk; subst hk; cases hp
      | succ k => simp at hk)
    (fun i _ k n hk hp => by
      cases k with
      | zero => simp only [List.getElem?_toArray, List.getElem?_cons_zero,
          Option.some.injEq] at hk; subst hk; cases hp
      | succ k => simp at hk)
    (Or.inl ⟨start, by simp [DState.live], by rw [hn0, chainObls.eq_def]; exact hstart,
      Nat.le_refl _, fun g hg => by rw [hn0, chainConds.eq_def] at hg; simp at hg⟩)
  unfold exploreWith
  exact hm

/-! ## The obligations on a covering path -/

/-- **Coverage with obligations, under `per-path`.** Some ended path finished at a configuration
    `c` with `P` for the obligations on the way to its node (`chainObls`), and its environment is
    `c`'s; or some ended path is infeasible at a configuration with `P` for those obligations
    (`InfeasibleWith`); or `B` held at a configuration, path state and obligations
    with `P`, those obligations starting the way to some node of the tree (`chainObls`). Given,
    for a run that never merges:
    * the body's ended configurations are allowed ones (`hsh`, `EndsAllowed`);
    * the start has no open joins and is at the root (`hj`, `hn0`);
    * every step at a fresh seed keeps `P` on some outcome or has an outcome that stops,
      unless `B` holds (`hcl`, `StepClosedObls`);
    * the start has `P` for no obligations (`hstart`);
    * the run is complete (`hc`).

    The case where `B` holds says something about the run only if `P` ties a configuration to it.
    `exploreWith_covers_obls_model` ties the case where a step leaves no path to the run's tree.
    The module doc draws the argument. -/
theorem exploreWith_covers_obls {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (hsh : EndsAllowed sh) (hj : start.joins = [])
    (hn0 : start.node = 0) {P B : C → PathState → List Obl → Prop}
    (hcl : StepClosedObls sh P B) (hstart : P start.cfg start.st [])
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete) :
    (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended, ∃ c,
        P c en.st (chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes
          en.node) ∧
        en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended, ∃ l,
        en.status = .infeasible l ∧ InfeasibleWith sh (fun c st => P c st
          (chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes en.node)) en l) ∨
      ∃ c st os, P c st os ∧ B c st os ∧
        ∃ i < (exploreWith sh maxSteps start cl .never proc).result.nodes.size,
          os <+: chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes i := by
  have hall := exploreWith_ended_finished hsh hj hn0 hc
  have hforks : StepForks sh (fun _ => True) := fun fuel c st => by
    cases sh.step fuel c scfg st with
    | nil => exact Or.inl (by simp)
    | cons x xs => exact Or.inr ⟨x, List.mem_cons_self .., fun _ _ => trivial⟩
  have htot : StepTotal sh (fun _ => True) (fun _ => False) := fun fuel c st seed _ _ => by
    cases sh.step fuel c scfg (stepInput sh c st seed) with
    | nil => exact Or.inl rfl
    | cons x xs => exact Or.inr ⟨x, List.mem_cons_self .., fun _ _ => trivial⟩
  rcases exploreWith_covered (maxSteps := maxSteps) (cl := cl) (proc := proc) hsh hj hn0
      (H := fun _ => True) (E := fun _ _ => none) (fun _ _ _ _ _ _ => trivial)
      (fun ⟨_, h⟩ => absurd trivial h) hforks htot (fun _ _ _ _ h => h.elim)
      (fun c st os hp hend fuel seed hs => (hcl c st os hp hend fuel seed hs).imp_right Or.inr)
      hstart with ⟨en, hen, hf⟩ | hb | ⟨_, _, _, _, _, _, _, _, _, _, _, ha, _⟩
  · rcases hall en hen with hfin | ⟨l, hl⟩
    · exact Or.inl ⟨en, hen, hf.1 hfin⟩
    · exact Or.inr (Or.inl ⟨en, hen, l, hl, hf.2 l hl⟩)
  · exact Or.inr (Or.inr hb)
  · cases ha

/-- The configurations and path states the engine reaches from `c0` with path state `st0`, one
    step at a time at any step budget and any symbol seed at or above the path state's counter,
    through continuing outcomes (each path state without the step's obligations); each step
    starts from `stepInput`. -/
inductive SymReach (sh : ProcBodyShape scfg C) (c0 : C) (st0 : PathState) :
    C → PathState → Prop
  | start : SymReach sh c0 st0 c0 st0
  | step {c : C} {st : PathState} {c' : C} {st' : PathState} (fuel seed : Nat) :
      SymReach sh c0 st0 c st → st.next ≤ seed →
      (Out.ok c', st') ∈ sh.step fuel c scfg (stepInput sh c st seed) →
      SymReach sh c0 st0 c' { st' with segment := [] }

/-- A configuration `ObReach` reaches is one the engine reaches (`SymReach`). -/
theorem ObReach.symReach {sh : ProcBodyShape scfg C} {holds : Expression.Expr → Prop} {c0 : C}
    {st0 : PathState} {c : C} {st : PathState} {os : List Obl}
    (h : ObReach sh holds c0 st0 c st os) : SymReach sh c0 st0 c st := by
  induction h with
  | start => exact .start
  | step fuel seed _ hs hx _ ih => exact .step fuel seed ih hs hx

/-- The ended path `en` is blocked under the model `holds` at the entry `E` gives, on the
    model's own way through the tree `nodes` (for structured and CFG bodies, an `assume`'s entry:
    `stmtAssumeEntry`, `blockAssumeEntry`): the model takes `en`'s side at every fork on the way
    (`ChainHolds`); some run the model follows from `c0` with path state `st0` (`ObReach`), whose
    obligations start those on the way to `en`'s node, reaches a configuration `c` and path state
    `st` whose path condition holds; for some step budget and fresh seed, the step there adds the
    entry `E` gives for it, `(l, a)`; `a` fails under the model; and `en`'s path condition is
    `st`'s with that entry and later ones in front. -/
def BlockedAt (sh : ProcBodyShape scfg C) (holds : Expression.Expr → Prop)
    (E : C → PathState → Option (String × Expression.Expr)) (c0 : C) (st0 : PathState)
    (nodes : Array Node) (en : Ended σ) : Prop :=
  ChainHolds holds nodes en.node ∧
    ∃ c st os l a new, ObReach sh holds c0 st0 c st os ∧ PCHolds holds st ∧
      os <+: chainObls nodes en.node ∧ E c st = some (l, a) ∧ ¬ holds a ∧
      en.st.pc = new ++ (l, a) :: st.pc ∧ ∃ fuel seed, st.next ≤ seed ∧
        ∃ x ∈ sh.step fuel c scfg (stepInput sh c st seed), x.2.pc = (l, a) :: st.pc

/-- **The obligations on a covering path under a model, under `per-path`.** For a model `holds`
    of the start's path condition: some ended path finished along a run the model follows
    (`ObReach`, each step at a fresh seed), and the obligations on the way to its node
    (`chainObls`) are exactly those that run recorded; or some ended path is blocked at the entry
    `E` gives, on the model's own way through the tree (`BlockedAt`). Given a model that holds of no
    literal `false` (`hfalse`), so that no path the explorer ended as infeasible satisfies it
    (`infeasibleStatus_sound`); a body whose ended configurations are finished or leave part of
    the procedure unanalyzed (`hsh`, `EndsAllowed`); and steps that
    * add path-condition entries only at the front (`hext`, `StepExt`);
    * where they fork, have an outcome whose newest entry holds under the model (`hforks`,
      `StepForks`);
    * away from configurations with `A`, from a path state whose path condition holds, have no
      outcome or an outcome whose path condition holds (`htot`, `StepTotal`);
    * at configurations with `A`, keep the path condition or add only the entry `E` gives
      (`hadds`, `StepAssumeAdds`);

    and a start with no open joins, at the tree's root (`hj`, `hn0`), whose path condition `holds`
    satisfies (`hstart`); and a complete run (`hc`).

    Fresh seeds create no symbol the run already holds only if the start mentions only symbols
    below its counter, which this theorem does not assume (`structured_stepKeeps_below`,
    `cfg_stepKeeps_below` carry it). -/
theorem exploreWith_covers_obls_model {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} {holds : Expression.Expr → Prop}
    {A : C → Prop} {E : C → PathState → Option (String × Expression.Expr)}
    (hfalse : ∀ c : Expression.Expr, LExpr.isFalse _ c = true → ¬ holds c)
    (hsh : EndsAllowed sh) (hext : StepExt sh) (hforks : StepForks sh holds)
    (htot : StepTotal sh holds A) (hadds : StepAssumeAdds sh A E)
    (hj : start.joins = []) (hn0 : start.node = 0) (hstart : PCHolds holds start.st)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete) :
    (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended, PCHolds holds en.st ∧
        ∃ c os, ObReach sh holds start.cfg start.st c en.st os ∧
          chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes en.node = os ∧
          en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      ∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
        BlockedAt sh holds E start.cfg start.st
          (exploreWith sh maxSteps start cl .never proc).result.nodes en := by
  have hall := exploreWith_ended_finished hsh hj hn0 hc
  have hcl : StepClosedOblsUnder sh
      (fun c st os => PCHolds holds st ∧ ObReach sh holds start.cfg start.st c st os)
      (fun _ _ _ => False) holds := by
    intro c st os ⟨_, hr⟩ _ fuel seed hseed
    by_cases h : ∃ x ∈ sh.step fuel c scfg (stepInput sh c st seed), PCHolds holds x.2
    · obtain ⟨⟨o, st'⟩, hx, hp⟩ := h
      refine Or.inr (Or.inr ⟨(o, st'), hx, ?_⟩)
      cases o with
      | ok c' => exact Or.inl ⟨c', rfl, hp, ObReach.step fuel seed hr hseed hx hp⟩
      | stop r => exact Or.inr ⟨r, rfl⟩
    · exact Or.inr (Or.inl fun x hx hp => h ⟨x, hx, hp⟩)
  rcases exploreWith_covered (maxSteps := maxSteps) (cl := cl) (proc := proc) hsh hj hn0
      (fun _ _ _ h => h.1) (fun _ => hext) hforks htot hadds hcl ⟨hstart, .start⟩ with
    ⟨en, hen, hf⟩ | ⟨_, _, _, _, hb, _⟩ |
      ⟨en, hen, hch, c, st0, os, l, a, new, ⟨hp0, hr0⟩, hos, hE, ha, hpc, rest⟩
  · rcases hall en hen with hfin | ⟨l, hl⟩
    · obtain ⟨c, ⟨hp, hr⟩, henv, hend⟩ := hf.1 hfin
      exact Or.inl ⟨en, hen, hp, c, _, hr, rfl, henv, hend⟩
    · obtain ⟨c, ⟨hp, _⟩, hwhy⟩ := hf.2 l hl
      rcases hwhy with he | ⟨_, hinf⟩
      · exact absurd he (hsh.not_infeasible c l)
      · exact absurd hp (infeasibleStatus_sound hinf hfalse)
  · exact hb.elim
  · exact Or.inr ⟨en, hen, hch, c, st0, os, l, a, new, hr0, hp0, hos, hE, ha, hpc, rest⟩

/-- **The obligations on a covering path, in a structured body.** `exploreWith_covers_obls_model`
    for a structured body: its steps only add path-condition entries at the front
    (`structuredShape_stepExt`), have an outcome whose newest entry holds where they fork
    (`structuredShape_stepForks`), have an outcome whose path condition holds unless they run an
    `assume` (`structuredShape_stepTotal`), and at an `assume` add only its entry
    (`structuredShape_stepAssumeAdds`, `stmtAssumeEntry`). Given a model that respects `negate`
    (`hn`, `NegSound`) and holds of no literal `false` (`hfalse`); a start with no open joins, at
    the tree's root (`hj`, `hn0`), whose path condition the model satisfies (`hstart`); and a
    complete run (`hc`). -/
theorem structured_covers_obls {maxSteps : Nat} {start : Entry (StmtConfig scfg) σ}
    {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = []) (hn0 : start.node = 0) {holds : Expression.Expr → Prop}
    (hn : NegSound holds)
    (hfalse : ∀ c : Expression.Expr, LExpr.isFalse _ c = true → ¬ holds c)
    (hstart : PCHolds holds start.st)
    (hc : (exploreWith (structuredShape scfg) maxSteps start cl .never proc).result.completeness
      = .complete) :
    (∃ en ∈ (exploreWith (structuredShape scfg) maxSteps start cl .never proc).ended,
        PCHolds holds en.st ∧ ∃ c os,
          ObReach (structuredShape scfg) holds start.cfg start.st c en.st os ∧
          chainObls (exploreWith (structuredShape scfg) maxSteps start cl .never
            proc).result.nodes en.node = os ∧
          en.env = IEnv.ofSym ((structuredShape scfg).env c) ∧
          (structuredShape scfg).ended c = some .finished) ∨
      ∃ en ∈ (exploreWith (structuredShape scfg) maxSteps start cl .never proc).ended,
        BlockedAt (structuredShape scfg) holds stmtAssumeEntry start.cfg start.st
          (exploreWith (structuredShape scfg) maxSteps start cl .never proc).result.nodes en :=
  exploreWith_covers_obls_model hfalse (structuredShape_endsAllowed scfg)
    (structuredShape_stepExt scfg) (structuredShape_stepForks scfg hn)
    (structuredShape_stepTotal scfg hn) (structuredShape_stepAssumeAdds scfg) hj hn0 hstart hc

/-- **The obligations on a covering path, in a CFG body.** As `structured_covers_obls`, for the
    CFG `g` (`cfgShape_stepExt`, `cfgShape_stepForks`, `cfgShape_stepTotal`,
    `cfgShape_stepAssumeAdds`, `blockAssumeEntry`). -/
theorem cfg_covers_obls {g : Core.DetCFG} {maxSteps : Nat} {start : Entry (BlockConfig scfg) σ}
    {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = []) (hn0 : start.node = 0) {holds : Expression.Expr → Prop}
    (hn : NegSound holds)
    (hfalse : ∀ c : Expression.Expr, LExpr.isFalse _ c = true → ¬ holds c)
    (hstart : PCHolds holds start.st)
    (hc : (exploreWith (cfgShape scfg g) maxSteps start cl .never proc).result.completeness
      = .complete) :
    (∃ en ∈ (exploreWith (cfgShape scfg g) maxSteps start cl .never proc).ended,
        PCHolds holds en.st ∧ ∃ c os,
          ObReach (cfgShape scfg g) holds start.cfg start.st c en.st os ∧
          chainObls (exploreWith (cfgShape scfg g) maxSteps start cl .never
            proc).result.nodes en.node = os ∧
          en.env = IEnv.ofSym ((cfgShape scfg g).env c) ∧
          (cfgShape scfg g).ended c = some .finished) ∨
      ∃ en ∈ (exploreWith (cfgShape scfg g) maxSteps start cl .never proc).ended,
        BlockedAt (cfgShape scfg g) holds blockAssumeEntry start.cfg start.st
          (exploreWith (cfgShape scfg g) maxSteps start cl .never proc).result.nodes en :=
  exploreWith_covers_obls_model hfalse (cfgShape_endsAllowed scfg g) (cfgShape_stepExt scfg g)
    (cfgShape_stepForks scfg g hn) (cfgShape_stepTotal scfg g hn) (cfgShape_stepAssumeAdds scfg g)
    hj hn0 hstart hc

/-! ## A procedure's run -/

/-- **Every model is covered by a procedure's run, in a structured body.** For a complete
    `per-path` run of `exploreProcWith` on a procedure `p` with a structured body, and a model
    `holds` that respects `negate` (`hn`) and gives literal `false` no truth (`hfalse`): some
    ended path finished with a path condition `holds` satisfies, at a configuration the engine
    reaches from the procedure's start (`structuredProcStart`, `procStartState`; `SymReach`); or
    some ended path is blocked at an `assume` on the model's own way through the run's tree
    (`BlockedAt`, `structured_covers_obls`). The start's path condition is empty, so every model
    satisfies it. -/
theorem structured_proc_covers_model {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {free : Bool}
    {body : List Statement}
    {isOpaque : Bool} (hb : p.body = .structured body isOpaque) {holds : Expression.Expr → Prop}
    (hn : NegSound holds)
    (hfalse : ∀ c : Expression.Expr, LExpr.isFalse _ c = true → ¬ holds c)
    (hc : (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete) :
    let sh := structuredShape (procCfg cfg p extraNames tag free)
    let c0 := structuredProcStart cfg F p extraNames tag body free
    let st0 := procStartState cfg p extraNames tag free
    let r := exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
      (procNamesFree := free)
    (∃ en ∈ r.ended, PCHolds holds en.st ∧ ∃ c, SymReach sh c0 st0 c en.st ∧
        en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      ∃ en ∈ r.ended, BlockedAt sh holds stmtAssumeEntry c0 st0 r.result.nodes en := by
  obtain ⟨start, hj, hn0, hcfg, hst, he, hnodes⟩ :=
    exploreProcWith_structured cfg maxSteps runFuel F p cl start? extraNames tag hb free
  rw [completeness_of_nodes hnodes] at hc
  intro sh c0 st0 r
  have h := structured_covers_obls hj hn0 hn hfalse
    (fun q hq => by simp [hst, procStartState] at hq) hc
  rw [hcfg, hst] at h
  show (∃ en ∈ r.ended, _) ∨ ∃ en ∈ r.ended, BlockedAt sh holds stmtAssumeEntry c0 st0 _ en
  rw [show r.ended = _ from he, show r.result.nodes = _ from hnodes]
  rcases h with ⟨en, hen, hp, c, os, hr, -, henv, hend⟩ | h
  · exact Or.inl ⟨en, hen, hp, c, hr.symReach, henv, hend⟩
  · exact Or.inr h

/-- **Every model is covered by a procedure's run, in a CFG body.** As
    `structured_proc_covers_model`, for a procedure with a CFG body, run as `wrapCFG` from
    `cfgProcStart` (`cfg_covers_obls`). -/
theorem cfg_proc_covers_model {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {free : Bool}
    {g : Core.DetCFG}
    {isOpaque : Bool} (hb : p.body = .cfg g isOpaque) {holds : Expression.Expr → Prop}
    (hn : NegSound holds)
    (hfalse : ∀ c : Expression.Expr, LExpr.isFalse _ c = true → ¬ holds c)
    (hc : (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete) :
    let sh := cfgShape (procCfg cfg p extraNames tag free)
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
    let c0 := cfgProcStart cfg F p extraNames tag g free
    let st0 := procStartState cfg p extraNames tag free
    let r := exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
      (procNamesFree := free)
    (∃ en ∈ r.ended, PCHolds holds en.st ∧ ∃ c, SymReach sh c0 st0 c en.st ∧
        en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      ∃ en ∈ r.ended, BlockedAt sh holds blockAssumeEntry c0 st0 r.result.nodes en := by
  obtain ⟨start, hj, hn0, hcfg, hst, he, hnodes⟩ :=
    exploreProcWith_cfg cfg maxSteps runFuel F p cl start? extraNames tag hb free
  rw [completeness_of_nodes hnodes] at hc
  intro sh c0 st0 r
  have h := cfg_covers_obls hj hn0 hn hfalse
    (fun q hq => by simp [hst, procStartState] at hq) hc
  rw [hcfg, hst] at h
  show (∃ en ∈ r.ended, _) ∨ ∃ en ∈ r.ended, BlockedAt sh holds blockAssumeEntry c0 st0 _ en
  rw [show r.ended = _ from he, show r.result.nodes = _ from hnodes]
  rcases h with ⟨en, hen, hp, c, os, hr, -, henv, hend⟩ | h
  · exact Or.inl ⟨en, hen, hp, c, hr.symReach, henv, hend⟩
  · exact Or.inr h

/-- **A procedure's run covers every valuation of Core's denotational semantics, in a structured
    body.** For a complete `per-path` run of `exploreProcWith` on a procedure with a
    structured body, and any model `M` and valuation `ρ`: some ended path finished at a
    configuration reached from the procedure's start, with a path condition true under the
    polarity reading of the semantics (`Polarity`), and true under `ρ` (`PCTrue`) wherever its
    entries denote Booleans; or some ended path is blocked under `Polarity M ρ` at an `assume` on
    its own way through the run's tree (`BlockedAt`). `structured_proc_covers_model` for
    `Polarity M ρ` (`polarity_negSound`, `polarity_not_false`, `pcHolds_polarity_iff`). -/
theorem structured_proc_covers_denote {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {free : Bool}
    {body : List Statement}
    {isOpaque : Bool} (hb : p.body = .structured body isOpaque)
    (M : ModeledFactory CoreLParams) (ρ : ValStore CoreLParams)
    (hc : (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete) :
    let sh := structuredShape (procCfg cfg p extraNames tag free)
    let c0 := structuredProcStart cfg F p extraNames tag body free
    let st0 := procStartState cfg p extraNames tag free
    let r := exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
      (procNamesFree := free)
    (∃ en ∈ r.ended,
        PCHolds (Polarity M ρ) en.st ∧ ((∀ q ∈ en.st.pc, DenBool M ρ q.2) → PCTrue M ρ en.st.pc) ∧
        ∃ c, SymReach sh c0 st0 c en.st ∧ sh.ended c = some .finished) ∨
      ∃ en ∈ r.ended,
        BlockedAt sh (Polarity M ρ) stmtAssumeEntry c0 st0 r.result.nodes en := by
  intro sh c0 st0 r
  rcases structured_proc_covers_model cfg maxSteps runFuel F p cl start? extraNames tag hb
      (polarity_negSound M ρ) (polarity_not_false M ρ) hc with
    ⟨en, hen, hp, c, hr, -, hf⟩ | h
  · exact Or.inl ⟨en, hen, hp, fun hbool => (pcHolds_polarity_iff M ρ en.st hbool).1 hp,
      c, hr, hf⟩
  · exact Or.inr h

/-- **A procedure's run covers every valuation of Core's denotational semantics, in a CFG
    body.** As `structured_proc_covers_denote`, for a procedure with a CFG body. -/
theorem cfg_proc_covers_denote {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {free : Bool}
    {g : Core.DetCFG}
    {isOpaque : Bool} (hb : p.body = .cfg g isOpaque)
    (M : ModeledFactory CoreLParams) (ρ : ValStore CoreLParams)
    (hc : (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete) :
    let sh := cfgShape (procCfg cfg p extraNames tag free)
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
    let c0 := cfgProcStart cfg F p extraNames tag g free
    let st0 := procStartState cfg p extraNames tag free
    let r := exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
      (procNamesFree := free)
    (∃ en ∈ r.ended,
        PCHolds (Polarity M ρ) en.st ∧ ((∀ q ∈ en.st.pc, DenBool M ρ q.2) → PCTrue M ρ en.st.pc) ∧
        ∃ c, SymReach sh c0 st0 c en.st ∧ sh.ended c = some .finished) ∨
      ∃ en ∈ r.ended,
        BlockedAt sh (Polarity M ρ) blockAssumeEntry c0 st0 r.result.nodes en := by
  intro sh c0 st0 r
  rcases cfg_proc_covers_model cfg maxSteps runFuel F p cl start? extraNames tag hb
      (polarity_negSound M ρ) (polarity_not_false M ρ) hc with
    ⟨en, hen, hp, c, hr, -, hf⟩ | h
  · exact Or.inl ⟨en, hen, hp, fun hbool => (pcHolds_polarity_iff M ρ en.st hbool).1 hp,
      c, hr, hf⟩
  · exact Or.inr h

end -- public section

end Core.SymExec
