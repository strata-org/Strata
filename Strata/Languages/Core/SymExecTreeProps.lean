/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SymExecTree
public import Strata.DL.Imperative.BigStep.Sem
import Strata.Transform.Passive.Shadow
import all Strata.DL.Imperative.Cmd
import Strata.Languages.Core.StatementProps

/-! # The path tree as an obligation program: its shape and what it writes

`Result.treeStmts` writes each path-condition entry and each definition once, on the tree edge
where it first appears, and before each obligation only the entries added since the previous
point it wrote (`newEntries`). What it writes on the way to an obligation is then that
obligation's own path condition and definitions exactly when, along every edge it follows, the
path condition and definitions of what comes next extend (as newest-first lists, keep as a
suffix) those of what came before (`TreeShaped`). The edges are: from a node's start to its
first obligation and between consecutive obligations of a node; from a node's last point to the
start of each child (an `if *` branch); and from a node's last point to the start of its merged
continuation. `TreeShaped` is stated here as a predicate on a run's result; the explorer's runs
of structured and CFG procedures meet it under any merge policy
(`exploreProcWith_structured_treeShaped`, `exploreProcWith_cfg_treeShaped`). A fork whose
branches merged is written as its branches, with the merged continuation as one more alternative
(`forkAlts`), so a node's statements are written within those of every node it is reached from along
parents and merged continuations (`NodeDesc`).

In a tree with that shape, every obligation's check is reached through commands that write, in
chunks, the path conditions and definitions of a chain of points of the tree from the root's empty
point to the obligation's (`EntryChunks`), with checks of other obligations between them: the tree
program reaches (`BigStep.BReach`) wherever those commands followed by the check do
(`treeStmts_reaches`).

The tree program is made of commands and `if *`s (`FlatStmts`), each command one the tree writes
(`nodeStmts_sound`, with `CmdDeepIn` for a command among statements and the branches of their
`if *`s); it writes every definition, path-condition entry and check it relies on
(`treeStmts_writes`).
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-! ## The shape of the path tree -/

/-- A point of the path tree: a path condition and definitions, both newest first. -/
abbrev Snap := List PCEntry × List Def

/-- The point at which `o` was recorded: its path condition and definitions. -/
def Obl.snap (o : Obl) : Snap := (o.pc, o.defs)

/-- The point at which the node `n` was created. -/
def Node.startSnap (n : Node) : Snap := (n.startPc, n.startDefs)

/-- The last point of the node `n`: its last obligation's, or its start if it has none. -/
def Node.lastSnap (n : Node) : Snap := (n.obls.back?.map Obl.snap).getD n.startSnap

/-- The point `b` extends the point `a`: `a`'s path condition and definitions are suffixes of
    `b`'s (newest first, so `b` adds entries in front). -/
abbrev SnapExt (a b : Snap) : Prop := a.1 <:+ b.1 ∧ a.2 <:+ b.2

/-- The path tree `nodes` has the shape the obligation program relies on:
    - within each node, each of its start and its obligations, in order, extends the one
      before;
    - each node with a parent comes after it, and its start extends the parent's last point;
    - each node's merged continuation comes after it, has no parent, and its start extends the
      node's last point;
    - a node without a parent is the root (index 0) or some node's merged continuation. -/
structure TreeShaped (nodes : Array Node) : Prop where
  inNode : ∀ (i : Nat) (n : Node), nodes[i]? = some n →
    let pts := n.startSnap :: n.obls.toList.map Obl.snap
    ∀ a b, (a, b) ∈ pts.zip pts.tail → SnapExt a b
  parent : ∀ (i : Nat) (n : Node) (p : Nat), nodes[i]? = some n → n.parent = some p →
    p < i ∧ ∃ np : Node, nodes[p]? = some np ∧ SnapExt np.lastSnap n.startSnap
  cont : ∀ (i : Nat) (n : Node) (c : Nat), nodes[i]? = some n → n.cont = some c →
    i < c ∧ ∃ nc : Node, nodes[c]? = some nc ∧ nc.parent = none ∧ SnapExt n.lastSnap nc.startSnap
  roots : ∀ (i : Nat) (n : Node), nodes[i]? = some n → n.parent = none →
    i = 0 ∨ ∃ (j : Nat) (nj : Node), nodes[j]? = some nj ∧ nj.cont = some i

/-! ## What the tree program writes on the way to an obligation -/

/-- The `init` command that defines the symbol of the definition `d`, at its annotated type. -/
def defCmds (d : Def) : List Command :=
  match d.sym with
  | .read _ x (some ty) => [CmdExt.cmd (Cmd.init x (.forAll [] ty) (.det d.value) #[])]
  | _ => []

/-- The commands a point adds to the one before: an `init` for each definition beyond the `kd`
    of the point before and an `assume` for each path-condition entry beyond its `k`, oldest
    first. -/
def entryCmds (pc : List PCEntry) (k : Nat) (defs : List Def) (kd : Nat) :
    List Command :=
  (defs.take (defs.length - kd)).reverse.flatMap defCmds ++
    (pc.take (pc.length - k)).reverse.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)

/-- The check command (`assert` or `cover`) of the obligation `o`. -/
def checkCmd (o : Obl) : Command :=
  CmdExt.cmd (o.kind.checkCmd o.label o.cond (checkMd o))

/-- The statements `newEntries` writes are the commands `entryCmds` gives, each as a
    statement. -/
theorem newEntries_eq (pc : List PCEntry) (k : Nat) (defs : List Def)
    (kd : Nat) : newEntries pc k defs kd = (entryCmds pc k defs kd).map Stmt.cmd := by
  have hd : ∀ d, defStmts d = (defCmds d).map Stmt.cmd := by
    intro d
    unfold defStmts defCmds
    cases d.sym with
    | read m x ty => cases ty <;> rfl
    | _ => rfl
  have hd' : defStmts = fun d => (defCmds d).map Stmt.cmd := funext hd
  simp only [newEntries, entryCmds, List.map_append, List.map_flatMap, hd', List.map_reverse,
    List.map_map]
  rfl

/-- The statement `checkStmt` writes is the command `checkCmd` gives. -/
theorem checkStmt_eq (o : Obl) : checkStmt o = Stmt.cmd (checkCmd o) := rfl

/-- The commands that write the obligations `l` from the written point `W`: for each, the
    entries added since the point before it (`entryCmds`), then its check. -/
def oblCmds : Snap → List Obl → List Command
  | _, [] => []
  | W, o :: l => entryCmds o.pc W.1.length o.defs W.2.length ++ checkCmd o :: oblCmds o.snap l

/-- The last point of the obligations `l` written from `W`: the last one's, or `W`. -/
def lastPt : Snap → List Obl → Snap
  | W, [] => W
  | _, o :: l => lastPt o.snap l

/-- The step of `nodeStmts`'s fold over a node's obligations. -/
abbrev oblStep (acc : Array Statement × Nat × Nat) (o : Obl) :
    Array Statement × Nat × Nat :=
  ((acc.1 ++ newEntries o.pc acc.2.1 o.defs acc.2.2).push (checkStmt o), o.pc.length,
    o.defs.length)

/-- `nodeStmts`'s fold over the obligations `l` from the written point `W` appends their
    commands (`oblCmds`) and ends at their last point. -/
private theorem foldl_oblStep (l : List Obl) (W : Snap) (acc : Array Statement) :
    l.foldl oblStep (acc, W.1.length, W.2.length) =
      (acc ++ ((oblCmds W l).map Stmt.cmd).toArray, (lastPt W l).1.length,
        (lastPt W l).2.length) := by
  induction l generalizing W acc with
  | nil => simp [oblCmds, lastPt]
  | cons o l ih =>
    simp only [List.foldl_cons, oblStep]
    have hih := ih o.snap ((acc ++ newEntries o.pc W.1.length o.defs W.2.length).push (checkStmt o))
    simp only [Obl.snap] at hih
    rw [hih]
    simp only [oblCmds, lastPt, newEntries_eq, checkStmt_eq, Obl.snap, List.map_append,
      Prod.mk.injEq, and_true]
    apply Array.toList_inj.1
    simp

/-! ## EntryChunks of entries -/

/-- `pre` writes, from the written point `W`, the entries of a chain of points that `Q` holds
    of, each extending the one before, up to `X`, with checks between: each chunk is the
    entries a point adds to the one before (`entryCmds`). -/
inductive EntryChunks (Q : Snap → Prop) : Snap → List Command → Snap → Prop
  | nil {W : Snap} : EntryChunks Q W [] W
  | entries {W Y X : Snap} {rest : List Command} : SnapExt W Y → Q Y → EntryChunks Q Y rest X →
      EntryChunks Q W (entryCmds Y.1 W.1.length Y.2 W.2.length ++ rest) X
  | check {W X : Snap} {c : Command} {rest : List Command} :
      (∃ o : Obl, c = checkCmd o) → EntryChunks Q W rest X → EntryChunks Q W (c :: rest) X

/-- EntryChunks up to `X`, then chunks from `X`. -/
theorem EntryChunks.append {Q : Snap → Prop} {W X Y : Snap} {a b : List Command}
    (ha : EntryChunks Q W a X) (hb : EntryChunks Q X b Y) : EntryChunks Q W (a ++ b) Y := by
  induction ha with
  | nil => simpa using hb
  | entries hext hq _ ih => simpa [List.append_assoc] using EntryChunks.entries hext hq (ih hb)
  | check hc _ ih => simpa using EntryChunks.check hc (ih hb)

/-- **Point extension is transitive**: when `a`'s path condition and definitions are suffixes of
    `b`'s, and `b`'s of `c`'s, `a`'s are suffixes of `c`'s. -/
theorem SnapExt.trans {a b c : Snap} (h₁ : SnapExt a b) (h₂ : SnapExt b c) : SnapExt a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- **Point extension is reflexive**: a point's path condition and definitions are suffixes of
    themselves. -/
theorem SnapExt.refl (a : Snap) : SnapExt a a := ⟨List.suffix_refl _, List.suffix_refl _⟩

/-- Obligations whose points, from `W`, each extend the one before and satisfy `Q` are written
    in chunks: all of them up to their last point, and up to each one's point before its
    check. -/
theorem oblCmds_chunks {Q : Snap → Prop} :
    ∀ (l : List Obl) (W : Snap), (∀ a b, (a, b) ∈ (W :: l.map Obl.snap).zip (l.map Obl.snap) →
      SnapExt a b) → (∀ o ∈ l, Q o.snap) →
      EntryChunks Q W (oblCmds W l) (lastPt W l) ∧
      ∀ o ∈ l, ∃ pre post, oblCmds W l = pre ++ checkCmd o :: post ∧ EntryChunks Q W pre o.snap
  | [], W, _, _ => ⟨.nil, by simp⟩
  | o :: l, W, hext, hq => by
    have h0 : SnapExt W o.snap := hext W o.snap (by simp)
    have hrest : ∀ a b, (a, b) ∈ (o.snap :: l.map Obl.snap).zip (l.map Obl.snap) →
        SnapExt a b := fun a b h => hext a b (by
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
          exact Or.inr h)
    obtain ⟨hall, heach⟩ := oblCmds_chunks l o.snap hrest (fun o' h => hq o' (by simp [h]))
    have hfirst : EntryChunks Q W (entryCmds o.pc W.1.length o.defs W.2.length) o.snap := by
      have := EntryChunks.entries (rest := []) h0 (hq o (by simp)) .nil
      simpa [Obl.snap] using this
    refine ⟨?_, ?_⟩
    · simp only [oblCmds, lastPt]
      have := EntryChunks.append hfirst (EntryChunks.check ⟨o, rfl⟩ hall)
      simpa using this
    · intro o' ho'
      rcases List.mem_cons.1 ho' with rfl | ho'
      · exact ⟨entryCmds o'.pc W.1.length o'.defs W.2.length, oblCmds o'.snap l,
          by simp [oblCmds], hfirst⟩
      · obtain ⟨pre, post, heq, hch⟩ := heach o' ho'
        refine ⟨entryCmds o.pc W.1.length o.defs W.2.length ++ checkCmd o :: pre, post,
          by simp [oblCmds, heq], ?_⟩
        exact EntryChunks.append hfirst (EntryChunks.check ⟨o, rfl⟩ hch)

/-! ## The tree -/

/-- The children of each node of `r`'s tree, as `Result.treeStmts` lists them. -/
def childrenArr (r : Result) : Array (List Nat) :=
  (List.range r.nodes.size).foldl (fun (cs : Array (List Nat)) i =>
    match r.nodes[i]? >>= (·.parent) with
    | some p => cs.modify p (· ++ [i])
    | none => cs) (Array.replicate r.nodes.size [])

/-- `Result.treeStmts` is `nodeStmts` from the root, with the children `childrenArr`. -/
theorem treeStmts_eq (r : Result) :
    r.treeStmts = nodeStmts r (childrenArr r) r.nodes.size 0 0 0 := rfl

/-- A node lists, among its children, every node whose parent it is. -/
private theorem mem_childrenArr {r : Result} {j p : Nat} (hj : j < r.nodes.size)
    (hpar : (r.nodes[j]? >>= (·.parent)) = some p) (hp : p < r.nodes.size) :
    j ∈ (childrenArr r)[p]?.getD [] := by
  let F := fun (cs : Array (List Nat)) i =>
    match r.nodes[i]? >>= (·.parent) with
    | some p => cs.modify p (· ++ [i])
    | none => cs
  have key : ∀ (l : List Nat) (cs : Array (List Nat)),
      (l.foldl F cs).size = cs.size ∧
      (∀ x, x ∈ cs[p]?.getD [] → x ∈ (l.foldl F cs)[p]?.getD []) ∧
      (j ∈ l → p < cs.size → j ∈ (l.foldl F cs)[p]?.getD []) := by
    intro l
    induction l with
    | nil => intro cs; simp
    | cons i l ih =>
      intro cs
      have hstep : (F cs i).size = cs.size ∧
          ∀ x, x ∈ cs[p]?.getD [] → x ∈ (F cs i)[p]?.getD [] := by
        simp only [F]
        split
        · rename_i q _
          refine ⟨Array.size_modify, fun x hx => ?_⟩
          rw [Array.getElem?_modify]
          split
          · rename_i hqp; subst hqp
            cases h : cs[q]? <;> simp_all
          · exact hx
        · exact ⟨rfl, fun x hx => hx⟩
      obtain ⟨hs, hmono, hmem⟩ := ih (F cs i)
      refine ⟨hs.trans hstep.1, fun x hx => hmono x (hstep.2 x hx), fun hjl hpc => ?_⟩
      rcases List.mem_cons.1 hjl with rfl | hjl
      · apply hmono
        simp only [F, hpar]
        rw [Array.getElem?_modify]
        simp [Array.getElem?_eq_getElem hpc]
      · exact hmem hjl (hstep.1 ▸ hpc)
  have := (key (List.range r.nodes.size) (Array.replicate r.nodes.size [])).2.2
    (List.mem_range.2 hj) (by simpa using hp)
  exact this

/-- In the nested `if *`s `nodeStmts` writes a node's children as, a run can go into the
    branch of each child: it reaches what the branch reaches. -/
private theorem fork_reaches {F : Expression.Factory} (branch : Nat → List Statement)
    {cs : List Nat} {j : Nat} (hj : j ∈ cs) {σ : SemanticStore Expression}
    {tr : List (Event Expression)} (h : BigStep.BReach F (branch j) σ tr) :
    BigStep.BReach F (match cs.reverse with
      | [] => []
      | j :: js => js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) (branch j))
      σ tr := by
  have hj' : j ∈ cs.reverse := List.mem_reverse.2 hj
  generalize cs.reverse = l at hj'
  match l, hj' with
  | j0 :: js, hj' =>
    simp only
    have inv : ∀ (js : List Nat) (acc : List Statement) (S : List Nat),
        (∀ k ∈ S, BigStep.BReach F (branch k) σ tr → BigStep.BReach F acc σ tr) →
        ∀ k ∈ S ++ js, BigStep.BReach F (branch k) σ tr →
          BigStep.BReach F (js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) acc)
            σ tr := by
      intro js
      induction js with
      | nil => intro acc S hS k hk hb; exact hS k (by simpa using hk) hb
      | cons j1 js ih =>
        intro acc S hS k hk hb
        refine ih _ (j1 :: S) (fun k' hk' hb' => ?_) k
          (by
            simp only [List.mem_append, List.mem_cons] at hk ⊢
            rcases hk with h | h | h <;> simp [h]) hb
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact .here (.ite_nondet_true hb')
        · exact .here (.ite_nondet_false (hS k' hk' hb'))
    exact inv js (branch j0) [j0] (fun k hk hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact hb) j
      (by simpa using hj') h

/-- A run that reaches a point in a fork's branches reaches it in the fork's statements. -/
private theorem forkAlts_reaches {F : Expression.Factory} {b : List Statement}
    {k : Option (List Statement)} {σ : SemanticStore Expression} {tr : List (Event Expression)}
    (h : BigStep.BReach F b σ tr) : BigStep.BReach F (forkAlts b k) σ tr := by
  cases k with
  | none => exact h
  | some k => exact .here (.ite_nondet_true h)

/-- A fork whose node has the merged continuation `j` is written as its branches, with the
    continuation's statements as the other alternative. -/
private theorem forkAlts_of_cont_some {n : Node} {j : Nat} (h : n.cont = some j) {α : Type}
    {f : Nat → Option α} {x : α} (hf : f j = some x) (g : Nat → α → List Statement)
    (b : List Statement) :
    forkAlts b (n.cont.bind fun j => (f j).map (g j)) = [.ite .nondet b (g j x) #[]] := by
  rw [h]
  show forkAlts b ((f j).map (g j)) = _
  rw [hf]; rfl

/-- The node `t` is the node `i` or below it, following parents and merged continuations. -/
inductive NodeDesc (nodes : Array Node) : Nat → Nat → Prop
  | refl (i : Nat) : NodeDesc nodes i i
  | child {i j t : Nat} {n : Node} : nodes[j]? = some n → n.parent = some i → NodeDesc nodes j t →
      NodeDesc nodes i t
  | cont {i j t : Nat} {n : Node} : nodes[i]? = some n → n.cont = some j → NodeDesc nodes j t →
      NodeDesc nodes i t

/-- A node below `i` whose parent is `t` is below `i`. -/
theorem NodeDesc.snoc {nodes : Array Node} {i t j : Nat} {n : Node} (h : NodeDesc nodes i t)
    (hj : nodes[j]? = some n) (hp : n.parent = some t) : NodeDesc nodes i j := by
  revert hj hp
  induction h with
  | refl => exact fun hj hp => .child hj hp (.refl _)
  | child hk hk' _ ih => exact fun hj hp => .child hk hk' (ih hj hp)
  | cont hk hk' _ ih => exact fun hj hp => .cont hk hk' (ih hj hp)

/-- The merged continuation of a node below `i` is below `i`. -/
private theorem NodeDesc.snocCont {nodes : Array Node} {i t j : Nat} {n : Node}
    (h : NodeDesc nodes i t) (ht : nodes[t]? = some n) (hc : n.cont = some j)
    : NodeDesc nodes i j := by
  revert ht hc
  induction h with
  | refl => exact fun ht hc => .cont ht hc (.refl _)
  | child hk hk' _ ih => exact fun ht hc => .child hk hk' (ih ht hc)
  | cont hk hk' _ ih => exact fun ht hc => .cont hk hk' (ih ht hc)

/-- In a shaped tree, a node below `i` comes after it, or is it. -/
theorem NodeDesc.le {nodes : Array Node} (hs : TreeShaped nodes) {i t : Nat}
    (h : NodeDesc nodes i t) :
    i ≤ t := by
  induction h with
  | refl => exact Nat.le_refl _
  | child hj hp _ ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hs.parent _ _ _ hj hp).1 ih)
  | cont hn hc _ ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hs.cont _ _ _ hn hc).1 ih)

/-- The points of the tree `nodes`: the start of a node, and the point of an obligation. -/
def IsTreePoint (nodes : Array Node) (Y : Snap) : Prop :=
  ∃ (i : Nat) (n : Node), nodes[i]? = some n ∧
    (Y = n.startSnap ∨ ∃ o ∈ n.obls.toList, Y = o.snap)

/-- The last point of a node's obligations, written from `W`, is its last obligation's, or
    `W`. -/
theorem lastPt_eq (W : Snap) (l : List Obl) : lastPt W l = (l.getLast?.map Obl.snap).getD W := by
  induction l generalizing W with
  | nil => rfl
  | cons o l ih =>
    rw [lastPt, ih, List.getLast?_cons]
    cases l.getLast? <;> rfl

/-- The last point a node's statements write from `W` extends to `Y` when `W` extends to the
    node's start and the node's last point extends to `Y`. -/
private theorem lastPt_ext {W Y : Snap} {n : Node} (hW : SnapExt W n.startSnap)
    (hext : SnapExt n.lastSnap Y) : SnapExt (lastPt W n.obls.toList) Y := by
  rw [lastPt_eq]
  have hl : n.lastSnap = (n.obls.toList.getLast?.map Obl.snap).getD n.startSnap := by
    rw [Array.getLast?_toList]; rfl
  rw [hl] at hext
  cases hg : n.obls.toList.getLast? with
  | none => rw [hg] at hext; exact hW.trans hext
  | some o' => rw [hg] at hext; exact hext

/-- `nodeStmts`'s fold over a node's obligations, for any step that is `oblStep`. -/
theorem foldl_oblStep_eq_oblCmds
    {f : Array Statement × Nat × Nat → Obl → Array Statement × Nat × Nat}
    (hf : ∀ a b c o, f (a, b, c) o = oblStep (a, b, c) o) (xs : Array Obl) (W : Snap) :
    xs.foldl f (#[], W.1.length, W.2.length) =
      (((oblCmds W xs.toList).map Stmt.cmd).toArray, (lastPt W xs.toList).1.length,
        (lastPt W xs.toList).2.length) := by
  have hfo : f = oblStep := funext fun x => funext fun o => by
    obtain ⟨a, b, c⟩ := x
    exact hf a b c o
  subst hfo
  rw [← Array.foldl_toList, foldl_oblStep]
  simp

/-- Pairs of consecutive points from `W`, then the points `L`, are those from a point `Y` that
    `W` extends, except the first. -/
private theorem zip_ext {W Y : Snap} {L : List Snap} (hW : SnapExt W Y)
    (h : ∀ a b, (a, b) ∈ (Y :: L).zip L → SnapExt a b) :
    ∀ a b, (a, b) ∈ (W :: L).zip L → SnapExt a b := by
  cases L with
  | nil => simp
  | cons y L =>
    intro a b hab
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | hab
    · exact hW.trans (h _ _ (by simp))
    · exact h a b (by simp [hab])

/-- In a shaped tree, the check of each obligation of a node below the node `i` is reached in
    `i`'s statements, from a written point `W` that `i`'s start extends, through chunks of the
    tree's points from `W` to the obligation's, given fuel past the obligation's node: `i`'s
    statements reach wherever the chunks followed by the check do. -/
private theorem node_reaches {r : Result} (hs : TreeShaped r.nodes) :
    ∀ (fuel i : Nat) (n : Node) (W : Snap) (t : Nat), r.nodes[i]? = some n →
      SnapExt W n.startSnap → NodeDesc r.nodes i t → t < i + fuel →
      ∀ (nt : Node) (o : Obl), r.nodes[t]? = some nt → o ∈ nt.obls.toList →
      ∃ pre, (∀ (F : Expression.Factory) σ tr,
          BigStep.BReach F ((pre ++ [checkCmd o]).map Stmt.cmd) σ tr →
          BigStep.BReach F (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length) σ tr) ∧
        EntryChunks (IsTreePoint r.nodes) W pre o.snap
  | 0, i, n, W, t, _, _, hd, ht, _, _, _, _ => absurd (hd.le hs) (by omega)
  | fuel + 1, i, n, W, t, hn, hW, hd, ht, nt, o, hnt, ho => by
    have hchain := zip_ext hW (L := n.obls.toList.map Obl.snap)
      (fun a b h => hs.inNode i n hn a b h)
    obtain ⟨hall, heach⟩ := oblCmds_chunks (Q := IsTreePoint r.nodes) n.obls.toList W hchain
      (fun o' h => ⟨i, n, hn, Or.inr ⟨o', h, rfl⟩⟩)
    rw [nodeStmts.eq_def, hn]
    dsimp only
    rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl)]
    cases hd with
    | refl =>
      obtain rfl : nt = n := Option.some.inj (hnt.symm.trans hn)
      obtain ⟨pre, post, heq, hch⟩ := heach o ho
      refine ⟨pre, fun F σ tr h => ?_, hch⟩
      have hr := BigStep.breach_append_left (b := post.map Stmt.cmd) h
      rw [heq]
      refine BigStep.breach_append_left ?_
      simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] using hr
    | @child _ j _ c hj hpj hdj =>
      obtain ⟨hij, np, hnp, hext⟩ := hs.parent j c i hj hpj
      rw [show np = n from Option.some.inj (hnp.symm.trans hn)] at hext
      have hlast : SnapExt (lastPt W n.obls.toList) c.startSnap := by
        rw [lastPt_eq]
        have hl : n.lastSnap = (n.obls.toList.getLast?.map Obl.snap).getD n.startSnap := by
          rw [Array.getLast?_toList]; rfl
        rw [hl] at hext
        cases hg : n.obls.toList.getLast? with
        | none => rw [hg] at hext; exact hW.trans hext
        | some o' => rw [hg] at hext; exact hext
      obtain ⟨preJ, hrJ, hchJ⟩ := node_reaches hs fuel j c c.startSnap t hj (SnapExt.refl _) hdj
        (by omega) nt o hnt ho
      have hjsize : j < r.nodes.size := by
        rcases Nat.lt_or_ge j r.nodes.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hj
      have hisize : i < r.nodes.size := by
        rcases Nat.lt_or_ge i r.nodes.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hn
      have hmem := mem_childrenArr (r := r) hjsize (by simp [hj, hpj]) hisize
      refine ⟨oblCmds W n.obls.toList ++
          (entryCmds c.startPc (lastPt W n.obls.toList).1.length c.startDefs
            (lastPt W n.obls.toList).2.length ++ preJ), fun F σ tr h => ?_,
        EntryChunks.append hall (EntryChunks.entries hlast ⟨j, c, hj, Or.inl rfl⟩ hchJ)⟩
      simp only [List.append_assoc, List.map_append] at h
      rcases WP.breach_append_inv h with hA | ⟨t1, σ1, t2, hrA, hrest, rfl⟩
      · exact BigStep.breach_append_left hA
      refine BigStep.breach_append_run hrA (forkAlts_reaches (fork_reaches _ hmem ?_))
      simp only [hj, newEntries_eq]
      rcases WP.breach_append_inv hrest with hB | ⟨t3, σ2, t4, hrB, hC, rfl⟩
      · exact BigStep.breach_append_left hB
      · exact BigStep.breach_append_run hrB (hrJ F σ2 t4 (by simpa using hC))
    | @cont _ k _ n' hn' hk hdk =>
      obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
      obtain ⟨hik, c, hc, -, hext⟩ := hs.cont i n k hn hk
      have hlast := lastPt_ext hW hext
      obtain ⟨preJ, hrJ, hchJ⟩ := node_reaches hs fuel k c c.startSnap t hc (SnapExt.refl _) hdk
        (by omega) nt o hnt ho
      refine ⟨oblCmds W n.obls.toList ++
          (entryCmds c.startPc (lastPt W n.obls.toList).1.length c.startDefs
            (lastPt W n.obls.toList).2.length ++ preJ), fun F σ tr h => ?_,
        EntryChunks.append hall (EntryChunks.entries hlast ⟨k, c, hc, Or.inl rfl⟩ hchJ)⟩
      simp only [List.append_assoc, List.map_append] at h
      rcases WP.breach_append_inv h with hA | ⟨t1, σ1, t2, hrA, hrest, rfl⟩
      · exact BigStep.breach_append_left hA
      refine BigStep.breach_append_run hrA ?_
      rw [forkAlts_of_cont_some (f := fun x => r.nodes[x]?) hk hc]
      refine .here (.ite_nondet_false ?_)
      simp only [newEntries_eq]
      rcases WP.breach_append_inv hrest with hB | ⟨t3, σ2, t4, hrB, hC, rfl⟩
      · exact BigStep.breach_append_left hB
      · exact BigStep.breach_append_run hrB (hrJ F σ2 t4 (by simpa using hC))

/-- **What the tree program writes on the way to an obligation.** In a shaped tree, the check of
    every obligation of every node is reached in `Result.treeStmts` through chunks of the tree's
    points from the empty point to the obligation's, with checks between: the tree program
    reaches wherever the chunks followed by the check do. -/
theorem treeStmts_reaches {r : Result} (hs : TreeShaped r.nodes) {t : Nat} {nt : Node}
    {o : Obl}
    (ht : r.nodes[t]? = some nt) (ho : o ∈ nt.obls.toList) :
    ∃ pre, (∀ (F : Expression.Factory) σ tr,
        BigStep.BReach F ((pre ++ [checkCmd o]).map Stmt.cmd) σ tr →
        BigStep.BReach F r.treeStmts σ tr) ∧ EntryChunks (IsTreePoint r.nodes) ([], []) pre o.snap
            := by
  have hdesc : ∀ (t : Nat) (nt : Node), r.nodes[t]? = some nt →
      NodeDesc r.nodes 0 t ∧ ∃ n0, r.nodes[0]? = some n0 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro nt ht
      cases hp : nt.parent with
      | none =>
        rcases hs.roots t nt ht hp with rfl | ⟨j, nj, hj, hc⟩
        · exact ⟨.refl _, nt, ht⟩
        · obtain ⟨hjt, -⟩ := hs.cont j nj t hj hc
          obtain ⟨hd, h0⟩ := ih j hjt nj hj
          exact ⟨hd.snocCont hj hc, h0⟩
      | some p =>
        obtain ⟨hpt, np, hnp, -⟩ := hs.parent t nt p ht hp
        obtain ⟨hd, h0⟩ := ih p hpt np hnp
        exact ⟨hd.snoc ht hp, h0⟩
  obtain ⟨hd, n0, h0⟩ := hdesc t nt ht
  have htsize : t < r.nodes.size := by
    rcases Nat.lt_or_ge t r.nodes.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at ht
  obtain ⟨pre, hr, hch⟩ := node_reaches hs r.nodes.size 0 n0 ([], []) t h0
    ⟨List.nil_suffix, List.nil_suffix⟩ hd (by omega) nt o ht ho
  exact ⟨pre, fun F σ tr h => by rw [treeStmts_eq]; exact hr F σ tr h, hch⟩
end -- public section

/-! ## Statement lists of commands and `if *`s -/

/-- The command `c` is one of the statements `ss`, or of the branches of an `if *` among them. -/
public inductive CmdDeepIn (c : Command) : List Statement → Prop
  | head {rest : List Statement} : CmdDeepIn c (.cmd c :: rest)
  | tail {s : Statement} {rest : List Statement} : CmdDeepIn c rest → CmdDeepIn c (s :: rest)
  | thenB {t e rest : List Statement} {md : MetaData Expression} :
      CmdDeepIn c t → CmdDeepIn c (.ite .nondet t e md :: rest)
  | elseB {t e rest : List Statement} {md : MetaData Expression} :
      CmdDeepIn c e → CmdDeepIn c (.ite .nondet t e md :: rest)

/-- A command written in a fork's branches is written in the fork's statements. -/
private theorem forkAlts_deepIn {c : Command} {b : List Statement} {k : Option (List Statement)}
    (h : CmdDeepIn c b) : CmdDeepIn c (forkAlts b k) := by
  cases k with
  | none => exact h
  | some k => exact .thenB h

/-- Statements that are commands and `if *`s of such statements. -/
public inductive FlatStmts : List Statement → Prop
  | nil : FlatStmts []
  | cmd {c : Command} {rest : List Statement} : FlatStmts rest → FlatStmts (.cmd c :: rest)
  | ite {t e rest : List Statement} {md : MetaData Expression} :
      FlatStmts t → FlatStmts e → FlatStmts rest → FlatStmts (.ite .nondet t e md :: rest)

/-- FlatStmts statements appended are flat. -/
public theorem FlatStmts.append {a b : List Statement} (ha : FlatStmts a)
    (hb : FlatStmts b) : FlatStmts (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cmd _ ih => exact .cmd ih
  | ite h1 h2 _ _ _ ihr => exact .ite h1 h2 ihr

/-- Commands are flat. -/
public theorem FlatStmts.cmds (l : List Command) : FlatStmts (l.map Stmt.cmd) := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact .cmd ih

/-- A command of an appended list is of one of the parts. -/
public theorem CmdDeepIn.append_iff {c : Command} {a b : List Statement} :
    CmdDeepIn c (a ++ b) ↔ CmdDeepIn c a ∨ CmdDeepIn c b := by
  induction a with
  | nil =>
    simp only [List.nil_append]
    exact ⟨Or.inr, fun h => h.elim (fun h => by cases h) id⟩
  | cons s a ih =>
    constructor
    · intro h
      cases h with
      | head => exact Or.inl .head
      | tail h => exact (ih.1 h).imp .tail id
      | thenB h => exact Or.inl (.thenB h)
      | elseB h => exact Or.inl (.elseB h)
    · rintro (h | h)
      · cases h with
        | head => exact .head
        | tail h => exact .tail (ih.2 (Or.inl h))
        | thenB h => exact .thenB h
        | elseB h => exact .elseB h
      · exact .tail (ih.2 (Or.inr h))

/-- A command of a list of commands is one of them. -/
public theorem CmdDeepIn.cmds_iff {c : Command} {l : List Command} :
    CmdDeepIn c (l.map Stmt.cmd) ↔ c ∈ l := by
  induction l with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons c' l ih =>
    constructor
    · intro h
      cases h with
      | head => exact List.mem_cons_self ..
      | tail h => exact List.mem_cons_of_mem _ (ih.1 h)
    · intro h
      rcases List.mem_cons.1 h with rfl | h
      · exact .head
      · exact .tail (ih.2 h)

/-- An expression a flat statement list collects is one of a command of it. -/
public theorem FlatStmts.collect {ss : List Statement} (h : FlatStmts ss) :
    ∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, ∃ c, CmdDeepIn c ss ∧
      e ∈ Statement.cmdExprs c := by
  induction h with
  | nil => intro e he; simp [stmtsCollect_nil] at he
  | @cmd c rest _ ih =>
    intro e he
    rw [stmtsCollect_cons, stmtCollect_cmd, cmdCollect_of_ft_nil, List.mem_append] at he
    rcases he with he | he
    · exact ⟨c, .head, by simpa using he⟩
    · obtain ⟨c', h1, h2⟩ := ih e he
      exact ⟨c', .tail h1, h2⟩
  | @ite t e' rest md _ _ _ iht ihe ihr =>
    intro e he
    rw [stmtsCollect_cons, stmtCollect_ite] at he
    simp only [ExprOrNondet.toList, List.flatMap_nil, List.nil_append, List.mem_append] at he
    rcases he with (he | he) | he
    · obtain ⟨c', h1, h2⟩ := iht e he
      exact ⟨c', .thenB h1, h2⟩
    · obtain ⟨c', h1, h2⟩ := ihe e he
      exact ⟨c', .elseB h1, h2⟩
    · obtain ⟨c', h1, h2⟩ := ihr e he
      exact ⟨c', .tail h1, h2⟩

/-- The expressions of a command of a statement list are among those it collects. -/
public theorem CmdDeepIn.collect {c : Command} {ss : List Statement} (h : CmdDeepIn c ss) :
    ∀ e ∈ Statement.cmdExprs c, e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss := by
  induction h with
  | head =>
    intro e he
    rw [stmtsCollect_cons, stmtCollect_cmd, cmdCollect_of_ft_nil, List.mem_append]
    exact Or.inl (by simpa using he)
  | tail _ ih =>
    intro e he
    rw [stmtsCollect_cons, List.mem_append]
    exact Or.inr (ih e he)
  | thenB _ ih =>
    intro e he
    rw [stmtsCollect_cons, stmtCollect_ite, List.mem_append]
    exact Or.inl (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl (ih e he)))))
  | elseB _ ih =>
    intro e he
    rw [stmtsCollect_cons, stmtCollect_ite, List.mem_append]
    exact Or.inl (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (ih e he)))))

/-- A name a flat statement list defines is one a command of it defines. -/
public theorem FlatStmts.defined {ss : List Statement} (h : FlatStmts ss) :
    ∀ x ∈ Block.definedVars ss false, ∃ c, CmdDeepIn c ss ∧ x ∈ CmdExt.definedVars c := by
  induction h with
  | nil => intro x hx; simp [Block.definedVars] at hx
  | @cmd c rest _ ih =>
    intro x hx
    simp only [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars,
      List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨c, .head, hx⟩
    · obtain ⟨c', h1, h2⟩ := ih x hx
      exact ⟨c', .tail h1, h2⟩
  | @ite t e' rest md _ _ _ iht ihe ihr =>
    intro x hx
    simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨c', h1, h2⟩ := iht x hx
      exact ⟨c', .thenB h1, h2⟩
    · obtain ⟨c', h1, h2⟩ := ihe x hx
      exact ⟨c', .elseB h1, h2⟩
    · obtain ⟨c', h1, h2⟩ := ihr x hx
      exact ⟨c', .tail h1, h2⟩

/-- The names a command of a statement list defines are among those it defines. -/
public theorem CmdDeepIn.defined {c : Command} {ss : List Statement} (h : CmdDeepIn c ss) :
    ∀ x ∈ CmdExt.definedVars c, x ∈ Block.definedVars ss false := by
  induction h with
  | head =>
    intro x hx
    simp only [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, List.mem_append]
    exact Or.inl hx
  | tail _ ih =>
    intro x hx
    simp only [Block.definedVars, List.mem_append]
    exact Or.inr (ih x hx)
  | thenB _ ih =>
    intro x hx
    simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      List.mem_append]
    exact Or.inl (Or.inl (ih x hx))
  | elseB _ ih =>
    intro x hx
    simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      List.mem_append]
    exact Or.inl (Or.inr (ih x hx))

/-- A node `childrenArr` lists among a node's children has it as its parent. -/
public theorem parent_of_mem_childrenArr {r : Result} {j p : Nat}
    (h : j ∈ (childrenArr r)[p]?.getD []) : (r.nodes[j]? >>= (·.parent)) = some p := by
  let F := fun (cs : Array (List Nat)) i =>
    match r.nodes[i]? >>= (·.parent) with
    | some p => cs.modify p (· ++ [i])
    | none => cs
  have key : ∀ (l : List Nat) (cs : Array (List Nat)),
      (∀ q x, x ∈ cs[q]?.getD [] → (r.nodes[x]? >>= (fun n : Node => n.parent)) = some q) →
      ∀ q x, x ∈ (l.foldl F cs)[q]?.getD [] → (r.nodes[x]? >>= (fun n : Node => n.parent)) =
        some q := by
    intro l
    induction l with
    | nil => intro cs h; exact h
    | cons i l ih =>
      intro cs hcs
      refine ih (F cs i) fun q x hx => ?_
      simp only [F] at hx
      split at hx
      · rename_i q' hq'
        rw [Array.getElem?_modify] at hx
        split at hx
        · rename_i hqq
          subst hqq
          cases hc : cs[q']? with
          | none => rw [hc] at hx; simp at hx
          | some l' =>
            rw [hc] at hx
            simp only [Option.map_some, Option.getD_some, List.mem_append,
              List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hcs q' x (by rw [hc]; exact hx)
            · exact hq'
        · exact hcs q x hx
      · exact hcs q x hx
  exact key _ _ (fun q x hx => by
    rw [Array.getElem?_replicate] at hx
    split at hx <;> simp at hx) p j h

/-! ## What the tree program writes -/

/-- The point of an obligation of the tree. -/
@[expose] public def OblPt (nodes : Array Node) (Y : Snap) : Prop :=
  ∃ (j : Nat) (n : Node) (o : Obl), nodes[j]? = some n ∧ o ∈ n.obls.toList ∧ Y = o.snap

/-- The start of a node of the tree that has a parent or is a node's merged continuation. -/
@[expose] public def ChildPt (nodes : Array Node) (Y : Snap) : Prop :=
  ∃ (j : Nat) (n : Node), nodes[j]? = some n ∧
    ((∃ p, n.parent = some p) ∨ ∃ (i : Nat) (ni : Node), nodes[i]? = some ni ∧ ni.cont = some j) ∧
    Y = n.startSnap

/-- What a command of the tree program is: an entry of the point of an obligation or of a
    child's start (`entryCmds`), the check of an obligation of the tree, or the check
    `nodeStmts` writes when out of fuel. -/
@[expose] public def TreeCmd (nodes : Array Node) (c : Command) : Prop :=
  (∃ Y, (OblPt nodes Y ∨ ChildPt nodes Y) ∧ ∃ a b, c ∈ entryCmds Y.1 a Y.2 b) ∨
    (∃ (j : Nat) (n : Node) (o : Obl), nodes[j]? = some n ∧ o ∈ n.obls.toList ∧
      c = checkCmd o) ∨
    c = CmdExt.cmd (Cmd.check "<symexec_tree_depth>" Core.false #[])

/-- The commands that write a node's obligations are entries of their points or their checks. -/
private theorem mem_oblCmds {nodes : Array Node} {j : Nat} {n : Node}
    (hn : nodes[j]? = some n) :
    ∀ (l : List Obl), (∀ o ∈ l, o ∈ n.obls.toList) → ∀ (W : Snap) c, c ∈ oblCmds W l →
      TreeCmd nodes c
  | [], _, _, c, h => by cases h
  | o :: l, hl, W, c, h => by
    simp only [oblCmds, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact Or.inl ⟨o.snap, Or.inl ⟨j, n, o, hn, hl o (List.mem_cons_self ..), rfl⟩, _, _, h⟩
    · exact Or.inr (Or.inl ⟨j, n, o, hn, hl o (List.mem_cons_self ..), rfl⟩)
    · exact mem_oblCmds hn l (fun o' h' => hl o' (List.mem_cons_of_mem _ h')) o.snap c h

/-- Nesting flat branches as `if *`s keeps them flat, and a command of the nest is one of a
    branch. -/
private theorem fork_flat (branch : Nat → List Statement) (P : Command → Prop) (L : List Nat)
    (hb : ∀ j ∈ L, FlatStmts (branch j) ∧ ∀ c, CmdDeepIn c (branch j) → P c) :
    ∀ (js : List Nat) (acc : List Statement), (∀ j ∈ js, j ∈ L) →
      (FlatStmts acc ∧ ∀ c, CmdDeepIn c acc → P c) →
      FlatStmts (js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) acc) ∧
      ∀ c, CmdDeepIn c (js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) acc) →
        P c
  | [], acc, _, h => h
  | j :: js, acc, hjs, h => by
    simp only [List.foldl_cons]
    have hj := hb j (hjs j (List.mem_cons_self ..))
    refine fork_flat branch P L hb js _ (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      ⟨.ite hj.1 h.1 .nil, fun c hc => ?_⟩
    cases hc with
    | thenB hc => exact hj.2 c hc
    | elseB hc => exact h.2 c hc
    | tail hc => cases hc

/-- Commands followed by a fork's statements are flat, and a command of them has `P`, when the
    commands, the fork's branches and its merged continuation are flat and their commands have
    `P`. -/
private theorem append_forkAlts_flat {P : Command → Prop} {a b : List Statement}
    {k : Option (List Statement)} (ha : FlatStmts a ∧ ∀ c, CmdDeepIn c a → P c)
    (hb : FlatStmts b ∧ ∀ c, CmdDeepIn c b → P c)
    (hk : ∀ cs, k = some cs → FlatStmts cs ∧ ∀ c, CmdDeepIn c cs → P c) :
    FlatStmts (a ++ forkAlts b k) ∧ ∀ c, CmdDeepIn c (a ++ forkAlts b k) → P c := by
  have hf : FlatStmts (forkAlts b k) ∧ ∀ c, CmdDeepIn c (forkAlts b k) → P c := by
    cases k with
    | none => exact hb
    | some cs =>
      obtain ⟨h1, h2⟩ := hk cs rfl
      refine ⟨.ite hb.1 h1 .nil, fun c hc => ?_⟩
      cases hc with
      | thenB hc => exact hb.2 c hc
      | elseB hc => exact h2 c hc
      | tail hc => cases hc
  refine ⟨ha.1.append hf.1, fun c h => ?_⟩
  rcases CmdDeepIn.append_iff.1 h with h | h
  · exact ha.2 c h
  · exact hf.2 c h

/-- **What the tree program is made of**: `nodeStmts` with the tree's children writes flat
    statements, each of whose commands is a `TreeCmd`. -/
public theorem nodeStmts_sound (r : Result) :
    ∀ (fuel i : Nat) (W : Snap),
      FlatStmts (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length) ∧
      ∀ c, CmdDeepIn c (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length) →
        TreeCmd r.nodes c := by
  intro fuel
  induction fuel with
  | zero =>
    intro i W
    cases hni : r.nodes[i]? with
    | none =>
      rw [nodeStmts.eq_def, hni]
      exact ⟨.nil, fun c h => by cases h⟩
    | some n =>
      rw [nodeStmts.eq_def, hni]
      exact ⟨.cmd .nil, fun c h => by
        cases h with
        | head => exact Or.inr (Or.inr rfl)
        | tail h => cases h⟩
  | succ fuel ih =>
    intro i W
    cases hni : r.nodes[i]? with
    | none =>
      rw [nodeStmts.eq_def, hni]
      exact ⟨.nil, fun c h => by cases h⟩
    | some n =>
      have hn := hni
      rw [nodeStmts.eq_def, hni]
      dsimp only
      rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl)]
      let L := (childrenArr r)[i]?.getD []
      -- A branch into a child: its start's entries, then its statements.
      have hbranch : ∀ j ∈ L, FlatStmts (match r.nodes[j]? with
          | none => []
          | some c => newEntries c.startPc (lastPt W n.obls.toList).1.length c.startDefs
              (lastPt W n.obls.toList).2.length ++
            nodeStmts r (childrenArr r) fuel j c.startPc.length c.startDefs.length) ∧
          ∀ c', CmdDeepIn c' (match r.nodes[j]? with
          | none => []
          | some c => newEntries c.startPc (lastPt W n.obls.toList).1.length c.startDefs
              (lastPt W n.obls.toList).2.length ++
            nodeStmts r (childrenArr r) fuel j c.startPc.length c.startDefs.length) →
            TreeCmd r.nodes c' := by
        intro j hj
        split
        · exact ⟨.nil, fun c h => by cases h⟩
        · rename_i c hc
          obtain ⟨f1, f2⟩ := ih j c.startSnap
          rw [newEntries_eq]
          refine ⟨(FlatStmts.cmds _).append f1, fun c' h => ?_⟩
          rcases CmdDeepIn.append_iff.1 h with h | h
          · have hp := parent_of_mem_childrenArr hj
            rw [hc] at hp
            exact Or.inl ⟨c.startSnap, Or.inr ⟨j, c, hc, .inl ⟨i, hp⟩, rfl⟩, _, _,
              CmdDeepIn.cmds_iff.1 h⟩
          · exact f2 c' h
      have hfork := fun (js : List Nat) (acc : List Statement) =>
        fork_flat _ (TreeCmd r.nodes) L hbranch js acc
      have hrev : ∀ j js, L.reverse = j :: js → j ∈ L ∧ ∀ k ∈ js, k ∈ L := by
        intro j js h
        have h1 : ∀ k ∈ L.reverse, k ∈ L := fun k hk => List.mem_reverse.1 hk
        rw [h] at h1
        exact ⟨h1 j (List.mem_cons_self ..), fun k hk => h1 k (List.mem_cons_of_mem _ hk)⟩
      refine append_forkAlts_flat ⟨FlatStmts.cmds _, fun c h => ?_⟩ ?_ ?_
      · have h' : CmdDeepIn c ((oblCmds W n.obls.toList).map Stmt.cmd) := by simpa using h
        exact mem_oblCmds hn _ (fun _ h => h) W c (CmdDeepIn.cmds_iff.1 h')
      · split
        · exact ⟨.nil, fun c h => by cases h⟩
        · rename_i j js hjs
          obtain ⟨h1, h2⟩ := hrev j js hjs
          exact hfork js _ h2 (hbranch j h1)
      · -- The merged continuation: its start's entries, then its statements.
        intro cs hcs
        obtain ⟨k, hk, hc'⟩ := Option.bind_eq_some_iff.1 hcs
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hc'
        obtain ⟨f1, f2⟩ := ih k c.startSnap
        rw [newEntries_eq]
        refine ⟨(FlatStmts.cmds _).append f1, fun c' h => ?_⟩
        rcases CmdDeepIn.append_iff.1 h with h | h
        · exact Or.inl ⟨c.startSnap, Or.inr ⟨k, c, hc, .inr ⟨i, n, hn, hk⟩, rfl⟩, _, _,
            CmdDeepIn.cmds_iff.1 h⟩
        · exact f2 c' h

/-! ## Every point the tree program relies on is written -/

/-- What chunks from `W` to `X` write: each definition and path-condition entry of `X` is `W`'s
    or written by them. -/
private theorem chunks_mem {Q : Snap → Prop} {W X : Snap} {pre : List Command}
    (h : EntryChunks Q W pre X) :
    (∀ d ∈ X.2, d ∈ W.2 ∨ ∀ c ∈ defCmds d, c ∈ pre) ∧
      ∀ q ∈ X.1, q ∈ W.1 ∨ CmdExt.cmd (Cmd.assume q.1 q.2.1 q.2.2) ∈ pre := by
  induction h with
  | nil => exact ⟨fun d hd => Or.inl hd, fun q hq => Or.inl hq⟩
  | @entries W Y X rest hext _ _ ih =>
    refine ⟨fun d hd => ?_, fun q hq => ?_⟩
    · rcases ih.1 d hd with h | h
      · rw [List.eq_take_append_of_suffix hext.2, List.mem_append] at h
        rcases h with h | h
        · refine Or.inr fun c hc => List.mem_append.2 (Or.inl ?_)
          exact List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨d, List.mem_reverse.2 h, hc⟩))
        · exact Or.inl h
      · exact Or.inr fun c hc => List.mem_append.2 (Or.inr (h c hc))
    · rcases ih.2 q hq with h | h
      · rw [List.eq_take_append_of_suffix hext.1, List.mem_append] at h
        rcases h with h | h
        · refine Or.inr (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr ?_))))
          exact List.mem_map.2 ⟨q, List.mem_reverse.2 h, rfl⟩
        · exact Or.inl h
      · exact Or.inr (List.mem_append.2 (Or.inr h))
  | check _ _ ih =>
    exact ⟨fun d hd => (ih.1 d hd).imp id fun h c hc => List.mem_cons_of_mem _ (h c hc),
      fun q hq => (ih.2 q hq).imp id fun h => List.mem_cons_of_mem _ h⟩

/-- In the nested `if *`s `nodeStmts` writes a node's children as, the commands of each child's
    branch are written. -/
private theorem fork_deepIn (branch : Nat → List Statement) {cs : List Nat} {j : Nat}
    (hj : j ∈ cs) {c : Command} (h : CmdDeepIn c (branch j)) :
    CmdDeepIn c (match cs.reverse with
      | [] => []
      | j :: js => js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) (branch j)) := by
  have hj' : j ∈ cs.reverse := List.mem_reverse.2 hj
  generalize cs.reverse = l at hj'
  match l, hj' with
  | j0 :: js, hj' =>
    simp only
    have inv : ∀ (js : List Nat) (acc : List Statement) (S : List Nat),
        (∀ k ∈ S, CmdDeepIn c (branch k) → CmdDeepIn c acc) →
        ∀ k ∈ S ++ js, CmdDeepIn c (branch k) →
          CmdDeepIn c (js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) acc) := by
      intro js
      induction js with
      | nil => intro acc S hS k hk hb; exact hS k (by simpa using hk) hb
      | cons j1 js ih =>
        intro acc S hS k hk hb
        refine ih _ (j1 :: S) (fun k' hk' hb' => ?_) k
          (by
            simp only [List.mem_append, List.mem_cons] at hk ⊢
            rcases hk with h | h | h <;> simp [h]) hb
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact .thenB hb'
        · exact .elseB (hS k' hk' hb')
    exact inv js (branch j0) [j0] (fun k hk hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact hb) j
      (by simpa using hj') h

/-- In a shaped tree, the point of each obligation of a node below `i`, and the start of each
    node strictly below `i`, is reached in `i`'s statements through chunks of the tree's points
    from a written point `W` that `i`'s start extends, all of whose commands are written, given
    fuel past the node. -/
private theorem node_writes {r : Result} (hs : TreeShaped r.nodes) :
    ∀ (fuel i : Nat) (n : Node) (W : Snap) (t : Nat), r.nodes[i]? = some n →
      SnapExt W n.startSnap → NodeDesc r.nodes i t → t < i + fuel →
      ∀ (nt : Node) (Y : Snap), r.nodes[t]? = some nt →
        ((∃ o ∈ nt.obls.toList, Y = o.snap) ∨ (t ≠ i ∧ Y = nt.startSnap)) →
      ∃ pre, (∀ c ∈ pre, CmdDeepIn c (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length)) ∧
        EntryChunks (IsTreePoint r.nodes) W pre Y
  | 0, i, n, W, t, _, _, hd, ht, _, _, _, _ => absurd (hd.le hs) (by omega)
  | fuel + 1, i, n, W, t, hn, hW, hd, ht, nt, Y, hnt, hY => by
    have hchain := zip_ext hW (L := n.obls.toList.map Obl.snap)
      (fun a b h => hs.inNode i n hn a b h)
    obtain ⟨hall, heach⟩ := oblCmds_chunks (Q := IsTreePoint r.nodes) n.obls.toList W hchain
      (fun o' h => ⟨i, n, hn, Or.inr ⟨o', h, rfl⟩⟩)
    -- The commands of the node's obligations are written.
    have hobl : ∀ c ∈ oblCmds W n.obls.toList,
        CmdDeepIn c (nodeStmts r (childrenArr r) (fuel + 1) i W.1.length W.2.length) := by
      intro c hc
      rw [nodeStmts.eq_def, hn]
      dsimp only
      rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl)]
      refine CmdDeepIn.append_iff.2 (Or.inl ?_)
      have : CmdDeepIn c ((oblCmds W n.obls.toList).map Stmt.cmd) := CmdDeepIn.cmds_iff.2 hc
      simpa using this
    cases hd with
    | refl =>
      obtain rfl : nt = n := Option.some.inj (hnt.symm.trans hn)
      rcases hY with ⟨o, ho, rfl⟩ | ⟨hne, -⟩
      · obtain ⟨pre, post, heq, hch⟩ := heach o ho
        refine ⟨pre, fun c hc => hobl c (by rw [heq]; exact List.mem_append_left _ hc), hch⟩
      · exact absurd rfl hne
    | @child _ j _ c hj hpj hdj =>
      obtain ⟨hij, np, hnp, hext⟩ := hs.parent j c i hj hpj
      rw [show np = n from Option.some.inj (hnp.symm.trans hn)] at hext
      have hlast : SnapExt (lastPt W n.obls.toList) c.startSnap := by
        rw [lastPt_eq]
        have hl : n.lastSnap = (n.obls.toList.getLast?.map Obl.snap).getD n.startSnap := by
          rw [Array.getLast?_toList]; rfl
        rw [hl] at hext
        cases hg : n.obls.toList.getLast? with
        | none => rw [hg] at hext; exact hW.trans hext
        | some o' => rw [hg] at hext; exact hext
      have hjsize : j < r.nodes.size := by
        rcases Nat.lt_or_ge j r.nodes.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hj
      have hisize : i < r.nodes.size := by
        rcases Nat.lt_or_ge i r.nodes.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hn
      have hmem := mem_childrenArr (r := r) hjsize (by simp [hj, hpj]) hisize
      -- The commands of the branch into `j` are written.
      have hbr : ∀ c', CmdDeepIn c' (newEntries c.startPc (lastPt W n.obls.toList).1.length
          c.startDefs (lastPt W n.obls.toList).2.length ++
          nodeStmts r (childrenArr r) fuel j c.startPc.length c.startDefs.length) →
          CmdDeepIn c' (nodeStmts r (childrenArr r) (fuel + 1) i W.1.length W.2.length) := by
        intro c' hc'
        rw [nodeStmts.eq_def, hn]
        dsimp only
        rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl)]
        refine CmdDeepIn.append_iff.2 (Or.inr (forkAlts_deepIn ?_))
        refine fork_deepIn _ hmem ?_
        simp only [hj]
        exact hc'
      have hstart : EntryChunks (IsTreePoint r.nodes) W (oblCmds W n.obls.toList ++
          entryCmds c.startPc (lastPt W n.obls.toList).1.length c.startDefs
            (lastPt W n.obls.toList).2.length) c.startSnap := by
        have := EntryChunks.append hall (EntryChunks.entries (rest := []) hlast ⟨j, c, hj,
            Or.inl rfl⟩
          .nil)
        simpa [Node.startSnap] using this
      have hstartW : ∀ c' ∈ oblCmds W n.obls.toList ++
          entryCmds c.startPc (lastPt W n.obls.toList).1.length c.startDefs
            (lastPt W n.obls.toList).2.length,
          CmdDeepIn c' (nodeStmts r (childrenArr r) (fuel + 1) i W.1.length W.2.length) := by
        intro c' hc'
        rcases List.mem_append.1 hc' with h | h
        · exact hobl c' h
        · refine hbr c' (CmdDeepIn.append_iff.2 (Or.inl ?_))
          rw [newEntries_eq]
          exact CmdDeepIn.cmds_iff.2 h
      by_cases htj : t = j ∧ Y = c.startSnap
      · obtain ⟨rfl, rfl⟩ := htj
        exact ⟨_, hstartW, hstart⟩
      · have hY' : (∃ o ∈ nt.obls.toList, Y = o.snap) ∨ (t ≠ j ∧ Y = nt.startSnap) := by
          rcases hY with h | ⟨-, h⟩
          · exact Or.inl h
          · refine Or.inr ⟨fun htj' => htj ⟨htj', ?_⟩, h⟩
            subst htj'
            rw [Option.some.inj (hnt.symm.trans hj)] at h
            exact h
        obtain ⟨preJ, hwJ, hchJ⟩ := node_writes hs fuel j c c.startSnap t hj (SnapExt.refl _)
          hdj (by omega) nt Y hnt hY'
        refine ⟨_ ++ preJ, fun c' hc' => ?_, EntryChunks.append hstart hchJ⟩
        rcases List.mem_append.1 hc' with h | h
        · exact hstartW c' h
        · exact hbr c' (CmdDeepIn.append_iff.2 (Or.inr (hwJ c' h)))
    | @cont _ k _ n' hn' hk hdk =>
      obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
      obtain ⟨hik, c, hc, -, hext⟩ := hs.cont i n k hn hk
      have hlast := lastPt_ext hW hext
      -- The commands of the merged continuation are written.
      have hbr : ∀ c', CmdDeepIn c' (newEntries c.startPc (lastPt W n.obls.toList).1.length
          c.startDefs (lastPt W n.obls.toList).2.length ++
          nodeStmts r (childrenArr r) fuel k c.startPc.length c.startDefs.length) →
          CmdDeepIn c' (nodeStmts r (childrenArr r) (fuel + 1) i W.1.length W.2.length) := by
        intro c' hc'
        rw [nodeStmts.eq_def, hn]
        dsimp only
        rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl),
          forkAlts_of_cont_some (f := fun x => r.nodes[x]?) hk hc]
        exact CmdDeepIn.append_iff.2 (Or.inr (.elseB hc'))
      have hstart : EntryChunks (IsTreePoint r.nodes) W (oblCmds W n.obls.toList ++
          entryCmds c.startPc (lastPt W n.obls.toList).1.length c.startDefs
            (lastPt W n.obls.toList).2.length) c.startSnap := by
        have := EntryChunks.append hall (EntryChunks.entries (rest := []) hlast ⟨k, c, hc,
            Or.inl rfl⟩
          .nil)
        simpa [Node.startSnap] using this
      have hstartW : ∀ c' ∈ oblCmds W n.obls.toList ++
          entryCmds c.startPc (lastPt W n.obls.toList).1.length c.startDefs
            (lastPt W n.obls.toList).2.length,
          CmdDeepIn c' (nodeStmts r (childrenArr r) (fuel + 1) i W.1.length W.2.length) := by
        intro c' hc'
        rcases List.mem_append.1 hc' with h | h
        · exact hobl c' h
        · refine hbr c' (CmdDeepIn.append_iff.2 (Or.inl ?_))
          rw [newEntries_eq]
          exact CmdDeepIn.cmds_iff.2 h
      by_cases htk : t = k ∧ Y = c.startSnap
      · obtain ⟨rfl, rfl⟩ := htk
        exact ⟨_, hstartW, hstart⟩
      · have hY' : (∃ o ∈ nt.obls.toList, Y = o.snap) ∨ (t ≠ k ∧ Y = nt.startSnap) := by
          rcases hY with h | ⟨-, h⟩
          · exact Or.inl h
          · refine Or.inr ⟨fun htk' => htk ⟨htk', ?_⟩, h⟩
            subst htk'
            rw [Option.some.inj (hnt.symm.trans hc)] at h
            exact h
        obtain ⟨preJ, hwJ, hchJ⟩ := node_writes hs fuel k c c.startSnap t hc (SnapExt.refl _)
          hdk (by omega) nt Y hnt hY'
        refine ⟨_ ++ preJ, fun c' hc' => ?_, EntryChunks.append hstart hchJ⟩
        rcases List.mem_append.1 hc' with h | h
        · exact hstartW c' h
        · exact hbr c' (CmdDeepIn.append_iff.2 (Or.inr (hwJ c' h)))

/-- In a shaped tree, the check of each obligation of a node below `i` is written in `i`'s
    statements, from a written point `W` that `i`'s start extends, given fuel past the node. -/
private theorem node_checks {r : Result} (hs : TreeShaped r.nodes) :
    ∀ (fuel i : Nat) (n : Node) (W : Snap) (t : Nat), r.nodes[i]? = some n →
      SnapExt W n.startSnap → NodeDesc r.nodes i t → t < i + fuel →
      ∀ (nt : Node) (o : Obl), r.nodes[t]? = some nt → o ∈ nt.obls.toList →
      CmdDeepIn (checkCmd o) (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length)
  | 0, i, n, W, t, _, _, hd, ht, _, _, _, _ => absurd (hd.le hs) (by omega)
  | fuel + 1, i, n, W, t, hn, hW, hd, ht, nt, o, hnt, ho => by
    have hchain := zip_ext hW (L := n.obls.toList.map Obl.snap)
      (fun a b h => hs.inNode i n hn a b h)
    obtain ⟨-, heach⟩ := oblCmds_chunks (Q := IsTreePoint r.nodes) n.obls.toList W hchain
      (fun o' h => ⟨i, n, hn, Or.inr ⟨o', h, rfl⟩⟩)
    rw [nodeStmts.eq_def, hn]
    dsimp only
    rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl)]
    cases hd with
    | refl =>
      obtain rfl : nt = n := Option.some.inj (hnt.symm.trans hn)
      obtain ⟨pre, post, heq, -⟩ := heach o ho
      refine CmdDeepIn.append_iff.2 (Or.inl ?_)
      have : CmdDeepIn (checkCmd o) ((oblCmds W nt.obls.toList).map Stmt.cmd) :=
        CmdDeepIn.cmds_iff.2 (by rw [heq]; simp)
      simpa using this
    | @child _ j _ c hj hpj hdj =>
      obtain ⟨hij, np, hnp, hext⟩ := hs.parent j c i hj hpj
      have hjsize : j < r.nodes.size := by
        rcases Nat.lt_or_ge j r.nodes.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hj
      have hisize : i < r.nodes.size := by
        rcases Nat.lt_or_ge i r.nodes.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hn
      have hmem := mem_childrenArr (r := r) hjsize (by simp [hj, hpj]) hisize
      refine CmdDeepIn.append_iff.2 (Or.inr (forkAlts_deepIn ?_))
      refine fork_deepIn _ hmem ?_
      simp only [hj]
      exact CmdDeepIn.append_iff.2 (Or.inr (node_checks hs fuel j c c.startSnap t hj
        (SnapExt.refl _) hdj (by omega) nt o hnt ho))
    | @cont _ k _ n' hn' hk hdk =>
      obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
      obtain ⟨hik, c, hc, -, -⟩ := hs.cont i n k hn hk
      rw [forkAlts_of_cont_some (f := fun x => r.nodes[x]?) hk hc]
      refine CmdDeepIn.append_iff.2 (Or.inr (.elseB ?_))
      exact CmdDeepIn.append_iff.2 (Or.inr (node_checks hs fuel k c c.startSnap t hc
        (SnapExt.refl _) hdk (by omega) nt o hnt ho))

/-- **The tree program writes every point it relies on**: in a shaped tree, each
    definition and path-condition entry of each obligation's point and of each child's or merged
    continuation's start is written in `Result.treeStmts`, and so is each obligation's check. -/
public theorem treeStmts_writes {r : Result} (hs : TreeShaped r.nodes) :
    (∀ Y, (OblPt r.nodes Y ∨ ChildPt r.nodes Y) →
      (∀ d ∈ Y.2, ∀ c ∈ defCmds d, CmdDeepIn c r.treeStmts) ∧
      ∀ q ∈ Y.1, CmdDeepIn (CmdExt.cmd (Cmd.assume q.1 q.2.1 q.2.2)) r.treeStmts) ∧
    ∀ (j : Nat) (n : Node), r.nodes[j]? = some n → ∀ o ∈ n.obls.toList,
      CmdDeepIn (checkCmd o) r.treeStmts := by
  have hdesc : ∀ (t : Nat) (nt : Node), r.nodes[t]? = some nt →
      NodeDesc r.nodes 0 t ∧ ∃ n0, r.nodes[0]? = some n0 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro nt ht
      cases hp : nt.parent with
      | none =>
        rcases hs.roots t nt ht hp with rfl | ⟨j, nj, hj, hc⟩
        · exact ⟨.refl _, nt, ht⟩
        · obtain ⟨hjt, -⟩ := hs.cont j nj t hj hc
          obtain ⟨hd, h0⟩ := ih j hjt nj hj
          exact ⟨hd.snocCont hj hc, h0⟩
      | some p =>
        obtain ⟨hpt, np, hnp, -⟩ := hs.parent t nt p ht hp
        obtain ⟨hd, h0⟩ := ih p hpt np hnp
        exact ⟨hd.snoc ht hp, h0⟩
  refine ⟨fun Y hY => ?_, fun j n hn o ho => ?_⟩
  · obtain ⟨t, nt, ht, hY'⟩ : ∃ t nt, r.nodes[t]? = some nt ∧
        ((∃ o ∈ nt.obls.toList, Y = o.snap) ∨ (t ≠ 0 ∧ Y = nt.startSnap)) := by
      rcases hY with ⟨t, nt, o, ht, ho, rfl⟩ | ⟨t, nt, ht, ⟨p, hp⟩ | ⟨i, ni, hi, hc⟩, rfl⟩
      · exact ⟨t, nt, ht, Or.inl ⟨o, ho, rfl⟩⟩
      · obtain ⟨hpt, -⟩ := hs.parent t nt p ht hp
        exact ⟨t, nt, ht, Or.inr ⟨by omega, rfl⟩⟩
      · obtain ⟨hit, -⟩ := hs.cont i ni t hi hc
        exact ⟨t, nt, ht, Or.inr ⟨by omega, rfl⟩⟩
    obtain ⟨hd, n0, h0⟩ := hdesc t nt ht
    have htsize : t < r.nodes.size := by
      rcases Nat.lt_or_ge t r.nodes.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at ht
    obtain ⟨pre, hw, hch⟩ := node_writes hs r.nodes.size 0 n0 ([], []) t h0
      ⟨List.nil_suffix, List.nil_suffix⟩ hd (by omega) nt Y ht hY'
    obtain ⟨m1, m2⟩ := chunks_mem hch
    refine ⟨fun d hd c hc => ?_, fun q hq => ?_⟩
    · rcases m1 d hd with h | h
      · cases h
      · rw [treeStmts_eq]; exact hw c (h c hc)
    · rcases m2 q hq with h | h
      · cases h
      · rw [treeStmts_eq]; exact hw _ h
  · obtain ⟨hd, n0, h0⟩ := hdesc j n hn
    have hjsize : j < r.nodes.size := by
      rcases Nat.lt_or_ge j r.nodes.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hn
    rw [treeStmts_eq]
    exact node_checks hs r.nodes.size 0 n0 ([], []) j h0 ⟨List.nil_suffix, List.nil_suffix⟩ hd
      (by omega) n o hn ho
end Core.SymExec
