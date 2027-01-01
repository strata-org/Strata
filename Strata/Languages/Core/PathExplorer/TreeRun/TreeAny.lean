/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.TreeMerge
public import Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.TreeMerge
import all Strata.Languages.Core.PathExplorer.TreeRun.LoopInv
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerJoins
import Strata.Languages.Core.PathExplorerProps
import Strata.Util.DecidableEqProps

/-! # The path explorer's tree under any merge policy

For every merge policy, the tree of an `exploreWith` run of a body whose steps grow the path
(`StepGrows`) and are `StepRels` is `TreeShaped`, and its root starts at the empty point
(`exploreWith_treeShaped`), for a start with no open joins and definitions below its counter.
Every path still to run is at a leaf whose last point its own extends, with its definitions
below its counter, which is at most the explorer's; and for each of its joins, it keeps the fork
node's last point (`JoinPt`), with its joins opened in order (`PtOK`). So a merge of a fork's
branches continues at a new node whose start extends the fork node's last point
(`TreeShaped.cont`). Every function of the loop but `placeInTree` keeps each node's parent,
start and obligations and adds only nodes without a parent (`PtsKept`); `placeInTree` keeps every
node's start (`StartKept`) and adds a one-outcome step's obligations to the path's node. The
loop's induction is `LoopInv`'s, for the invariant `TreeInv`, the relation `Grown` and `PtOK` of the
paths still to run (`treeInv`).
-/

namespace Core.SymExec

open Imperative Lambda

section

variable {scfg : ExploreCfg} {C σ : Type}

/-! ## Keeping the nodes' points -/

/-- The tree `b` keeps the parent, start and obligations of every node of `a`, and its other nodes
    have no parent. -/
private def PtsKept (a b : Array Node) : Prop :=
  (∀ (k : Nat) (n : Node), a[k]? = some n → ∃ m : Node, b[k]? = some m ∧ m.parent = n.parent ∧
    m.startSnap = n.startSnap ∧ m.obls = n.obls) ∧
  ∀ (k : Nat) (m : Node), b[k]? = some m → a[k]? = none → m.parent = none

/-- A tree keeps its own points. -/
private theorem PtsKept.refl (a : Array Node) : PtsKept a a :=
  ⟨fun _ n h => ⟨n, h, rfl, rfl, rfl⟩, fun _ _ h h' => by rw [h] at h'; cases h'⟩

/-- `PtsKept` is transitive. -/
private theorem PtsKept.trans {a b c : Array Node} (h₁ : PtsKept a b) (h₂ : PtsKept b c) :
    PtsKept a c := by
  refine ⟨fun k n hk => ?_, fun k m hk ha => ?_⟩
  · obtain ⟨m, hm, p1, s1, o1⟩ := h₁.1 k n hk
    obtain ⟨m', hm', p2, s2, o2⟩ := h₂.1 k m hm
    exact ⟨m', hm', p2.trans p1, s2.trans s1, o2.trans o1⟩
  · cases hb : b[k]? with
    | none => exact h₂.2 k m hk hb
    | some m' =>
      obtain ⟨m'', hm'', p2, -, -⟩ := h₂.1 k m' hb
      rw [hk] at hm''; cases hm''
      rw [p2]; exact h₁.2 k m' hb ha

/-- A tree with the same nodes up to status keeps the points. -/
private theorem PtsKept.of_strip {a b : Array Node} (h : Strip b a) : PtsKept a b := by
  refine ⟨fun k n hk => ?_, fun k m hk ha => ?_⟩
  · obtain ⟨m, hm, he⟩ := h.symm.get hk
    obtain ⟨h1, h2, h3, -, -⟩ := strip_eq he
    exact ⟨m, hm, h1, h2, h3⟩
  · have := h k
    rw [hk, ha] at this; cases this

/-- Adding a node without a parent keeps the points. -/
private theorem PtsKept.push (a : Array Node) {nd : Node} (hp : nd.parent = none) :
    PtsKept a (a.push nd) := by
  refine ⟨fun k n hk => ⟨n, ?_, rfl, rfl, rfl⟩, fun k m hk ha => ?_⟩
  · have hlt : k < a.size := (Array.getElem?_eq_some_iff.1 hk).1
    rw [Array.getElem?_push_lt hlt]
    exact (Array.getElem?_eq_getElem hlt).symm.trans hk
  · rw [Array.getElem?_push] at hk
    split at hk
    · cases hk; exact hp
    · rw [hk] at ha; cases ha

/-- A node with the same start and obligations has the same last point. -/
private theorem lastSnap_eq {m n : Node} (h1 : m.startSnap = n.startSnap) (h2 : m.obls = n.obls) :
    m.lastSnap = n.lastSnap := by
  simp only [Node.lastSnap, h2]
  rw [h1]

/-- A leaf stays one in a tree that keeps the points. -/
private theorem IsLeaf.kept {a b : Array Node} (h : PtsKept a b) {i : Nat} (hl : IsLeaf a i) :
    IsLeaf b i := fun k m hk => by
  cases ha : a[k]? with
  | none => rw [h.2 k m hk ha]; simp
  | some n =>
    obtain ⟨m', hm', hp, -, -⟩ := h.1 k n ha
    rw [hk] at hm'; cases hm'
    rw [hp]; exact hl k n ha

/-! ## What a path still to run keeps -/

/-- The join `J` opens before the join `j` on one path: it has a shorter path condition and
    a counter no larger. -/
private abbrev Encl (j J : Join) : Prop := J.basePcLen < j.basePcLen ∧ J.baseNext ≤ j.baseNext

/-- What the tree's shape needs of a path still to run at node `i` with path state `st` and joins
    `js`, in the tree `nodes` at the explorer's counter `N`: `i` is a leaf whose last point `st`'s
    extends; `st`'s definitions are below its counter, which is at most `N`; for each join, `st`
    keeps the fork node's last point (`JoinPt`); and each join opens after the joins listed
    after it (`Encl`). -/
private def PtOK (nodes : Array Node) (N i : Nat) (st : PathState) (js : List Join) : Prop :=
  (∃ n, nodes[i]? = some n ∧ SnapExt n.lastSnap st.snap) ∧ IsLeaf nodes i ∧
    (∀ d ∈ st.defs, d.idx < st.next) ∧ st.next ≤ N ∧
    (∀ j ∈ js, ∃ nj, nodes[j.node]? = some nj ∧ JoinPt j nj.lastSnap st) ∧ js.Pairwise Encl

/-- `PtOK` carries over to a tree that keeps the points and a larger counter. -/
private theorem PtOK.mono {a b : Array Node} {N N' i : Nat} {st : PathState} {js : List Join}
    (h : PtsKept a b) (hN : N ≤ N') (hp : PtOK a N i st js) : PtOK b N' i st js := by
  obtain ⟨⟨n, hn, hx⟩, hl, hd, hle, hj, hpw⟩ := hp
  obtain ⟨m, hm, -, h2, h3⟩ := h.1 i n hn
  refine ⟨⟨m, hm, lastSnap_eq h2 h3 ▸ hx⟩, hl.kept h, hd, Nat.le_trans hle hN, fun j hjm => ?_,
    hpw⟩
  obtain ⟨nj, hnj, hjp⟩ := hj j hjm
  obtain ⟨mj, hmj, -, g2, g3⟩ := h.1 j.node nj hnj
  exact ⟨mj, hmj, lastSnap_eq g2 g3 ▸ hjp⟩

/-- `PtOK` holds of some of the joins. -/
private theorem PtOK.sublist {nodes : Array Node} {N i : Nat} {st : PathState}
    {js js' : List Join} (hs : js'.Sublist js) (hp : PtOK nodes N i st js) :
    PtOK nodes N i st js' :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun j hj => hp.2.2.2.2.1 j (hs.subset hj),
    hp.2.2.2.2.2.sublist hs⟩

/-- The explorer's state keeps the tree shaped: the tree is `TreeShaped`, and every path still to
    run is `PtOK` at the explorer's counter. -/
private def TreeInv (s : DState C σ) : Prop :=
  TreeShaped s.nodes ∧ ∀ x ∈ s.live, PtOK s.nodes s.next x.node x.st x.joins

/-- From `s` to `t`: `t` keeps the tree shaped, keeps `s`'s points, and has a counter no
    smaller. -/
private def Grown (s t : DState C σ) : Prop :=
  TreeInv t ∧ PtsKept s.nodes t.nodes ∧ s.next ≤ t.next

/-- `Grown` composes. -/
private theorem Grown.trans {s t u : DState C σ} (h₁ : Grown s t) (h₂ : Grown t u) : Grown s u :=
  ⟨h₂.1, h₁.2.1.trans h₂.2.1, Nat.le_trans h₁.2.2 h₂.2.2⟩

/-- A state with the same tree, counter and some of the paths still to run keeps `TreeInv`. -/
private theorem TreeInv.of_live {s t : DState C σ} (h : TreeInv s) (hn : t.nodes = s.nodes)
    (hx : t.next = s.next) (hl : ∀ x ∈ t.live, x ∈ s.live) : TreeInv t :=
  ⟨hn ▸ h.1, fun x hm => hn ▸ hx ▸ h.2 x (hl x hm)⟩

/-! ## A merge -/

/-- Setting a node's merged continuation keeps every other part of the nodes. -/
private theorem Strip.modify_cont {a b : Array Node} (h : Strip a b) (f c : Nat) :
    Strip (a.modify f fun n => { n with cont := some c })
      (b.modify f fun n => { n with cont := some c }) := by
  intro k
  rw [Array.getElem?_modify, Array.getElem?_modify]
  split
  · have hk := h k
    cases ha : a[k]? <;> cases hb : b[k]? <;> rw [ha, hb] at hk <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hk ⊢
    simp only [strip, Prod.mk.injEq] at hk ⊢
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, trivial⟩
  · exact h k

/-- Marking a node `joined` keeps every part of the nodes but statuses. -/
private theorem strip_setJoined (nodes : Array Node) (i f : Nat) :
    Strip (setJoined nodes i f) nodes := by
  intro k
  unfold setJoined
  rw [Array.getElem?_modify]
  split
  · cases nodes[k]? <;> rfl
  · rfl

/-- **A merge keeps the tree shaped**: adding the merged path's node `nd`, without parent,
    obligations or continuation, as the continuation of the fork node `f`, which had none and whose
    last point `nd`'s start extends, keeps `TreeShaped`. -/
private theorem cont_push_tree {nodes : Array Node} {nd nf : Node} {f : Nat}
    (hts : TreeShaped nodes) (hf : nodes[f]? = some nf) (hfc : nf.cont = none)
    (hx : SnapExt nf.lastSnap nd.startSnap) (hp : nd.parent = none) (hob : nd.obls = #[])
    (hco : nd.cont = none) :
    TreeShaped ((nodes.push nd).modify f fun n => { n with cont := some nodes.size }) := by
  have hfl : f < nodes.size := (Array.getElem?_eq_some_iff.1 hf).1
  let A := (nodes.push nd).modify f fun n => { n with cont := some nodes.size }
  have hget : ∀ (k : Nat) n, A[k]? = some n →
      (k = nodes.size ∧ n = nd) ∨
        (k = f ∧ n = { nf with cont := some nodes.size }) ∨
        (k < nodes.size ∧ k ≠ f ∧ nodes[k]? = some n) := by
    intro k n hk
    simp only [A, Array.getElem?_modify, Array.getElem?_push] at hk
    by_cases hkf : f = k
    · subst hkf
      simp only [↓reduceIte, show ¬ f = nodes.size by omega, hf, Option.map_some,
        Option.some.injEq] at hk
      exact Or.inr (Or.inl ⟨rfl, hk.symm⟩)
    · simp only [hkf, ↓reduceIte] at hk
      split at hk
      · rename_i h; exact Or.inl ⟨h, (Option.some.inj hk).symm⟩
      · rename_i h
        refine Or.inr (Or.inr ⟨?_, fun h' => hkf h'.symm, hk⟩)
        rcases Nat.lt_or_ge k nodes.size with h' | h'
        · exact h'
        · rw [Array.getElem?_eq_none h'] at hk; cases hk
  have hback : ∀ (k : Nat) n, nodes[k]? = some n → k ≠ f → A[k]? = some n := by
    intro k n hk hkf
    have hlt : k < nodes.size := (Array.getElem?_eq_some_iff.1 hk).1
    simp only [A, Array.getElem?_modify, Array.getElem?_push, show ¬ f = k from fun h => hkf h.symm,
      ↓reduceIte, show ¬ k = nodes.size by omega, hk]
  have hatf : A[f]? = some { nf with cont := some nodes.size } := by
    simp only [A, Array.getElem?_modify, Array.getElem?_push, ↓reduceIte,
      show ¬ f = nodes.size by omega, hf, Option.map_some]
  have hatn : A[nodes.size]? = some nd := by
    simp only [A, Array.getElem?_modify, Array.getElem?_push, show ¬ f = nodes.size by omega,
      ↓reduceIte]
  -- A node of `nodes` has, in `A`, a node with the same parent, start and obligations.
  have hsame : ∀ (k : Nat) n, nodes[k]? = some n → ∃ m, A[k]? = some m ∧ m.parent = n.parent ∧
      m.startSnap = n.startSnap ∧ m.obls = n.obls := by
    intro k n hk
    by_cases hkf : k = f
    · subst hkf; rw [hf] at hk; cases hk; exact ⟨_, hatf, rfl, rfl, rfl⟩
    · exact ⟨n, hback k n hk hkf, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k n hk
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, h⟩
    · simp [hob]
    · exact hts.inNode f nf hf
    · exact hts.inNode k n h
  · intro k n q hk hq
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨hkf, rfl⟩ | ⟨-, -, h⟩
    · rw [hp] at hq; cases hq
    · rw [hkf]
      obtain ⟨hlt, np, hnp, hx'⟩ := hts.parent f nf q hf hq
      obtain ⟨m, hm, -, h2, h3⟩ := hsame q np hnp
      exact ⟨hlt, m, hm, lastSnap_eq h2 h3 ▸ hx'⟩
    · obtain ⟨hlt, np, hnp, hx'⟩ := hts.parent k n q h hq
      obtain ⟨m, hm, -, h2, h3⟩ := hsame q np hnp
      exact ⟨hlt, m, hm, lastSnap_eq h2 h3 ▸ hx'⟩
  · intro k n c hk hc
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨hkf, rfl⟩ | ⟨-, -, h⟩
    · rw [hco] at hc; cases hc
    · cases hc; exact ⟨hkf ▸ hfl, nd, hatn, hp, hx⟩
    · obtain ⟨hlt, nc, hnc, hpc, hx'⟩ := hts.cont k n c h hc
      obtain ⟨m, hm, p1, s1, -⟩ := hsame c nc hnc
      exact ⟨hlt, m, hm, p1.trans hpc, s1 ▸ hx'⟩
  · intro k n hk hq
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨hkf, rfl⟩ | ⟨-, -, h⟩
    · exact Or.inr ⟨f, _, hatf, rfl⟩
    · rw [hkf]
      rcases hts.roots f nf hf hq with h0 | ⟨j, nj, hj, hcj⟩
      · exact Or.inl h0
      · by_cases hjf : j = f
        · subst hjf; rw [hf] at hj; cases hj; rw [hfc] at hcj; cases hcj
        · exact Or.inr ⟨j, nj, hback j nj hj hjf, hcj⟩
    · rcases hts.roots k n h hq with h0 | ⟨j, nj, hj, hcj⟩
      · exact Or.inl h0
      · by_cases hjf : j = f
        · subst hjf; rw [hf] at hj; cases hj; rw [hfc] at hcj; cases hcj
        · exact Or.inr ⟨j, nj, hback j nj hj hjf, hcj⟩

/-- Adding the merged path's node `nd`, without parent, as the continuation of node `f` keeps the
    points. -/
private theorem ptsKept_cont_push (nodes : Array Node) {nd : Node} (f : Nat)
    (hp : nd.parent = none) :
    PtsKept nodes ((nodes.push nd).modify f fun n => { n with cont := some nodes.size }) := by
  refine (PtsKept.push nodes hp).trans ⟨fun k n hk => ?_, fun k m hk ha => ?_⟩
  · rw [Array.getElem?_modify]
    split
    · rw [hk]; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact ⟨n, hk, rfl, rfl, rfl⟩
  · rw [Array.getElem?_modify, ha] at hk
    split at hk <;> cases hk

/-! ## Placing paths -/

/-- The paths still to run after taking fork `f`'s waiting paths out are paths of `s`. -/
private theorem live_of_clearFork (s : DState C σ) (f k : Nat) :
    ∀ x ∈ (clearFork s f k).live, x ∈ s.live := fun x hx => by
  have h := (live_map_clearFork id s f k).mem_iff (a := x)
  simp only [List.map_id] at h
  exact h.2 (List.mem_append_left _ hx)

/-- `Grown` from a state to itself. -/
private theorem Grown.refl {s : DState C σ} (h : TreeInv s) : Grown s s :=
  ⟨h, .refl _, Nat.le_refl _⟩

/-- Adding a path that is `PtOK` to the worklist keeps `TreeInv`. -/
private theorem TreeInv.push {s : DState C σ} {e : Entry C σ} (h : TreeInv s)
    (he : PtOK s.nodes s.next e.node e.st e.joins) : TreeInv { s with work := e :: s.work } := by
  refine ⟨h.1, fun x hx => ?_⟩
  simp only [DState.live, List.mem_append, List.mem_cons] at hx
  rcases hx with (rfl | hx) | hx
  · exact he
  · exact h.2 x (by simp [DState.live, hx])
  · exact h.2 x (by simp [DState.live, hx])

/-- Folding a placement that is `Grown` for every path it places, `PtOK` with the joins `it`
    gives, is `Grown`. -/
private theorem foldl_grown {gf : DState C σ → Entry C σ → DState C σ}
    {it : Entry C σ → List Join × Nat}
    (hg : ∀ s e L G, JW s (it e :: L) G → TreeInv s → PtOK s.nodes s.next e.node e.st (it e).1 →
      Grown s (gf s e))
    (hgj : PlaceJ gf it) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ) (L : List (List Join × Nat))
      (G : List (List Join)), JW s (ps.map it ++ L) G → TreeInv s →
      (∀ p ∈ ps, PtOK s.nodes s.next p.node p.st (it p).1) → Grown s (ps.foldl gf s)
  | [], _, _, _, _, hI, _ => .refl hI
  | p :: ps, s, L, G, hJ, hI, hps => by
    have g1 := hg s p (ps.map it ++ L) G hJ hI (hps p List.mem_cons_self)
    have hJ1 := (hgj s p _ G hJ).1
    exact g1.trans (foldl_grown hg hgj ps (gf s p) L G hJ1 g1.1
      (fun q hq => (hps q (List.mem_cons_of_mem _ hq)).mono g1.2.1 g1.2.2))

/-- **Placing a path keeps the tree shaped** (`Grown`), for a path that is `PtOK`, and so does
    letting a fork's paths continue, merged or not. -/
private theorem loopKeeps_ti (R : Run scfg C σ) :
    LoopKeeps R (fun s e t => ∀ L G, JW s (e.item :: L) G → TreeInv s →
        PtOK s.nodes s.next e.node e.st e.joins → Grown s t)
      (fun s t => ∀ L G, JW s L G → TreeInv s → Grown s t) where
  push _ _ _ _ _ _ hI he := ⟨hI.push he, .refl _, Nat.le_refl _⟩
  pushNoJoins _ _ _ _ _ hI he :=
    ⟨hI.push (he.sublist (List.nil_sublist _)), .refl _, Nat.le_refl _⟩
  wait s e j js t hj _ hJn L G hJ hI he := by
    have hjf : j.fork < s.waiting.size :=
      hJ.forks e.joins (by simp [Entry.item]) j (by simp [hj])
    have hI1 : TreeInv { s with waiting := s.waiting.modify j.fork (· ++ [e]),
                                waitingCount := s.waitingCount + 1 } := by
      refine ⟨hI.1, fun x hx => ?_⟩
      simp only [DState.live, List.mem_append, Array.toList_modify] at hx
      rw [List.mem_flatten_modify_append (by simpa using hjf)] at hx
      rcases hx with hx | hx | rfl
      · exact hI.2 x (by simp [DState.live, hx])
      · exact hI.2 x (by simp [DState.live, hx])
      · exact he
    exact hJn L G (jw_wait hJ hjf hj rfl) hI1
  pass s e j js n u hj _ _ hJn hP L G hJ hI he := by
    have hJ1 := jw_pass hj hJ
    have g1 := hJn _ G hJ1 hI
    have hJ2 := (joinBranchesF_jw (R := R) (n + 1) _ j.fork _ G hJ1).1
    exact g1.trans (hP L G hJ2 g1.1
      ((he.sublist (by rw [hj]; exact List.sublist_cons_self _ _)).mono g1.2.1 g1.2.2))
  stay _ _ _ _ hI := .refl hI
  release s f n r hlen hP L G hJ hI := by
    have hJ1 := jw_release (s.waitingCount - (s.waiting[f]?.getD []).length) hJ hlen
    have hI1 : TreeInv { s with waiting := s.waiting.set! f [],
                                waitingCount := s.waitingCount - (s.waiting[f]?.getD []).length,
                                inBranches := s.inBranches.set! f 0, mergesRefused := r } :=
      hI.of_live rfl rfl (fun x hx => live_of_clearFork s f 0 x hx)
    exact foldl_grown (gf := fun t p => placeF R n t { p with joins := p.joins.drop 1 })
      (fun t e L G h hI' he' => hP t { e with joins := e.joins.drop 1 } L G h hI' he')
      (fun t e L G h => placeF_jw n t { e with joins := e.joins.drop 1 } L G h) _ _ L G hJ1 hI1
      (fun p hp => (hI.2 p (mem_live_of_waiting hp)).sublist (List.drop_sublist _ _))
  merge s f n jp a b m d u n' hlen hab2 hjp' hsd _ hmb hP L G hJ hI := by
    obtain ⟨ja, jb, r, ha, hb, hjab, -, -, hjp⟩ := jw_mergeJoins hJ hab2 hjp' hsd
    have hwa : a ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
    have hwb : b ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
    have hPa := hI.2 a (mem_live_of_waiting hwa)
    have hPb := hI.2 b (mem_live_of_waiting hwb)
    obtain ⟨nf, hnf, hjpa⟩ := hPa.2.2.2.2.1 ja (by simp [ha])
    have hjpn : jp.node = ja.node ∧ jp.baseNext = ja.baseNext ∧ jp.basePcLen = ja.basePcLen := by
      rcases hjp with h | h
      · subst h; exact ⟨rfl, rfl, rfl⟩
      · subst h; rw [hjab]; exact ⟨rfl, rfl, rfl⟩
    have hnf' : s.nodes[jp.node]? = some nf := hjpn.1 ▸ hnf
    have hext := mergeBranches_extends hmb (hjpa.congr hjpn.2.1 hjpn.2.2)
    have hjn := hJ.jnodes a.joins (by
      simp only [List.map_append, List.mem_append, List.map_map, DState.items]
      exact .inl (.inl (List.mem_map.2 ⟨a, mem_live_of_waiting hwa, rfl⟩))) ja (by simp [ha])
    have hnfc : nf.cont = none := by
      have := hjn.2.2
      simp only [nodeCont, hnf, Option.bind_some] at this
      exact this
    let nd : Node := { parent := none, cond := none, startPc := m.st.pc, startDefs := m.st.defs }
    have hts := cont_push_tree (nd := nd) hI.1 hnf' hnfc hext rfl rfl rfl
    have hS : Strip (joinedState s f jp a b m u n').nodes
        ((s.nodes.push nd).modify jp.node fun n => { n with cont := some s.nodes.size }) :=
      Strip.modify_cont ((strip_setJoined _ _ _).trans (strip_setJoined _ _ _)) _ _
    have hK : PtsKept s.nodes (joinedState s f jp a b m u n').nodes :=
      (ptsKept_cont_push s.nodes jp.node rfl).trans (PtsKept.of_strip hS)
    obtain ⟨hnn, hmn⟩ := mergeBranches_next hmb
    have hI1 : TreeInv (joinedState s f jp a b m u n') :=
      ⟨hts.strip hS, fun x hx => (hI.2 x (live_of_clearFork s f 0 x hx)).mono hK hnn⟩
    have hja := mergeBranches_joins hmb
    -- The merged path's node: the new one, a leaf starting at the merged path's point.
    have hlt : jp.node < s.nodes.size := (Array.getElem?_eq_some_iff.1 hnf').1
    have hatn : ((s.nodes.push nd).modify jp.node
        fun n => { n with cont := some s.nodes.size })[s.nodes.size]? = some nd := by
      simp only [Array.getElem?_modify, Array.getElem?_push, show ¬ jp.node = s.nodes.size by omega,
        ↓reduceIte]
    obtain ⟨nm, hnm, hsm⟩ := hS.symm.get hatn
    have hPm :
        PtOK (joinedState s f jp a b m u n').nodes n' s.nodes.size m.st (a.joins.drop 1) := by
      refine ⟨⟨nm, hnm, ?_⟩, fun k n hk hp => ?_, mergeBranches_defsBelow hmb hPa.2.2.1 hPb.2.2.1
        hPa.2.2.2.1 hPb.2.2.2.1, hmn ▸ Nat.le_refl _, fun J hJm => ?_, ?_⟩
      · rw [(strip_eq hsm).2.2.2.2]
        exact SnapExt.refl _
      · obtain ⟨hlt', -⟩ := (hts.strip hS).parent k n _ hk hp
        have hks : k < (joinedState s f jp a b m u n').nodes.size :=
          (Array.getElem?_eq_some_iff.1 hk).1
        simp [joinedState, setJoined] at hks
        omega
      · rw [ha, List.drop_one, List.tail_cons] at hJm
        obtain ⟨nj, hnj, hJp⟩ := hPa.2.2.2.2.1 J (by rw [ha]; exact List.mem_cons_of_mem _ hJm)
        have hpw := hPa.2.2.2.2.2
        rw [ha, List.pairwise_cons] at hpw
        obtain ⟨hl1, hl2⟩ := hpw.1 J hJm
        obtain ⟨mj, hmj, -, g2, g3⟩ := hK.1 J.node nj hnj
        refine ⟨mj, hmj, lastSnap_eq g2 g3 ▸ mergeBranches_joinPt hmb hJp ?_ ?_ ?_⟩
        · rw [hjpn.2.2]; exact hl1
        · rw [hjpn.2.1]; exact hl2
        · exact Nat.le_trans hJp.1 hPa.2.2.2.1
      · exact hPa.2.2.2.2.2.sublist (List.drop_sublist _ _)
    have hJm : JW (joinedState s f jp a b m u n') ((joinedEntry R s jp a b m).item :: L) G := by
      show JW _ ((m.joins, s.nodes.size) :: L) G
      rw [hja]
      exact jw_merge (k := 0) hJ hlen hab2 hjp' _ rfl rfl _ rfl rfl rfl
        (by simp only [joinedState, hja])
    have g := hP _ _ L G hJm hI1 (by
      show PtOK _ _ s.nodes.size m.st m.joins
      rw [hja]; exact hPm)
    exact ⟨g.1, hK.trans g.2.1, Nat.le_trans hnn g.2.2⟩

/-! ## The loop's invariant -/

/-- The tree's shape as an invariant of the explorer's loop, with no ghost: `TreeInv`, `Grown` and
    `PtOK` at the state's tree and counter. -/
private def treeInv : LoopInv C σ Unit where
  I _ s := TreeInv s
  K _ s _ t := Grown s t
  Pe _ s i _ st js := PtOK s.nodes s.next i st js
  refl h := Grown.refl h
  trans h₁ h₂ := Grown.trans h₁ h₂
  inv h := h.1
  pe_mono h hp := PtOK.mono h.2.1 h.2.2 hp
  transfer h hn hx _ hl :=
    ⟨⟨TreeShaped.strip hn h.1, fun x hm =>
        PtOK.mono (PtsKept.of_strip hn) (Nat.le_of_eq hx.symm) (h.2 x (hl x hm))⟩,
      PtsKept.of_strip hn, Nat.le_of_eq hx.symm⟩

/-- Placing a path that is `PtOK`, and letting a fork's paths continue, are `Grown`. -/
private theorem treeInv_keeps (R : Run scfg C σ) : (treeInv (C := C) (σ := σ)).Keeps R :=
  ⟨fun n s e L G _ hJ hI he => ⟨(), placeF_keeps (loopKeeps_ti R) n s e L G hJ hI he⟩,
    fun n s f L G _ hJ hI => ⟨(), joinBranchesF_keeps (loopKeeps_ti R) n s f L G hJ hI⟩⟩

/-! ## A step -/

/-- The tree `b` keeps the start of every node of `a`. -/
private def StartKept (a b : Array Node) : Prop :=
  ∀ (k : Nat) (n : Node), a[k]? = some n → ∃ m : Node, b[k]? = some m ∧ m.startSnap = n.startSnap

/-- A tree keeps its own starts. -/
private theorem StartKept.refl (a : Array Node) : StartKept a a := fun _ n h => ⟨n, h, rfl⟩

/-- `StartKept` is transitive. -/
private theorem StartKept.trans {a b c : Array Node} (h₁ : StartKept a b) (h₂ : StartKept b c) :
    StartKept a c := fun k n hk =>
  let ⟨m, hm, h1⟩ := h₁ k n hk
  let ⟨m', hm', h2⟩ := h₂ k m hm
  ⟨m', hm', h2.trans h1⟩

/-- A tree that keeps the points keeps the starts. -/
private theorem PtsKept.startKept {a b : Array Node} (h : PtsKept a b) : StartKept a b :=
  fun k n hk => let ⟨m, hm, _, h2, _⟩ := h.1 k n hk; ⟨m, hm, h2⟩

/-- A fork that opens a join has outcomes whose path conditions are one entry in front of the
    path's. -/
private theorem forkGuard_pc {pc : List PCEntry} {outs : Outcomes C} {g : Expression.Expr}
    (h : forkGuard? pc outs = some g) : ∀ x ∈ outs, ∃ p, x.2.pc = p :: pc := by
  match outs, h with
  | [(o1, sa), (o2, sb)], h =>
    simp only [forkGuard?] at h
    rcases hpa : sa.pc with _ | ⟨⟨l1, g1, m1⟩, ta⟩ <;> rw [hpa] at h
    · cases h
    rcases hpb : sb.pc with _ | ⟨⟨l2, g2, m2⟩, tb⟩ <;> rw [hpb] at h
    · cases h
    simp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have e1 := ptrFastEq_eq hc.1.1
      have e2 := ptrFastEq_eq hc.1.2
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, by rw [hpa, e1]⟩
      · exact ⟨_, by rw [hpb, e2]⟩
    · cases h

/-- What opening a join gives the outcomes: the counter stays; and either every outcome keeps
    the path's joins, or the step has two outcomes, each one entry in front of the path's path
    condition, and each has on top of the path's joins one record `J0` (with its side) at the
    path's node, its path condition's length and its counter. -/
private theorem openJoin_pts (sh : ProcBodyShape scfg C) (s : DState C σ) (e : Entry C σ)
    (outs : Outcomes C) :
    (openJoin sh s e outs).1.next = s.next ∧
      ((∀ side, (openJoin sh s e outs).2 side = e.joins) ∨
        ∃ J0 : Join, J0.node = e.node ∧ J0.basePcLen = e.st.pc.length ∧
          J0.baseNext = e.st.next ∧
          (∀ side, (openJoin sh s e outs).2 side = { J0 with side := side } :: e.joins) ∧
          outs.length = 2 ∧ ∀ x ∈ outs, ∃ p, x.2.pc = p :: e.st.pc) := by
  unfold openJoin
  dsimp only
  split
  · exact ⟨rfl, .inl fun _ => rfl⟩
  · split
    · rename_i g site hg _
      let J0 : Join := { fork := (e.joins.foldl (fun l j => l.modify j.fork
                                  (· + (outs.length - 1))) s.inBranches).size,
                         site := site, side := true, node := e.node, guard := g,
                         basePcLen := e.st.pc.length, baseChoices := e.st.choices.length,
                         baseNext := e.st.next }
      exact ⟨rfl, .inr ⟨J0, rfl, rfl, rfl, fun _ => rfl, forkGuard_length hg,
        forkGuard_pc hg⟩⟩
    · exact ⟨rfl, .inl fun _ => rfl⟩
    · exact ⟨rfl, .inl fun _ => rfl⟩

/-- For a path being placed (`JW`): every path still to run is at another node, and the nodes of
    its joins and of the placed path's are other nodes, in the tree. -/
private theorem jw_ne {s : DState C σ} {e : Entry C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} (hJ : JW s (e.item :: L) G) :
    (∀ x ∈ s.live, x.node ≠ e.node) ∧ (∀ x ∈ s.live, ∀ J ∈ x.joins, J.node ≠ e.node) ∧
      (∀ J ∈ e.joins, J.node ≠ e.node ∧ J.node < s.nodes.size) ∧
      nodeCont s.nodes e.node = none := by
  have hrun := hJ.running e.item (by simp [Entry.item])
  have hjn : ∀ js ∈ (s.items ++ e.item :: L).map (·.1) ++ G, ∀ J ∈ js, J.node ≠ e.node := by
    intro js hjs J hJm hJe
    have h1 := (hJ.jnodes js hjs J hJm).2.1
    rw [hJe, hrun.2.1] at h1
    cases h1
  have hmem : ∀ x ∈ s.live, x.joins ∈ (s.items ++ e.item :: L).map (·.1) ++ G := by
    intro x hx
    simp only [List.map_append, List.mem_append, List.map_map, DState.items]
    exact .inl (.inl (List.mem_map.2 ⟨x, hx, rfl⟩))
  refine ⟨fun x hx => ?_, fun x hx => hjn _ (hmem x hx), fun J hJm =>
    ⟨hjn e.joins (by simp [Entry.item]) J hJm,
      (hJ.jnodes e.joins (by simp [Entry.item]) J hJm).1⟩, hrun.2.2⟩
  have hnd := hJ.nodesNodup
  simp only [DState.items, List.map_append, List.map_map, List.map_cons] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩) e.node
    (List.mem_cons_self ..)

/-- A node kept up to status has a node with the same last point. -/
private theorem node_of_strip {a b : Array Node} {j : Nat} {n : Node}
    (h : b[j]?.map strip = a[j]?.map strip) (ha : a[j]? = some n) :
    ∃ m, b[j]? = some m ∧ m.lastSnap = n.lastSnap := by
  rw [ha] at h
  cases hb : b[j]? with
  | none => rw [hb] at h; cases h
  | some m => rw [hb] at h; exact ⟨m, rfl, (strip_eq (Option.some.inj h)).2.2.2.2⟩

/-- `PtOK` carries over a change of the tree that keeps every node but `k` up to status and
    every leaf but `k` a leaf, for a path at another node whose joins are at other nodes. -/
private theorem PtOK.of_place {a b : Array Node} {k N N' i : Nat} {st : PathState}
    {js : List Join} (hs : ∀ j < a.size, j ≠ k → b[j]?.map strip = a[j]?.map strip)
    (hl : ∀ j, j ≠ k → IsLeaf a j → IsLeaf b j) (hN : N ≤ N') (hi : i ≠ k)
    (hjs : ∀ J ∈ js, J.node ≠ k) (hp : PtOK a N i st js) : PtOK b N' i st js := by
  obtain ⟨⟨n, hn, hx⟩, hle, hd, hnx, hj, hpw⟩ := hp
  obtain ⟨m, hm, hml⟩ := node_of_strip (hs i (Array.getElem?_eq_some_iff.1 hn).1 hi) hn
  refine ⟨⟨m, hm, hml ▸ hx⟩, hl i hi hle, hd, Nat.le_trans hnx hN, fun J hJm => ?_, hpw⟩
  obtain ⟨nj, hnj, hjp⟩ := hj J hJm
  obtain ⟨mj, hmj, hmjl⟩ :=
    node_of_strip (hs J.node (Array.getElem?_eq_some_iff.1 hnj).1 (hjs J hJm)) hnj
  exact ⟨mj, hmj, hmjl ▸ hjp⟩

/-- **Advancing a path keeps the tree shaped**, for a path being placed (`JW`) that is `PtOK`,
    when the body's steps grow the path (`StepGrows`) and are `StepRels`; the tree keeps the
    starts of its nodes. -/
private theorem stepPath_ti {R : Run scfg C σ} (hgr : StepGrows R.sh) (hrel : StepRels R.sh)
    (s : DState C σ) (e : Entry C σ) (L : List (List Join × Nat)) (G : List (List Join))
    (hJ : JW s (e.item :: L) G) (hI : TreeInv s) (he : PtOK s.nodes s.next e.node e.st e.joins) :
    TreeInv (stepPath R s e) ∧ StartKept s.nodes (stepPath R s e).nodes := by
  have hend : ∀ status,
      TreeInv (endPath R s e status) ∧ StartKept s.nodes (endPath R s e status).nodes :=
    fun status =>
      let ⟨_, g⟩ := treeInv.endPath (treeInv_keeps R) s e status L G () hJ hI
      ⟨g.1, g.2.1.startKept⟩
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
      rename_i hne
      have hne' : outs ≠ [] := fun h => hne (by rw [h]; rfl)
      obtain ⟨hgrow, hone⟩ := hgr (b + 1) e.cfg e.st s.next
      rw [houts] at hgrow hone
      have hcg : ∀ x ∈ outs, CounterGrows scfg.pre (stepInput R.sh e.cfg e.st s.next) x.2 :=
        fun x hx => (hrel (b + 1) e.cfg (stepInput R.sh e.cfg e.st s.next)).1 _ x (houts ▸ hx)
      have hg : ∀ x ∈ outs, SegChain e.st.snap x.2.segment x.2.snap := fun x hx => by
        obtain ⟨new, h1, h2⟩ := hgrow x hx
        have : x.2.segment = new := by rw [h1]; exact List.append_nil _
        rw [this]; exact h2
      have hJ2 := jw_step R.sh (s := recordStep R s e outs) outs hne' hJ
      obtain ⟨hrn, hrx⟩ := recordStep_next R s e outs
      obtain ⟨hon, hoj⟩ := openJoin_pts R.sh (recordStep R s e outs) e outs
      obtain ⟨hn3, -, hl3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize openJoin R.sh (recordStep R s e outs) e outs = oj at hJ2 hon hoj hn3 hl3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hJ2 hon hoj hn3 hl3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hl3' : s3.live = s.live := hl3
      have hs3 : s.next ≤ s3.next := by rw [hon]; exact hrn
      obtain ⟨hne1, hne2, hne3, hnc⟩ := jw_ne hJ
      obtain ⟨⟨nd, hnd, hext⟩, hle, hdb, hnx, hjs, hpw⟩ := he
      have hndc : nd.cont = none := by
        simp only [nodeCont, hnd, Option.bind_some] at hnc; exact hnc
      obtain ⟨p1, p3, p4, p5, p6⟩ :=
        placeInTree_shape s.nodes e outs hI.1 hnd hndc hext hle hg hone
      have hst := placeInTree_start_lt s.nodes e outs
      have hcont := (placeInTree_content s.nodes e outs).2
      rw [hn3'] at hJ2 ⊢
      generalize placeInTree s.nodes e outs = pt at p1 p3 p4 p5 p6 hst hcont hJ2
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at p1 p3 p4 p5 p6 hst hcont hJ2 ⊢
      have hI3 : TreeInv { s3 with nodes } := by
        refine ⟨p1, fun x hx => ?_⟩
        have hx' : x ∈ s.live := hl3' ▸ hx
        exact PtOK.of_place p3 p4 hs3 (hne1 x hx') (hne2 x hx') (hI.2 x hx')
      -- A join open before the step keeps its fork node's point at each target of the step.
      have hold : ∀ t ∈ targets, ∀ J ∈ e.joins, ∃ nj, nodes[J.node]? = some nj ∧
          JoinPt J nj.lastSnap t.2.1 := by
        intro t ht J hJm
        have hto := hcont t ht
        obtain ⟨hcn, -, ndf, -, hcd, -, -, hcr⟩ := hcg _ hto
        simp only [stepInput] at hcn hcd hcr
        obtain ⟨nj, hnj, hjp⟩ := hjs J hJm
        obtain ⟨mj, hmj, hmjl⟩ :=
          node_of_strip (p3 J.node (hne3 J hJm).2 (hne3 J hJm).1) hnj
        refine ⟨mj, hmj, hmjl ▸ hjp.grow (SegChain.ext (hg _ hto)).1 hcd (fun d hd => ?_) ?_⟩
        · exact Nat.le_trans hjp.1 (Nat.le_trans hnx (hcr d hd).1)
        · exact Nat.le_trans hjp.1 (Nat.le_trans hnx hcn)
      have hT : ∀ t ∈ targets, PtOK nodes s3.next t.2.2.1 t.2.1 (mkJoin t.2.2.2) := by
        intro t ht
        have hto := hcont t ht
        obtain ⟨hcn, -, ndf, -, hcd, -, -, hcr⟩ := hcg _ hto
        simp only [stepInput] at hcn hcd hcr
        obtain ⟨n, hn, hx, hl⟩ := p5 t ht
        have hdefs : ∀ d ∈ t.2.1.defs, d.idx < t.2.1.next := by
          intro d hd
          rw [hcd] at hd
          rcases List.mem_append.1 hd with hd | hd
          · exact (hcr d hd).2.1
          · exact Nat.lt_of_lt_of_le (hdb d hd) (Nat.le_trans hnx hcn)
        refine ⟨⟨n, hn, hx⟩, hl, hdefs, by rw [hon]; exact hrx _ hto, ?_⟩
        rcases hoj with hA | ⟨J0, hJn, hJl, hJx, hmk, hlen2, hpcs⟩
        · rw [hA t.2.2.2]
          exact ⟨hold t ht, hpw⟩
        · rw [hmk t.2.2.2]
          refine ⟨fun J hJm => ?_, List.pairwise_cons.2 ⟨fun J hJm => ?_, hpw⟩⟩
          · rcases List.mem_cons.1 hJm with rfl | hJm
            · show ∃ nj, nodes[J0.node]? = some nj ∧ _
              obtain ⟨m, hm, hml⟩ := node_of_strip (p6 (by omega)) hnd
              rw [hJn]
              obtain ⟨x, hpx⟩ := hpcs _ hto
              exact ⟨m, hm, hml ▸ JoinPt.fork hext hdb hJl hJx hpx hcd
                (fun d hd => Nat.le_trans hnx (hcr d hd).1) (Nat.le_trans hnx hcn)⟩
            · exact hold t ht J hJm
          · obtain ⟨nj, -, hjp⟩ := hjs J hJm
            obtain ⟨hb1, ⟨A, x, P, hp, hl, -⟩, -⟩ := hjp
            refine ⟨?_, ?_⟩
            · show J.basePcLen < J0.basePcLen
              rw [hJl, hp, ← hl]; simp only [List.length_append, List.length_cons]; omega
            · show J.baseNext ≤ J0.baseNext
              rw [hJx]; exact hb1
      obtain ⟨_, g⟩ := treeInv.foldr (treeInv_keeps R) e b outs mkJoin s.nextRegion targets
        { s3 with nodes } L G () hJ2 hI3 (fun t ht _ _ => hT t ht)
      refine ⟨g.1, fun k n hk => ?_⟩
      have hstk := hst k (Array.getElem?_eq_some_iff.1 hk).1
      rw [hk] at hstk
      cases hm : nodes[k]? with
      | none => rw [hm] at hstk; cases hstk
      | some m =>
        rw [hm] at hstk
        obtain ⟨m', hm', -, h2, -⟩ := g.2.1.1 k m hm
        exact ⟨m', hm', h2.trans (Option.some.inj hstk)⟩

/-! ## The explorer's loop -/

/-- A tree whose root starts at the empty point: its root node, if any, starts there. -/
private theorem RootEmpty.root {nodes : Array Node} (h : RootEmpty nodes) :
    ∀ n, nodes[0]? = some n → n.startSnap = ([], []) := by
  obtain ⟨m, hm, hms⟩ := h
  intro n hn
  rw [hm] at hn
  cases hn
  exact hms

/-- Putting every waiting path back on the worklist keeps the tree and the counter, and each
    path still to run is one of the state's, or one with no joins. -/
private theorem releaseWaiting_facts (s : DState C σ) :
    (releaseWaiting s).nodes = s.nodes ∧ (releaseWaiting s).next = s.next ∧
      ∀ x ∈ (releaseWaiting s).live, x ∈ s.live ∨ ∃ y ∈ s.live, x = { y with joins := [] } := by
  have hfold : ∀ (l : List (Entry C σ)) (t : DState C σ),
      (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).work =
          l.reverse.map (fun p => { p with joins := [] }) ++ t.work ∧
        (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).waiting =
          t.waiting ∧
        (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).nodes =
          t.nodes ∧
        (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).next =
          t.next := by
    intro l
    induction l with
    | nil => intro t; simp
    | cons p l ih =>
      intro t
      rw [List.foldl_cons]
      obtain ⟨a, b, c, d⟩ := ih { t with work := { p with joins := [] } :: t.work }
      exact ⟨by rw [a]; simp, b, c, d⟩
  obtain ⟨h1, h2, h3, h4⟩ := hfold s.waiting.toList.flatten
    { s with waiting := s.waiting.map (fun _ => []), waitingCount := 0 }
  refine ⟨h3, h4, fun x hx => ?_⟩
  have hnil : ((s.waiting.map (fun _ => ([] : List (Entry C σ)))).toList).flatten = [] := by
    simp only [Array.toList_map]
    induction s.waiting.toList <;> simp_all
  simp only [releaseWaiting, DState.live] at hx
  rw [h1, h2] at hx
  simp only [hnil, List.append_nil, List.mem_append, List.mem_map, List.mem_reverse] at hx
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · exact .inr ⟨y, by simp [DState.live, hy], rfl⟩
  · exact .inl (by simp [DState.live, hx])

/-- With steps that grow the path and are `StepRels`, the explorer's loop keeps `TreeInv` to its
    end, where the tree is `TreeShaped` and keeps the starts of the nodes it started with. -/
private theorem go_ti {R : Run scfg C σ} (hcol : R.collect = true) (hgr : StepGrows R.sh)
    (hrel : StepRels R.sh) (fuel : Nat) (s : DState C σ) (hJ : JW s [] []) (hI : TreeInv s) :
    TreeShaped (exploreWith.go R.sh R finT fuel s).result.nodes ∧
      StartKept s.nodes (exploreWith.go R.sh R finT fuel s).result.nodes := by
  refine treeInv.go (Out := fun s r => TreeShaped r.nodes ∧ StartKept s.nodes r.nodes) hcol
    (fun _ _ hI => hI.2) (fun _ s e hJ hI he => ?_) (fun _ s hI => ?_)
    (fun _ _ _ hI => ⟨TreeShaped.strip (markUnfinished_strip _ _ _) hI.1,
      (PtsKept.of_strip (markUnfinished_strip _ _ _)).startKept⟩)
    (fun _ _ hI => ⟨hI.1, StartKept.refl _⟩)
    (fun _ _ _ _ _ h hr => ⟨hr.1, h.2.1.startKept.trans hr.2⟩) fuel s () hJ hI
  · obtain ⟨h1, h2⟩ := stepPath_ti hgr hrel s e [] [] hJ hI he
    exact ⟨(), h1, fun _ hr => ⟨hr.1, h2.trans hr.2⟩⟩
  · obtain ⟨hn, hx, hl⟩ := releaseWaiting_facts s
    refine ⟨⟨hn ▸ hI.1, fun x hm => ?_⟩, fun r hr => by rw [hn] at hr; exact hr⟩
    rw [hn, hx]
    rcases hl x hm with h | ⟨y, hy, rfl⟩
    · exact hI.2 x h
    · exact (hI.2 y hy).sublist (List.nil_sublist _)

/-- **Under any merge policy, the explorer's tree is shaped and starts at the empty point** for a
    body whose steps grow the path (`StepGrows`) and are `StepRels`: from a start with no open
    joins and definitions below its counter, the run's tree is `TreeShaped` and its root starts
    at the empty point. -/
private theorem exploreWith_treeShaped {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {pol : MergePolicy} {proc : String}
    (hgr : StepGrows sh) (hrel : StepRels sh) (hj : start.joins = [])
    (hd : ∀ d ∈ start.st.defs, d.idx < start.st.next) :
    TreeShaped (exploreWith sh maxSteps start cl pol proc).result.nodes ∧
      RootEmpty (exploreWith sh maxSteps start cl pol proc).result.nodes := by
  have hroot : ∀ (k : Nat) (n : Node),
      (#[{ parent := none, cond := none }] : Array Node)[k]? = some n →
      k = 0 ∧ n = { parent := none, cond := none } := by
    intro k n hk
    cases k with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | succ k => simp at hk
  have hm := go_ti (R := { sh, cl, pol, proc }) rfl hgr hrel maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    (jw_start start hj)
    ⟨⟨fun k n hk => (by
        obtain ⟨-, rfl⟩ := hroot k n hk
        simp [Node.startSnap]),
      fun k n p hk hp => (by obtain ⟨-, rfl⟩ := hroot k n hk; cases hp),
      fun k n c hk hc => (by obtain ⟨-, rfl⟩ := hroot k n hk; cases hc),
      fun k n hk _ => Or.inl (hroot k n hk).1⟩,
     fun x hx => by
       simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons,
         List.not_mem_nil, or_false] at hx
       subst hx
       refine ⟨⟨{ parent := none, cond := none }, rfl, List.nil_suffix, List.nil_suffix⟩,
         fun k' n hk' hp => ?_, hd, Nat.le_refl _, by simp [hj], by simp [hj]⟩
       obtain ⟨-, rfl⟩ := hroot k' n hk'
       cases hp⟩
  unfold exploreWith
  obtain ⟨m, hm0, hms⟩ := hm.2 0 { parent := none, cond := none } rfl
  exact ⟨hm.1, m, hm0, hms⟩

end

end Core.SymExec
