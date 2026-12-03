/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage

/-! # A complete `per-path` run ends every path as finished or infeasible

Under the merge policy that never merges, the explorer keeps its tree consistent with its paths:
each path still to run is at its own node, and each ended path is at a node whose status is the
ended path's (`DState.Nodes`). So when the run is complete (`Result.completeness`), every ended
path finished or is infeasible (`exploreWith_ended_finished`), which is the hypothesis of
`exploreWith_covers` (`exploreWith_covers_complete`). Each kind of body has allowed ended
configurations (`structuredShape_endsAllowed`, `cfgShape_endsAllowed`). A procedure's run is
`exploreWith` from the procedure's start (`structuredProcStart`, `cfgProcStart`,
`procStartState`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

variable {scfg : ExploreCfg} {C σ : Type}

/-! ## List facts -/

/-- Extending the `i`-th list of `l` (in bounds) by `e` adds `e` to its flattening. -/
private theorem perm_flatten_modify_append {α : Type} {l : List (List α)} {i : Nat} {e : α}
    (hi : i < l.length) : (l.modify i (· ++ [e])).flatten.Perm (e :: l.flatten) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, List.flatten_cons, List.append_assoc, List.cons_append]
      exact (List.perm_middle).trans (List.Perm.refl _)
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.modify_succ_cons, List.flatten_cons]
      exact ((List.Perm.append_left a (ih hi)).trans List.perm_middle)

/-- Replacing the `i`-th list of `l` by `[]` takes that list out of its flattening. -/
private theorem perm_flatten_set_nil {α : Type} (l : List (List α)) (i : Nat) :
    l.flatten.Perm ((l.set i []).flatten ++ l[i]?.getD []) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simpa using List.perm_append_comm
    | succ i =>
      simp only [List.flatten_cons, List.set_cons_succ, List.getElem?_cons_succ,
        List.append_assoc]
      exact List.Perm.append_left a (ih i)

/-! ## Placing paths keeps the tree -/

/-- The nodes of the paths still to run. -/
private def DState.liveNodes (s : DState C σ) : List Nat := s.live.map (·.node)

/-- What placing a path does, seen through `f`: the tree and the ended paths stay, and the
    images under `f` of the paths still to run gain the placed path's image. -/
private def PlaceLive {α : Type} (f : Entry C σ → α) (g : DState C σ → Entry C σ → DState C σ) :
    Prop :=
  ∀ s e, s.WF → (∀ j ∈ e.joins, j.fork < s.waiting.size) →
    (g s e).nodes = s.nodes ∧ (g s e).ended = s.ended ∧
      ((g s e).live.map f).Perm (f e :: s.live.map f)

/-- Adding a path to the worklist adds its image under `f`. -/
private theorem live_push_work {α : Type} (f : Entry C σ → α) (s : DState C σ) (e : Entry C σ) :
    ({ s with work := e :: s.work } : DState C σ).live.map f = f e :: s.live.map f := by
  simp [DState.live]

/-- Folding a placement over `ps` adds the images under `f` of `ps`. -/
private theorem foldl_live {α : Type} (f : Entry C σ → α)
    {g : DState C σ → Entry C σ → DState C σ} (hok : PlaceOK g) (ht : PlaceLive f g) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ), s.WF →
    (∀ p ∈ ps, ∀ j ∈ p.joins, j.fork < s.waiting.size) →
    (ps.foldl g s).nodes = s.nodes ∧ (ps.foldl g s).ended = s.ended ∧
      ((ps.foldl g s).live.map f).Perm (ps.map f ++ s.live.map f)
  | [], s, _, _ => ⟨rfl, rfl, by simp⟩
  | p :: ps, s, hs, hps => by
    obtain ⟨_, _, hw, hz⟩ := hok s p hs (hps p (by simp))
    obtain ⟨hn, he, hl⟩ := ht s p hs (hps p (by simp))
    obtain ⟨hn', he', hl'⟩ := foldl_live f hok ht ps (g s p) hw
      (fun q hq j hj => hz ▸ hps q (by simp [hq]) j hj)
    simp only [List.foldl_cons]
    refine ⟨hn'.trans hn, he'.trans he, hl'.trans ?_⟩
    simp only [List.map_cons, List.cons_append]
    exact (List.Perm.append_left _ hl).trans List.perm_middle

/-- Adding a path to the worklist with its joins replaced by `J` adds its image under `f`, if
    `f` ignores the joins. -/
private theorem placeLive_push_work {α : Type} (f : Entry C σ → α)
    (hf : ∀ (p : Entry C σ) js, f { p with joins := js } = f p) (J : Entry C σ → List Join) :
    PlaceLive f (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := J p } :: s.work }) :=
  fun s e _ _ => ⟨rfl, rfl, by rw [live_push_work, hf]⟩

/-- A placement of each path with its innermost join dropped adds its image under `f` if the
    placement does and `f` ignores the joins. -/
private theorem placeLive_drop {α : Type} (f : Entry C σ → α)
    (hf : ∀ (p : Entry C σ) js, f { p with joins := js } = f p)
    {g : DState C σ → Entry C σ → DState C σ} (hg : PlaceLive f g) :
    PlaceLive f (fun s p => g s { p with joins := p.joins.drop 1 }) :=
  fun s e hs he => hf e _ ▸ hg s { e with joins := e.joins.drop 1 } hs
    fun j hj => he j (List.mem_of_mem_drop hj)

/-- Under the policy that never merges, letting the paths waiting at fork `f` continue keeps
    the tree, the ended paths and the images under `p` of the paths still to run, given that
    placing with fuel below `n` does and `p` ignores the joins. -/
private theorem joinBranchesF_live {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    {α : Type} (p : Entry C σ → α) (hp : ∀ (x : Entry C σ) js, p { x with joins := js } = p x)
    (n : Nat) (hplace : ∀ m < n, PlaceLive p (placeF R m)) (s : DState C σ) (f : Nat)
    (hs : s.WF) :
    (joinBranchesF R n s f).nodes = s.nodes ∧ (joinBranchesF R n s f).ended = s.ended ∧
      ((joinBranchesF R n s f).live.map p).Perm (s.live.map p) := by
  rw [joinBranchesF]
  dsimp only
  split
  · exact ⟨rfl, rfl, .refl _⟩
  · obtain ⟨_, hw1, hz1, _⟩ := clear_facts s f
      (s.waitingCount - (s.waiting[f]?.getD []).length) hs
    have hperm : (s.live.map p).Perm ((s.waiting[f]?.getD []).map p ++
        (clearFork s f (s.waitingCount - (s.waiting[f]?.getD []).length)).live.map p) := by
      simp only [DState.live, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
        List.map_append]
      have hperm := (perm_flatten_set_nil s.waiting.toList f).map p
      simp only [List.map_append, Array.getElem?_toList] at hperm
      refine (List.Perm.append_left _ hperm).trans ?_
      classical
      exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
    have hrel : ∀ {g : DState C σ → Entry C σ → DState C σ}, PlaceOK g → PlaceLive p g →
        ∀ qs, qs = s.waiting[f]?.getD [] →
        let s1 := clearFork s f (s.waitingCount - (s.waiting[f]?.getD []).length)
        (qs.foldl g s1).nodes = s.nodes ∧ (qs.foldl g s1).ended = s.ended ∧
          ((qs.foldl g s1).live.map p).Perm (s.live.map p) := by
      intro g hok ht qs hqs s1
      obtain ⟨hn, he, hl⟩ := foldl_live p hok ht qs s1 hw1
        (fun x hx j hj => hz1 ▸ hs.2 x (mem_live_of_waiting (hqs ▸ hx)) j hj)
      exact ⟨hn, he, hl.trans (hqs ▸ hperm.symm)⟩
    match n with
    | 0 => exact hrel placeOK_push_work (placeLive_push_work p hp _) _ rfl
    | n + 1 =>
      have hok := placeOK_drop (placeF_ok hpol n)
      have ht := placeLive_drop p hp (hplace n (Nat.lt_succ_self n))
      dsimp only
      split
      · split
        · split
          · exact hrel hok ht _ rfl
          · simp only [hpol, MergePolicy.never, Bool.not_false, ↓reduceIte]
            exact hrel hok ht _ rfl
        · exact hrel hok ht _ rfl
      · exact hrel hok ht _ rfl

/-- Under the policy that never merges, placing a path keeps the tree and the ended paths and
    adds its image under `f` to those of the paths still to run, if `f` ignores the joins. -/
private theorem placeF_live {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    {α : Type} (f : Entry C σ → α) (hf : ∀ (p : Entry C σ) js, f { p with joins := js } = f p) :
    ∀ n, PlaceLive f (placeF R n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s e hs he
  unfold placeF
  split
  · exact ⟨rfl, rfl, by rw [live_push_work]⟩
  · exact ⟨rfl, rfl, by rw [live_push_work]⟩
  · rename_i j js m hj
    have hjf : j.fork < s.waiting.size := he j (by simp [hj])
    have hjs : ∀ j' ∈ js, j'.fork < s.waiting.size := fun j' h => he j' (by simp [hj, h])
    have hjoin := joinBranchesF_live hpol f hf (m + 1) (fun k hk => ih k hk)
    split
    · obtain ⟨_, _, hw1, _⟩ := wait_facts s e j.fork (s.waitingCount + 1) hs hjf he
      obtain ⟨hn2, he2, hl2⟩ := hjoin _ j.fork hw1
      refine ⟨hn2, he2, hl2.trans ?_⟩
      simp only [DState.live, Array.toList_modify, List.map_append]
      have hperm := (perm_flatten_modify_append (e := e) (i := j.fork)
        (l := s.waiting.toList) (by simpa using hjf)).map f
      simp only [List.map_cons] at hperm
      exact (List.Perm.append_left _ hperm).trans List.perm_middle
    · split
      · let s1 : DState C σ := { s with inBranches := s.inBranches.modify j.fork (· - 1) }
        have hw1 : s1.WF := ⟨by simp [s1, hs.1], hs.2⟩
        obtain ⟨_, hw2, hz2⟩ := joinBranchesF_kept hpol (m + 1) (fun k _ => placeF_ok hpol k)
          s1 j.fork hw1
        obtain ⟨hn2, he2, hl2⟩ := hjoin s1 j.fork hw1
        obtain ⟨hn3, he3, hl3⟩ := ih m (by omega) _ { e with joins := js } hw2
          (fun j' h => hz2 ▸ hjs j' h)
        refine ⟨hn3.trans hn2, he3.trans he2, hl3.trans ?_⟩
        rw [hf]
        exact List.Perm.cons _ hl2
      · exact ⟨rfl, rfl, by rw [live_push_work]⟩

/-- Under the policy that never merges, decrementing a fork's count and letting its waiting
    paths continue, for each join of a list, keeps the tree, the ended paths and the images
    under `f` of the paths still to run, if `f` ignores the joins. -/
private theorem foldl_join_live {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    {α : Type} (f : Entry C σ → α) (hf : ∀ (p : Entry C σ) js, f { p with joins := js } = f p)
    (m : Nat) :
    ∀ (js : List Join) (s : DState C σ), s.WF →
    (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s).nodes = s.nodes ∧
      (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s).ended = s.ended ∧
      ((js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s).live.map f).Perm
        (s.live.map f)
  | [], s, _ => ⟨rfl, rfl, .refl _⟩
  | j :: js, s, hs => by
    simp only [List.foldl_cons]
    have hw0 := wf_modify_inBranches hs j.fork (· - 1)
    obtain ⟨_, hw1, _⟩ := joinBranchesF_kept hpol m (fun k _ => placeF_ok hpol k) _ j.fork hw0
    obtain ⟨hn1, he1, hl1⟩ := joinBranchesF_live hpol f hf m (fun k _ => placeF_live hpol f hf k)
      _ j.fork hw0
    obtain ⟨hn2, he2, hl2⟩ := foldl_join_live hpol f hf m js _ hw1
    exact ⟨hn2.trans hn1, he2.trans he1, hl2.trans hl1⟩

/-- Putting every waiting path back on the worklist keeps the tree, the ended paths and the
    images under `f` of the paths still to run, if `f` ignores the joins. -/
private theorem releaseWaiting_live {α : Type} (f : Entry C σ → α)
    (hf : ∀ (p : Entry C σ) js, f { p with joins := js } = f p) (s : DState C σ) (hs : s.WF) :
    (releaseWaiting s).nodes = s.nodes ∧ (releaseWaiting s).ended = s.ended ∧
      ((releaseWaiting s).live.map f).Perm (s.live.map f) := by
  have hnil : ∀ l : List (List (Entry C σ)),
      (l.map fun _ => ([] : List (Entry C σ))).flatten = [] := by
    intro l; induction l <;> simp_all
  let b0 : DState C σ := { s with waiting := s.waiting.map (fun _ => []), waitingCount := 0 }
  have hlive0 : b0.live.map f = s.work.map f := by
    simp [b0, DState.live, hnil]
  have hw0 : b0.WF := by
    refine ⟨by simp [b0, hs.1], fun x hx j hj => ?_⟩
    have hx' : x ∈ s.work := by simpa [b0, DState.live, hnil] using hx
    have := hs.2 x (by simp [DState.live, hx']) j hj
    simpa [b0] using this
  have hok : PlaceOK (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := [] } :: s.work }) := by
    intro t p ht _
    obtain ⟨hk, y, hy, hpy⟩ := kept_push_work t { p with joins := [] }
    exact ⟨hk, ⟨y, hy, hpy⟩, wf_push_work ht (by simp), rfl⟩
  obtain ⟨hn, he, hl⟩ := foldl_live f hok (placeLive_push_work f hf fun _ => [])
    s.waiting.toList.flatten b0 hw0
    (fun p hp j hj => by
      have := hs.2 p (by simp only [DState.live, List.mem_append]; exact Or.inr hp) j hj
      simpa [b0] using this)
  unfold releaseWaiting
  refine ⟨hn, he, hl.trans ?_⟩
  rw [hlive0]
  simp only [DState.live, List.map_append]
  exact List.perm_append_comm

/-- Opening a join keeps the tree, the ended paths and the paths still to run. -/
private theorem openJoin_tree (sh : ProcBodyShape scfg C) (s : DState C σ) (e : Entry C σ)
    (outs : Outcomes C) :
    (openJoin sh s e outs).1.nodes = s.nodes ∧ (openJoin sh s e outs).1.ended = s.ended ∧
      (openJoin sh s e outs).1.live = s.live := by
  unfold openJoin
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · refine ⟨rfl, rfl, ?_⟩
      simp [DState.live]
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

/-! ## The tree's statuses -/

/-- The status of node `i` of `nodes` (`running` past the end). -/
private def nodeStatus (nodes : Array Node) (i : Nat) : NodeStatus :=
  (nodes[i]?.map (·.status)).getD .running

/-- Setting node `i`'s status sets only that node's, and keeps the array's size. -/
private theorem nodeStatus_setStatus (nodes : Array Node) (i j : Nat) (st : NodeStatus)
    (hi : i < nodes.size) :
    nodeStatus (setStatus nodes i st) j = if i = j then st else nodeStatus nodes j := by
  unfold nodeStatus setStatus
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; simp [Array.getElem?_eq_getElem hi]
  · rfl

/-- Setting a node's status keeps the array's size. -/
private theorem size_setStatus (nodes : Array Node) (i : Nat) (st : NodeStatus) :
    (setStatus nodes i st).size = nodes.size := by
  simp [setStatus]

/-- Adding obligations to a node keeps every node's status and the array's size. -/
private theorem nodeStatus_addObls (nodes : Array Node) (i j : Nat) (os : List Obl) :
    nodeStatus (addObls nodes i os) j = nodeStatus nodes j := by
  unfold nodeStatus addObls
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; cases nodes[i]? <;> rfl
  · rfl

/-- Adding obligations to a node keeps the array's size. -/
private theorem size_addObls (nodes : Array Node) (i : Nat) (os : List Obl) :
    (addObls nodes i os).size = nodes.size := by
  simp [addObls]

/-- Pushing a node keeps the status of every node before it. -/
private theorem nodeStatus_push (nodes : Array Node) (n : Node) (j : Nat) (hj : j < nodes.size) :
    nodeStatus (nodes.push n) j = nodeStatus nodes j := by
  unfold nodeStatus
  have hne : j ≠ nodes.size := by omega
  simp only [Array.getElem?_push, hne, ↓reduceIte]

/-- The statuses a path ends with under `per-path`: `finished`, `infeasible`, or one that leaves
    part of the procedure unanalyzed (`NodeStatus.incompleteReason?`). -/
private def EndedOK (status : NodeStatus) : Prop :=
  status = .finished ∨ (∃ l, status = .infeasible l) ∨ status.incompleteReason?.isSome

/-- What the explorer keeps of its tree under `per-path`: the paths still to run are at
    distinct nodes of the tree; every ended path is at a node of the tree whose status is the
    ended path's status, and no path still to run is at it; and every ended path's status is
    `EndedOK`. -/
private def DState.Nodes (s : DState C σ) : Prop :=
  s.liveNodes.Nodup ∧ (∀ i ∈ s.liveNodes, i < s.nodes.size) ∧
    (∀ en ∈ s.ended, en.node < s.nodes.size ∧ nodeStatus s.nodes en.node = en.status ∧
      en.node ∉ s.liveNodes ∧ EndedOK en.status)

/-- `Nodes` carries over to a state with the same tree and ended paths whose paths still to run
    are at the same nodes. -/
private theorem Nodes.of_perm {u u' : DState C σ} (h : u.Nodes) (hn : u'.nodes = u.nodes)
    (he : u'.ended = u.ended) (hl : u'.liveNodes.Perm u.liveNodes) : u'.Nodes := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hl.nodup_iff.2 h1, fun i hi => hn ▸ h2 i (hl.mem_iff.1 hi), fun en hen => ?_⟩
  obtain ⟨a, b, c, d⟩ := h3 en (he ▸ hen)
  exact ⟨hn ▸ a, hn ▸ b, fun hm => c (hl.mem_iff.1 hm), d⟩

/-- A state that records the end of path `e` with `status` over `s` (its node's status set, the
    ended path added, the paths still to run unchanged) keeps `Nodes`, if no other path is at
    `e`'s node and its status is `EndedOK`. -/
private theorem nodes_record_end (s s1 : DState C σ) (e : Entry C σ) (status : NodeStatus)
    (rec : Ended σ) (hN : s.Nodes) (hlt : e.node < s.nodes.size) (hnl : e.node ∉ s.liveNodes)
    (hne : ∀ en ∈ s.ended, en.node ≠ e.node)
    (hst : EndedOK status)
    (hn1 : s1.nodes = setStatus s.nodes e.node status) (he1 : s1.ended = s.ended.push rec)
    (hl1 : s1.liveNodes = s.liveNodes) (hrn : rec.node = e.node) (hrs : rec.status = status) :
    s1.Nodes := by
  have hz1 : s1.nodes.size = s.nodes.size := by rw [hn1]; exact size_setStatus _ _ _
  obtain ⟨h1, h2, h3⟩ := hN
  refine ⟨hl1 ▸ h1, fun i hi => hz1 ▸ h2 i (hl1 ▸ hi), fun en hen => ?_⟩
  rw [he1] at hen
  rw [hl1, hn1]
  rcases Array.mem_push.1 hen with hen | rfl
  · obtain ⟨a, b, c, d⟩ := h3 en hen
    refine ⟨by rw [size_setStatus]; exact a, ?_, c, d⟩
    rw [nodeStatus_setStatus _ _ _ _ hlt]
    split
    · rename_i h; exact absurd h.symm (hne en hen)
    · exact b
  · refine ⟨by rw [hrn, size_setStatus]; exact hlt, ?_, hrn ▸ hnl, hrs ▸ hst⟩
    rw [nodeStatus_setStatus _ _ _ _ hlt, hrn, hrs]
    simp

/-- What ending a path keeps, relative to the state `s` before it: `Nodes`, the tree's size, and
    the nodes of the paths still to run. -/
private def EndKeeps (s u : DState C σ) : Prop :=
  u.Nodes ∧ u.nodes.size = s.nodes.size ∧ u.liveNodes.Perm s.liveNodes

/-- Under the policy that never merges, letting the waiting paths of each join continue after a
    state `s1` that keeps `Nodes` over `s` keeps them. -/
private theorem foldl_join_nodes {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (m : Nat) (js : List Join) (s s1 : DState C σ) (hw : s1.WF) (hN : s1.Nodes)
    (hz : s1.nodes.size = s.nodes.size) (hl : s1.liveNodes = s.liveNodes) :
    EndKeeps s (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s1) := by
  obtain ⟨hn, he, hl'⟩ := foldl_join_live hpol (·.node) (fun _ _ => rfl) m js s1 hw
  exact ⟨Nodes.of_perm hN hn he hl', (congrArg Array.size hn).trans hz, hl ▸ hl'⟩

/-- Under the policy that never merges, ending a path at a node of the tree that no other path
    is at keeps `Nodes`, the tree's size and the nodes of the paths still to run, if its status
    is `EndedOK`. -/
private theorem endPath_nodes {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF)
    (hN : s.Nodes)
    (hlt : e.node < s.nodes.size) (hnl : e.node ∉ s.liveNodes)
    (hne : ∀ en ∈ s.ended, en.node ≠ e.node)
    (hst : EndedOK status) :
    EndKeeps s (endPath R s e status) := by
  unfold endPath
  dsimp only
  simp only [hcol, ↓reduceIte]
  apply foldl_join_nodes hpol _ _ s
  · exact hs
  · exact nodes_record_end s _ e status _ hN hlt hnl hne hst rfl rfl rfl rfl rfl
  · exact size_setStatus _ _ _
  · rfl

/-! ## A step keeps the tree -/

/-- Node `i` of `u`'s tree is in the tree, and no path still to run or ended path is at it. -/
private def Fresh (u : DState C σ) (i : Nat) : Prop :=
  i < u.nodes.size ∧ i ∉ u.liveNodes ∧ ∀ en ∈ u.ended, en.node ≠ i

/-- What `placeInTree` does to the tree: it keeps the status of every node other than the
    forking one, and the outcomes' nodes are distinct and each is the forking node or a new
    one. -/
private theorem placeInTree_tree (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (he : e.node < nodes.size) :
    nodes.size ≤ (placeInTree nodes e outs).1.size ∧
      (∀ j < nodes.size, j ≠ e.node →
        nodeStatus (placeInTree nodes e outs).1 j = nodeStatus nodes j) ∧
      ((placeInTree nodes e outs).2.map (·.2.2.1)).Nodup ∧
      ∀ t ∈ (placeInTree nodes e outs).2, t.2.2.1 < (placeInTree nodes e outs).1.size ∧
        (t.2.2.1 = e.node ∨ nodes.size ≤ t.2.2.1) := by
  -- The fold over the indexed outcomes pushes one node per outcome and records it.
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      nodes.size ≤ ns.size →
      (∀ j < nodes.size, nodeStatus ns j = nodeStatus (setStatus nodes e.node .forked) j) →
      (ts.map (·.2.2.1)).Nodup → (∀ t ∈ ts, nodes.size ≤ t.2.2.1 ∧ t.2.2.1 < ns.size) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      nodes.size ≤ r.1.size ∧
        (∀ j < nodes.size, nodeStatus r.1 j = nodeStatus (setStatus nodes e.node .forked) j) ∧
        (r.2.map (·.2.2.1)).Nodup ∧ ∀ t ∈ r.2, nodes.size ≤ t.2.2.1 ∧ t.2.2.1 < r.1.size := by
    intro l
    induction l with
    | nil => intro ns ts h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    | cons x l ih =>
      intro ns ts h1 h2 h3 h4
      simp only [List.foldl_cons]
      apply ih
      · simp only [size_addObls, Array.size_push]; omega
      · intro j hj
        rw [nodeStatus_addObls, nodeStatus_push _ _ _ (by omega)]
        exact h2 j hj
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨h3, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        have := (h4 t ht).2
        omega
      · intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        simp only [size_addObls, Array.size_push]
        rcases ht with ht | rfl
        · have := h4 t ht; omega
        · exact ⟨h1, Nat.lt_succ_self _⟩
  unfold placeInTree
  split
  · refine ⟨by simp [size_addObls], fun j _ _ => nodeStatus_addObls _ _ _ _, by simp, ?_⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨by simpa [size_addObls] using he, Or.inl rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hfold outs.zipIdx (setStatus nodes e.node .forked) []
      (by simp [size_setStatus]) (fun _ _ => rfl) (by simp) (by simp)
    refine ⟨h1, fun j hj hne => ?_, h3, fun t ht => ⟨(h4 t ht).2, Or.inr (h4 t ht).1⟩⟩
    rw [h2 j hj, nodeStatus_setStatus _ _ _ _ he]
    split
    · rename_i h; exact absurd h.symm hne
    · rfl

/-- Under the policy that never merges, the ended paths after letting the waiting paths of each
    join continue are those before. -/
private theorem foldl_join_ended {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (m : Nat) (js : List Join) (s1 : DState C σ) (P : Ended σ → Prop) (hw : s1.WF)
    (h : ∀ en ∈ s1.ended, P en) :
    ∀ en ∈ (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s1).ended, P en := by
  obtain ⟨_, he, _⟩ := foldl_join_live hpol (·.node) (fun _ _ => rfl) m js s1 hw
  intro en hen
  exact h en (he ▸ hen)

/-- Under the policy that never merges, an ended path after ending `e` is an earlier one or is
    at `e`'s node. -/
private theorem endPath_ended {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF) :
    ∀ en ∈ (endPath R s e status).ended, en ∈ s.ended ∨ en.node = e.node := by
  unfold endPath
  dsimp only
  simp only [hcol, ↓reduceIte]
  refine foldl_join_ended hpol _ _ _ (fun en => en ∈ s.ended ∨ en.node = e.node) hs ?_
  intro en hen
  rcases Array.mem_push.1 hen with h | rfl
  · exact Or.inl h
  · exact Or.inr rfl

/-- An allowed status of an ended configuration (`EndsAllowed`) is `EndedOK`. -/
private theorem endedOK_of_allowed {status : NodeStatus}
    (h : status = .finished ∨ status.incompleteReason?.isSome) : EndedOK status :=
  h.elim Or.inl (fun h => Or.inr (Or.inr h))

/-- Ending a path at node `i` that is `Fresh` in `s`, with an `EndedOK` status, keeps `Nodes` and
    the tree's size, and every other fresh node stays fresh. -/
private theorem endPath_fresh {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (status : NodeStatus)
    (hs : s.WF) (hN : s.Nodes) (hi : Fresh s e.node) (hst : EndedOK status) :
    (endPath R s e status).Nodes ∧ (endPath R s e status).nodes.size = s.nodes.size ∧
      ∀ k, Fresh s k → k ≠ e.node → Fresh (endPath R s e status) k := by
  obtain ⟨hlt, hnl, hne⟩ := hi
  obtain ⟨h1, h2, h3⟩ := endPath_nodes hpol hcol s e status hs hN hlt hnl hne hst
  refine ⟨h1, h2, fun k ⟨a, b', c⟩ hki => ⟨h2 ▸ a, fun hm => b' (h3.mem_iff.1 hm), ?_⟩⟩
  intro en hen hk
  rcases endPath_ended hpol hcol s _ status hs en hen with h | h
  · exact c en h hk
  · exact hki (hk ▸ h)

/-- Under the policy that never merges, placing an outcome at a fresh node keeps `Nodes` and the
    tree's size, and every other fresh node stays fresh. -/
private theorem placeOutcome_nodes {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ)
    (e : Entry C σ) (b : Nat)
    (joins : List Join) (o : Out C) (st : PathState) (i : Nat) (client : σ)
    (regions : List OpenRegion) (hs : s.WF) (hN : s.Nodes)
    (hj : ∀ j ∈ joins, j.fork < s.waiting.size) (hi : Fresh s i) :
    (placeOutcome R s e b joins o st i client regions).Nodes ∧
      (placeOutcome R s e b joins o st i client regions).nodes.size = s.nodes.size ∧
      ∀ k, Fresh s k → k ≠ i → Fresh (placeOutcome R s e b joins o st i client regions) k := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · rename_i status hinf
      exact endPath_fresh hpol hcol s _ status hs hN hi
        (Or.inr (Or.inl (infeasibleStatus_infeasible hinf)))
    obtain ⟨hlt, hnl, hne⟩ := hi
    obtain ⟨hn, he, hl⟩ := placeF_live hpol (·.node) (fun _ _ => rfl) _ s
      { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
        regions } hs hj
    obtain ⟨h1, h2, h3⟩ := hN
    refine ⟨⟨hl.nodup_iff.2 (List.nodup_cons.2 ⟨hnl, h1⟩), fun k hk => ?_, fun en hen => ?_⟩,
      congrArg Array.size hn, fun k ⟨a, b', c⟩ hki => ⟨hn ▸ a, ?_, fun en hen => c en (he ▸ hen)⟩⟩
    · rcases List.mem_cons.1 (hl.mem_iff.1 hk) with rfl | hk
      · exact hn ▸ hlt
      · exact hn ▸ h2 k hk
    · obtain ⟨a, b', c, d⟩ := h3 en (he ▸ hen)
      refine ⟨hn ▸ a, hn ▸ b', fun hm => ?_, d⟩
      rcases List.mem_cons.1 (hl.mem_iff.1 hm) with h | h
      · exact hne en (he ▸ hen) h
      · exact c h
    · intro hm
      rcases List.mem_cons.1 (hl.mem_iff.1 hm) with h | h
      · exact hki h
      · exact b' h
  | stop r =>
    exact endPath_fresh hpol hcol s
      { e with st := { st with segment := [] }, node := i, joins, client, regions } (.stopped r)
      hs hN hi (Or.inr (Or.inr rfl))

/-- Under the policy that never merges, placing a target of a
    step at a fresh node keeps `Nodes` and the tree's size, and every other fresh node stays
    fresh. -/
private theorem placeTarget_nodes {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) (hw : u.WF) (hz : u.waiting.size = N)
    (hN : u.Nodes) (hi : Fresh u t.2.2.1) :
    (placeTarget R e b outs mkJoin rid t u).Nodes ∧
      (placeTarget R e b outs mkJoin rid t u).nodes.size = u.nodes.size ∧
      ∀ k, Fresh u k → k ≠ t.2.2.1 → Fresh (placeTarget R e b outs mkJoin rid t u) k := by
  obtain ⟨o, st, i, side⟩ := t
  have key := fun X client regions => placeOutcome_nodes hpol hcol { u with obls := X } e b
    (mkJoin side) o st i client regions hw hN (fun j h => hz ▸ hj side j h) hi
  unfold placeTarget
  dsimp only
  simp only [hcol, ↓reduceIte]
  split
  · exact key _ _ _
  · exact key _ _ _

/-- Under the policy that never merges, placing the targets of
    a step at distinct fresh nodes keeps `Nodes` and the tree's size, and every other fresh node
    stays fresh. -/
private theorem foldr_nodes {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), u.WF →
    u.waiting.size = N → u.Nodes → (T.map (·.2.2.1)).Nodup → (∀ t ∈ T, Fresh u t.2.2.1) →
    (T.foldr (placeTarget R e b outs mkJoin rid) u).Nodes ∧
      (T.foldr (placeTarget R e b outs mkJoin rid) u).nodes.size = u.nodes.size ∧
      ∀ k, Fresh u k → k ∉ T.map (·.2.2.1) →
        Fresh (T.foldr (placeTarget R e b outs mkJoin rid) u) k
  | [], u, _, _, hN, _, _ => ⟨hN, rfl, fun _ h _ => h⟩
  | t :: T, u, hw, hz, hN, hnd, hfr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hN', hz', hfr'⟩ := foldr_nodes hpol hcol e b outs mkJoin rid N hj T u hw hz hN
      hnd.2
      (fun t' ht' => hfr t' (by simp [ht']))
    obtain ⟨_, hw', hzw', _⟩ := foldr_kept (E := fun _ _ => True) (N := N)
      (fun _ _ _ _ _ => trivial) T
      (fun t' _ u' hu hzu =>
        let h := placeTarget_ok hpol hcol e b outs mkJoin rid N hj t' u' hu hzu
        ⟨h.1, h.2.1, h.2.2.1, trivial⟩) u hw hz
    have ht : Fresh (T.foldr (placeTarget R e b outs mkJoin rid) u) t.2.2.1 :=
      hfr' _ (hfr t (by simp)) hnd.1
    obtain ⟨h1, h2, h3⟩ := placeTarget_nodes hpol hcol e b outs mkJoin rid N hj t _ hw' hzw'
      hN'
      ht
    simp only [List.foldr_cons]
    refine ⟨h1, h2.trans hz', fun k hk hkn => h3 k (hfr' k hk fun h => hkn (by simp [h])) ?_⟩
    intro h; exact hkn (by simp [h])

/-- The statuses a body's ended configurations give are `finished` or leave part of the
    procedure unanalyzed. -/
def EndsAllowed (sh : ProcBodyShape scfg C) : Prop :=
  ∀ c st, sh.ended c = some st → st = .finished ∨ st.incompleteReason?.isSome

/-- Under the policy that never merges, advancing a path at a
    fresh node keeps `Nodes`. -/
private theorem stepPath_nodes {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (hsh : EndsAllowed R.sh)
    (s : DState C σ)
    (e : Entry C σ) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hN : s.Nodes)
    (hfe : Fresh s e.node) : (stepPath R s e).Nodes := by
  obtain ⟨hlt, hnl, hne⟩ := hfe
  unfold stepPath
  split
  · rename_i status hend
    exact (endPath_nodes hpol hcol s e status hs hN hlt hnl hne
      (endedOK_of_allowed (hsh _ _ hend))).1
  · split
    · exact (endPath_nodes hpol hcol s e _ hs hN hlt hnl hne (Or.inr (Or.inr rfl))).1
    · rename_i b _
      dsimp only
      generalize R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next) = outs
      split
      · exact (endPath_nodes hpol hcol s e _ hs hN hlt hnl hne (Or.inr (Or.inr rfl))).1
      have hw2 : (recordStep R s e outs).WF := hs
      have he2 : ∀ j ∈ e.joins, j.fork < (recordStep R s e outs).waiting.size := he
      have hN2 : (recordStep R s e outs).Nodes := hN
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he2
      obtain ⟨hn3, he3, hl3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 he3 hl3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 he3 hl3 ⊢
      have hl3' : s3.liveNodes = s.liveNodes := by unfold DState.liveNodes; rw [hl3]; rfl
      have hN3 : s3.Nodes := Nodes.of_perm hN2 hn3 he3 (hl3' ▸ .refl _)
      have hlt3 : e.node < s3.nodes.size := hn3 ▸ hlt
      obtain ⟨hpz, hps, hpnd, hpt⟩ := placeInTree_tree s3.nodes e outs hlt3
      generalize hpt' : placeInTree s3.nodes e outs = pt at hpz hps hpnd hpt
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at hpz hps hpnd hpt ⊢
      obtain ⟨h1, h2, h3⟩ := hN3
      have he3' : s3.ended = s.ended := he3
      have hN4 : ({ s3 with nodes } : DState C σ).Nodes := by
        refine ⟨h1, fun i hi => Nat.lt_of_lt_of_le (h2 i hi) hpz, fun en hen => ?_⟩
        obtain ⟨a, b', c, d⟩ := h3 en hen
        refine ⟨Nat.lt_of_lt_of_le a hpz, ?_, c, d⟩
        show nodeStatus nodes en.node = en.status
        rw [hps en.node a (hne en (he3' ▸ hen))]
        exact b'
      have hfr : ∀ t ∈ targets, Fresh ({ s3 with nodes } : DState C σ) t.2.2.1 := by
        intro t ht
        obtain ⟨hlt', hor⟩ := hpt t ht
        refine ⟨hlt', ?_, ?_⟩
        · show t.2.2.1 ∉ s3.liveNodes
          rcases hor with h | h
          · rw [h, hl3']; exact hnl
          · intro hm; have := h2 _ hm; omega
        · intro en hen h
          rcases hor with h' | h'
          · exact hne en (he3' ▸ hen) (h.trans h')
          · have := (h3 en hen).1; omega
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      exact (foldr_nodes hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl hN4 hpnd hfr).1

/-! ## The run keeps the tree -/

/-- Every ended path is at a node of the tree whose status is its status, which is
    `EndedOK`. -/
private def EndedMatch (nodes : Array Node) (ended : Array (Ended σ)) : Prop :=
  ∀ en ∈ ended, en.node < nodes.size ∧ nodeStatus nodes en.node = en.status ∧
    EndedOK en.status

/-- Recording the paths still to run when the run stops early, with a default status that
    leaves part of the procedure unanalyzed, keeps the ended paths' statuses in the tree. -/
private theorem markUnfinished_match (sh : ProcBodyShape scfg C) (hsh : EndsAllowed sh)
    (s : DState C σ) (status : NodeStatus) (hst : status.incompleteReason?.isSome)
    (hN : s.Nodes) :
    EndedMatch (markUnfinished sh s status).nodes (markUnfinished sh s status).ended := by
  have h : ∀ (l : List (Entry C σ)) (t : DState C σ),
      (l.map (·.node)).Nodup → (∀ y ∈ l, y.node < t.nodes.size) →
      (∀ en ∈ t.ended, en.node ∉ l.map (·.node)) → EndedMatch t.nodes t.ended →
      let r := l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := s.ended.push (Ended.ofEntry sh e status) }) t
      EndedMatch r.nodes r.ended := by
    intro l
    induction l with
    | nil => intro t _ _ _ hm; exact hm
    | cons y l ih =>
      intro t hnd hlt hne hm
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have hy := hlt y (by simp)
      apply ih _ hnd.2
      · intro x hx; simp only [size_setStatus]; exact hlt x (by simp [hx])
      · intro en hen hm'
        rcases Array.mem_push.1 hen with hen | rfl
        · exact hne en hen (by simp [hm'])
        · exact hnd.1 hm'
      · intro en hen
        rcases Array.mem_push.1 hen with hen | rfl
        · obtain ⟨a, b, c⟩ := hm en hen
          refine ⟨by rw [size_setStatus]; exact a, ?_, c⟩
          rw [nodeStatus_setStatus _ _ _ _ hy]
          split
          · rename_i h; exact absurd (h ▸ List.mem_cons_self ..) (hne en hen)
          · exact b
        · refine ⟨by rw [size_setStatus]; exact hy,
            by rw [nodeStatus_setStatus _ _ _ _ hy]; simp [Ended.ofEntry],
            ?_⟩
          show EndedOK ((sh.ended y.cfg).getD status)
          cases hy' : sh.ended y.cfg with
          | none => exact Or.inr (Or.inr hst)
          | some st' => exact endedOK_of_allowed (hsh _ _ hy')
  obtain ⟨h1, h2, h3⟩ := hN
  exact h s.live s (by simpa [DState.liveNodes] using h1)
    (fun y hy => h2 y.node (List.mem_map.2 ⟨y, hy, rfl⟩))
    (fun en hen hm => (h3 en hen).2.2.1 (by simpa [DState.liveNodes] using hm))
    (fun en hen => let ⟨a, b, _, d⟩ := h3 en hen; ⟨a, b, d⟩)

/-- Under the policy that never merges, the explorer's loop
    ends with every ended path at a node of the tree whose status is its status. -/
private theorem go_match {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (hsh : EndsAllowed R.sh) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → s.Nodes →
      EndedMatch (exploreWith.go R.sh R (fun s => { result := done s, ended := s.ended,
                                                     obls := s.obls, next := s.next }) fuel
                    s).result.nodes
        (exploreWith.go R.sh R (fun s => { result := done s, ended := s.ended,
                                            obls := s.obls, next := s.next }) fuel s).ended := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hN
    simp only [exploreWith.go, hcol]
    exact markUnfinished_match R.sh hsh s .outOfWork rfl hN
  | succ fuel ih =>
    intro s hs hN
    simp only [exploreWith.go, hcol]
    split
    · exact markUnfinished_match R.sh hsh s .overPathLimit rfl hN
    · split
      · split
        · exact fun en hen => let ⟨a, b, _, d⟩ := hN.2.2 en hen; ⟨a, b, d⟩
        · obtain ⟨hn, he, hl⟩ := releaseWaiting_live (·.node) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2 (Nodes.of_perm hN hn he hl)
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hls : s.liveNodes = e.node :: s0.liveNodes := by
          simp [DState.liveNodes, DState.live, hwork, s0]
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
        have hcl : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl s0 e hs0 he
        exact ih _ hw1 (stepPath_nodes hpol hcol hsh s0 e hs0 he hN0 hfe)

/-- A complete run's tree has no node whose status leaves part of the procedure unanalyzed. -/
private theorem completeness_nodes {r : Result} (h : r.completeness = .complete) :
    ∀ nd ∈ r.nodes.toList, nd.status.incompleteReason? = none := by
  unfold Result.completeness at h
  split at h
  · rename_i heq
    have hnil : r.nodes.toList.filterMap (·.status.incompleteReason?) = [] := by
      cases hl : r.nodes.toList.filterMap (·.status.incompleteReason?) with
      | nil => rfl
      | cons a l => rw [hl, List.eraseDups_cons] at heq; cases heq
    intro nd hnd
    exact List.filterMap_eq_nil_iff.1 hnil nd hnd
  · cases h

/-- **A complete `per-path` run ends every path as finished or infeasible.** Every ended path
    finished or is infeasible. Given, for a run that never merges:
    * the body's ended configurations are allowed ones (`hsh`, `EndsAllowed`);
    * the start has no open joins and is at the root (`hj`, `hn0`);
    * the run is complete (`hc`). -/
theorem exploreWith_ended_finished {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (hsh : EndsAllowed sh) (hj : start.joins = [])
    (hn0 : start.node = 0)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete) :
    ∀ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l := by
  have hm := go_match (R := { sh, cl, pol := .never, proc }) rfl rfl hsh maxSteps
    { work := [start], nodes := #[{ parent := none, cond := none }], next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [hj] at hjx
      · simp at hx⟩
    ⟨by simp [DState.liveNodes, DState.live],
     fun i hi => by simp [DState.liveNodes, DState.live] at hi; simp [hi, hn0],
     fun en hen => by simp at hen⟩
  unfold exploreWith at hc ⊢
  dsimp only at hc ⊢
  intro en hen
  obtain ⟨a, b, c⟩ := hm en hen
  rcases c with c | c | c
  · exact Or.inl c
  · exact Or.inr c
  · exfalso
    have h1 := completeness_nodes hc _ (Array.mem_toList_iff.2 (Array.getElem_mem a))
    have h2 : nodeStatus _ en.node = _ := b
    simp only [nodeStatus, Array.getElem?_eq_getElem a, Option.map_some, Option.getD_some] at h2
    rw [h2] at h1
    simp [h1] at c

/-- A structured body's ended configurations are `finished` or an unmatched `exit`. -/
theorem structuredShape_endsAllowed (scfg : ExploreCfg) : EndsAllowed (structuredShape scfg) := by
  intro c st h
  simp only [structuredShape] at h
  split at h
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr rfl
  · cases h

/-- A CFG body's ended configurations are `finished`. -/
theorem cfgShape_endsAllowed (scfg : ExploreCfg) (g : Core.DetCFG) :
    EndsAllowed (cfgShape scfg g) := by
  intro c st h
  simp only [cfgShape] at h
  split at h
  · cases h; exact Or.inl rfl
  · cases h

/-! ## Coverage of a complete run -/

/-- A body whose ended configurations are allowed (`EndsAllowed`) never ends one as
    infeasible. -/
theorem EndsAllowed.not_infeasible {sh : ProcBodyShape scfg C} (hsh : EndsAllowed sh) :
    ∀ c l, sh.ended c ≠ some (.infeasible l) := by
  intro c l h
  rcases hsh c _ h with h | h
  · cases h
  · simp [NodeStatus.incompleteReason?] at h

/-- **Coverage of a complete `per-path` run.** Some ended path finished at a configuration `c`
    with `P`, and its environment is `c`'s; or some ended path is infeasible at a configuration
    with `P` (`InfeasibleWith`); or `B` held at a configuration with `P`. Given, for a
    run that never merges:
    * the body's ended configurations are allowed ones (`hsh`, `EndsAllowed`);
    * the start has no open joins and is at the root (`hj`, `hn0`);
    * every step at a fresh seed keeps `P` on some outcome or has an outcome that stops, unless
      `B` holds (`hcl`, `StepClosed`);
    * the start has `P` (`hstart`);
    * the run is complete (`hc`), so every ended path finished or is infeasible
      (`exploreWith_ended_finished`).

    The case where `B` holds says something about the run only if `P` ties a configuration to it;
    `exploreWith_covers_obls_model` states the model's case over the run's tree instead. -/
theorem exploreWith_covers_complete {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (hsh : EndsAllowed sh) (hj : start.joins = [])
    (hn0 : start.node = 0) {P B : C → PathState → Prop} (hcl : StepClosed sh P B)
    (hstart : P start.cfg start.st)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete) :
    (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
        ∃ c, P c en.st ∧ en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
        ∃ l, en.status = .infeasible l ∧ InfeasibleWith sh P en l) ∨
      ∃ c st, P c st ∧ B c st :=
  exploreWith_covers hj hcl hstart (exploreWith_ended_finished hsh hj hn0 hc)

/-! ## A procedure's run -/

/-- `Result.addUnreached` keeps the tree. -/
theorem Result.addUnreached_nodes (r : Result) (cs : List Obl) :
    (r.addUnreached cs).nodes = r.nodes := by
  unfold Result.addUnreached; split <;> rfl

/-- A run's completeness depends only on its tree. -/
private theorem completeness_of_nodes {r r' : Result} (h : r.nodes = r'.nodes) :
    r.completeness = r'.completeness := by
  unfold Result.completeness; rw [h]

/-- The configuration a run of a structured procedure `p` with body `body` starts from: the
    precondition assumes, `body`, then the postcondition asserts, in the start store
    (`procStartStore`), under the configuration the run picks (`procCfg`). -/
def structuredProcStart (cfg : ExploreCfg) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (extraNames : List String) (tag : String) (body : List Statement) (free : Bool := false) :
    StmtConfig (procCfg cfg p extraNames tag free) :=
  letI := symLang (procCfg cfg p extraNames tag free)
  .stmts ((procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
      (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c)))
    { store := (procStartStore (procCfg cfg p extraNames tag free) p).1, factory := F }

/-- The configuration a run of a CFG procedure `p` with body `g` starts from: the entry of `g`
    wrapped with the precondition assumes and the postcondition asserts (`wrapCFG`), in the start
    store (`procStartStore`), under the configuration the run picks (`procCfg`). -/
def cfgProcStart (cfg : ExploreCfg) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (extraNames : List String) (tag : String) (g : Core.DetCFG) (free : Bool := false) :
    BlockConfig (procCfg cfg p extraNames tag free) :=
  letI := symLang (procCfg cfg p extraNames tag free)
  .atBlock (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
    (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry
    { store := (procStartStore (procCfg cfg p extraNames tag free) p).1, factory := F }

/-- The path state a run of `p` starts from: the start's counter (`procStartStore`) and the
    formals' declared types (`procTypes`); no path condition. -/
def procStartState (cfg : ExploreCfg) (p : Procedure) (extraNames : List String) (tag : String)
    (free : Bool := false) : PathState :=
  { next := (procStartStore (procCfg cfg p extraNames tag free) p).2, types := procTypes p }

/-- A structured procedure's run is `exploreWith` from its start (`structuredProcStart`,
    `procStartState`), with no open joins, at the root, with the same ended paths and tree. -/
private theorem exploreProcWith_structured {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {body : List Statement}
    {isOpaque : Bool} (hb : p.body = .structured body isOpaque) (free : Bool) :
    ∃ start : Entry (StmtConfig (procCfg cfg p extraNames tag free)) σ,
      start.joins = [] ∧ start.node = 0 ∧
      start.cfg = structuredProcStart cfg F p extraNames tag body free ∧
      start.st = procStartState cfg p extraNames tag free ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
        (procNamesFree := free)).ended =
        (exploreWith (structuredShape _) maxSteps start cl .never p.header.name.name).ended ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
          (pol := .never) (procNamesFree := free)).result.nodes =
        (exploreWith (structuredShape _) maxSteps start cl .never
          p.header.name.name).result.nodes := by
  unfold exploreProcWith
  simp only [hb]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, Result.addUnreached_nodes _ _⟩

/-- A CFG procedure's run is `exploreWith` on the wrapped CFG (`wrapCFG`) from its start
    (`cfgProcStart`, `procStartState`), with no open joins, at the root, with the same ended
    paths and tree. -/
private theorem exploreProcWith_cfg {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {g : Core.DetCFG}
    {isOpaque : Bool} (hb : p.body = .cfg g isOpaque) (free : Bool) :
    ∃ start : Entry (BlockConfig (procCfg cfg p extraNames tag free)) σ,
      start.joins = [] ∧ start.node = 0 ∧
      start.cfg = cfgProcStart cfg F p extraNames tag g free ∧
      start.st = procStartState cfg p extraNames tag free ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := .never)
        (procNamesFree := free)).ended =
        (exploreWith (cfgShape _ (wrapCFG g ((procPres p).map CmdExt.cmd)
          ((procPosts p).map CmdExt.cmd))) maxSteps start cl .never p.header.name.name).ended ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
          (pol := .never) (procNamesFree := free)).result.nodes =
        (exploreWith (cfgShape _ (wrapCFG g ((procPres p).map CmdExt.cmd)
          ((procPosts p).map CmdExt.cmd))) maxSteps start cl .never
          p.header.name.name).result.nodes := by
  unfold exploreProcWith
  simp only [hb]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, Result.addUnreached_nodes _ _⟩

end -- public section

end Core.SymExec
