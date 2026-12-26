/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerCoverage

/-! # Every path a complete run ends is finished or infeasible

Under any merge policy, the explorer keeps its tree consistent with its paths: each path still to
run is at its own node, and each ended path is at a node whose status is the ended path's
(`DState.Nodes`). A merge ends the two branches' nodes as `joined`, a status no ended path has,
and continues at a new node. So when the run is complete (`Result.completeness`), every ended
path finished or is infeasible (`exploreWith_ended_finished`, and
`exploreProcWith_ended_finished` for a procedure's run), which is the hypothesis of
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

/-- Taking fork `f`'s waiting paths out permutes any image of the paths still to run into the
    image of the other paths followed by that of the paths taken out. -/
private theorem live_map_clearFork {α : Type} (p : Entry C σ → α) (s : DState C σ) (f k : Nat) :
    (s.live.map p).Perm ((clearFork s f k).live.map p ++ (s.waiting[f]?.getD []).map p) := by
  simp only [DState.live, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
    List.map_append]
  have hperm := (perm_flatten_set_nil s.waiting.toList f).map p
  simp only [List.map_append, Array.getElem?_toList] at hperm
  rw [List.append_assoc]
  exact List.Perm.append_left _ hperm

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
        (clearFork s f (s.waitingCount - (s.waiting[f]?.getD []).length)).live.map p) :=
      (live_map_clearFork p s f _).trans List.perm_append_comm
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

/-- The statuses a path ends with: `finished`, `infeasible`, or one that leaves
    part of the procedure unanalyzed (`NodeStatus.incompleteReason?`). -/
private def EndedOK (status : NodeStatus) : Prop :=
  status = .finished ∨ (∃ l, status = .infeasible l) ∨ status.incompleteReason?.isSome

/-- What the explorer keeps of its tree: the paths still to run are at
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

/-- An allowed status of an ended configuration (`EndsAllowed`) is `EndedOK`. -/
private theorem endedOK_of_allowed {status : NodeStatus}
    (h : status = .finished ∨ status.incompleteReason?.isSome) : EndedOK status :=
  h.elim Or.inl (fun h => Or.inr (Or.inr h))

/-- The statuses a body's ended configurations give are `finished` or leave part of the
    procedure unanalyzed. -/
def EndsAllowed (sh : ProcBodyShape scfg C) : Prop :=
  ∀ c st, sh.ended c = some st → st = .finished ∨ st.incompleteReason?.isSome

/-! ## Placing paths keeps the tree's statuses -/

/-- What placing a path at a fresh node keeps of the tree: the fork tables stay consistent and
    keep their size, `Nodes` holds, the tree does not shrink, the ended paths stay, and every
    other fresh node stays fresh. -/
private def PlaceNodes (g : DState C σ → Entry C σ → DState C σ) : Prop :=
  ∀ s e, s.WF → (∀ j ∈ e.joins, j.fork < s.waiting.size) → s.Nodes → Fresh s e.node →
    (g s e).WF ∧ (g s e).waiting.size = s.waiting.size ∧ (g s e).Nodes ∧
      s.nodes.size ≤ (g s e).nodes.size ∧ (g s e).ended = s.ended ∧
      ∀ k, Fresh s k → k ≠ e.node → Fresh (g s e) k

/-- What a part of the loop keeps from `s` to `t`: the fork tables stay consistent and keep
    their size, `t` has `Nodes`, the tree does not shrink, the ended paths stay, and every
    fresh node stays fresh. -/
private def NodesStep (s t : DState C σ) : Prop :=
  t.WF ∧ t.waiting.size = s.waiting.size ∧ t.Nodes ∧ s.nodes.size ≤ t.nodes.size ∧
    t.ended = s.ended ∧ ∀ k, Fresh s k → Fresh t k

/-- `NodesStep` composes. -/
private theorem NodesStep.trans {s t u : DState C σ} (h₁ : NodesStep s t) (h₂ : NodesStep t u) :
    NodesStep s u :=
  ⟨h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1, Nat.le_trans h₁.2.2.2.1 h₂.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, fun k hk => h₂.2.2.2.2.2 k (h₁.2.2.2.2.2 k hk)⟩

/-- Adding a path at a fresh node to the worklist keeps the tree. -/
private theorem placeNodes_push (J : Entry C σ → List Join)
    (hJ : ∀ e, ∀ j ∈ J e, j ∈ e.joins) :
    PlaceNodes (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := J p } :: s.work }) := by
  intro s e hs he hN hfe
  obtain ⟨hlt, hnl, hne⟩ := hfe
  obtain ⟨h1, h2, h3⟩ := hN
  have hl : ({ s with work := { e with joins := J e } :: s.work } : DState C σ).liveNodes =
      e.node :: s.liveNodes := by simp [DState.liveNodes, DState.live]
  refine ⟨wf_push_work hs fun j hj => he j (hJ e j hj), rfl, ⟨?_, fun i hi => ?_, fun en hen => ?_⟩,
    Nat.le_refl _, rfl, fun k ⟨a, b, c⟩ hk => ⟨a, ?_, c⟩⟩
  · rw [hl]; exact List.nodup_cons.2 ⟨hnl, h1⟩
  · rw [hl] at hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hlt
    · exact h2 i hi
  · obtain ⟨a, b, c, d⟩ := h3 en hen
    refine ⟨a, b, ?_, d⟩
    rw [hl]
    intro hm
    rcases List.mem_cons.1 hm with h | h
    · exact hne en hen h
    · exact c h
  · rw [hl]
    intro hm
    rcases List.mem_cons.1 hm with h | h
    · exact hk h
    · exact b h

/-- Folding a placement that keeps the tree over paths at distinct fresh nodes keeps it, and
    every other fresh node stays fresh. -/
private theorem foldl_nodes {g : DState C σ → Entry C σ → DState C σ} (hg : PlaceNodes g) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ), s.WF →
    (∀ p ∈ ps, ∀ j ∈ p.joins, j.fork < s.waiting.size) → s.Nodes →
    (ps.map (·.node)).Nodup → (∀ p ∈ ps, Fresh s p.node) →
    (ps.foldl g s).WF ∧ (ps.foldl g s).waiting.size = s.waiting.size ∧ (ps.foldl g s).Nodes ∧
      s.nodes.size ≤ (ps.foldl g s).nodes.size ∧ (ps.foldl g s).ended = s.ended ∧
      ∀ k, Fresh s k → k ∉ ps.map (·.node) → Fresh (ps.foldl g s) k
  | [], s, hs, _, hN, _, _ => ⟨hs, rfl, hN, Nat.le_refl _, rfl, fun _ h _ => h⟩
  | p :: ps, s, hs, hj, hN, hnd, hfr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hw, hz, hN', hsz, he, hfr'⟩ := hg s p hs (hj p (by simp)) hN (hfr p (by simp))
    obtain ⟨hw2, hz2, hN2, hsz2, he2, hfr2⟩ := foldl_nodes hg ps (g s p) hw
      (fun q hq j hjq => hz ▸ hj q (by simp [hq]) j hjq) hN' hnd.2
      (fun q hq => hfr' _ (hfr q (by simp [hq])) fun h => hnd.1 (h ▸ List.mem_map_of_mem hq))
    simp only [List.foldl_cons]
    refine ⟨hw2, hz2.trans hz, hN2, Nat.le_trans hsz hsz2, he2.trans he, fun k hk hkn => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hkn
    exact hfr2 k (hfr' k hk hkn.1) hkn.2

/-- Taking fork `f`'s waiting paths out keeps `Nodes`, makes the waiting paths' nodes fresh
    (and distinct), and keeps every fresh node fresh. -/
private theorem clear_nodes (s : DState C σ) (f k : Nat) (hN : s.Nodes) :
    (clearFork s f k).Nodes ∧ ((s.waiting[f]?.getD []).map (·.node)).Nodup ∧
      (∀ p ∈ s.waiting[f]?.getD [], Fresh (clearFork s f k) p.node) ∧
      ∀ i, Fresh s i → Fresh (clearFork s f k) i := by
  have hp : s.liveNodes.Perm ((clearFork s f k).liveNodes ++
      (s.waiting[f]?.getD []).map (·.node)) := live_map_clearFork (·.node) s f k
  obtain ⟨h1, h2, h3⟩ := hN
  have hnd := hp.nodup_iff.1 h1
  have hsub : ∀ i ∈ (clearFork s f k).liveNodes, i ∈ s.liveNodes :=
    fun i hi => hp.mem_iff.2 (List.mem_append_left _ hi)
  refine ⟨⟨(List.nodup_append.1 hnd).1, fun i hi => h2 i (hsub i hi), fun en hen => ?_⟩,
    (List.nodup_append.1 hnd).2.1, fun q hq => ⟨?_, ?_, ?_⟩, fun i ⟨a, b, c⟩ =>
      ⟨a, fun hm => b (hsub i hm), c⟩⟩
  · obtain ⟨a, b, c, d⟩ := h3 en hen
    exact ⟨a, b, fun hm => c (hsub _ hm), d⟩
  · exact h2 _ (hp.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hq)))
  · intro hm
    exact (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_map_of_mem hq) rfl
  · intro en hen h
    exact (h3 en hen).2.2.1 (h ▸ hp.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hq)))

/-- Placing a path at a fresh node of a state `T` that keeps what `NodesStep` asks for from `s`
    is a `NodesStep` from `s`, when the path's node is not fresh in `s`. -/
private theorem nodesStep_of_place {g : DState C σ → Entry C σ → DState C σ} (hg : PlaceNodes g)
    {s T : DState C σ} {E : Entry C σ} (hw : T.WF) (hj : ∀ j ∈ E.joins, j.fork < T.waiting.size)
    (hN : T.Nodes) (hfe : Fresh T E.node) (hz : T.waiting.size = s.waiting.size)
    (hsz : s.nodes.size ≤ T.nodes.size) (he : T.ended = s.ended)
    (hfr : ∀ k, Fresh s k → Fresh T k) (hk : ∀ k, Fresh s k → k ≠ E.node) :
    NodesStep s (g T E) := by
  obtain ⟨hw', hz', hN', hsz', he', hfr'⟩ := hg T E hw hj hN hfe
  exact ⟨hw', hz'.trans hz, hN', Nat.le_trans hsz hsz', he'.trans he,
    fun k hk' => hfr' k (hfr k hk') (hk k hk')⟩

/-- Letting the paths waiting at fork `f` continue, merged or not, keeps the tree, given that
    placing with fuel below `n` does. -/
private theorem joinBranchesF_nodes {R : Run scfg C σ} (n : Nat)
    (hplace : ∀ m < n, PlaceNodes (placeF R m)) (s : DState C σ) (f : Nat) (hs : s.WF)
    (hN : s.Nodes) : NodesStep s (joinBranchesF R n s f) := by
  rw [joinBranchesF]
  dsimp only
  split
  · exact ⟨hs, rfl, hN, Nat.le_refl _, rfl, fun _ h => h⟩
  · obtain ⟨-, hw1, hz1, he1⟩ := clear_facts s f
      (s.waitingCount - (s.waiting[f]?.getD []).length) hs
    obtain ⟨hN1, hnd1, hfp1, hfr1⟩ := clear_nodes s f
      (s.waitingCount - (s.waiting[f]?.getD []).length) hN
    have hrel : ∀ {g : DState C σ → Entry C σ → DState C σ}, PlaceNodes g →
        ∀ (t : DState C σ), t.live = (clearFork s f
          (s.waitingCount - (s.waiting[f]?.getD []).length)).live → t.WF →
          t.waiting.size = s.waiting.size → t.ended = s.ended → t.nodes = s.nodes →
        NodesStep s ((s.waiting[f]?.getD []).foldl g t) := by
      intro g hg t hl ht hz he hnd
      have hln : t.liveNodes = (clearFork s f
          (s.waitingCount - (s.waiting[f]?.getD []).length)).liveNodes := by
        unfold DState.liveNodes; rw [hl]
      have hfresh : ∀ i, Fresh (clearFork s f
          (s.waitingCount - (s.waiting[f]?.getD []).length)) i → Fresh t i :=
        fun i ⟨a, b, c⟩ => ⟨hnd ▸ a, hln ▸ b, he ▸ c⟩
      have hNt : t.Nodes := by
        obtain ⟨a, b, c⟩ := hN1
        refine ⟨hln ▸ a, fun i hi => hnd ▸ b i (hln ▸ hi), fun en hen => ?_⟩
        obtain ⟨c1, c2, c3, c4⟩ := c en (he ▸ hen)
        exact ⟨hnd ▸ c1, hnd ▸ c2, hln ▸ c3, c4⟩
      obtain ⟨hw, hz', hN', hsz, he', hfr⟩ := foldl_nodes hg (s.waiting[f]?.getD []) t ht
        (fun p hp j hj => hz ▸ hs.2 p (mem_live_of_waiting hp) j hj) hNt hnd1
        (fun p hp => hfresh _ (hfp1 p hp))
      refine ⟨hw, hz'.trans hz, hN', hnd ▸ hsz, he'.trans he, fun k hk => hfr k
        (hfresh k (hfr1 k hk)) ?_⟩
      intro hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact hk.2.1 (List.mem_map_of_mem (mem_live_of_waiting hq))
    have hpush := placeNodes_push (C := C) (σ := σ) (fun p => p.joins.drop 1)
      (fun _ _ hj => List.mem_of_mem_drop hj)
    match n with
    | 0 => exact hrel hpush _ rfl hw1 hz1 he1 rfl
    | n + 1 =>
      have hp : PlaceNodes (fun s (p : Entry C σ) =>
          placeF R n s { p with joins := p.joins.drop 1 }) :=
        fun s e hs he hN hfe => hplace n (Nat.lt_succ_self n) s { e with joins := e.joins.drop 1 }
          hs (fun j hj => he j (List.mem_of_mem_drop hj)) hN hfe
      dsimp only
      split
      · split
        · rename_i p q hpq _ _ jp jq _ _
          have hab : ∀ x ∈ [(if jp.side = true then (p, q) else (q, p)).1,
              (if jp.side = true then (p, q) else (q, p)).2], x ∈ s.waiting[f]?.getD [] := by
            rw [hpq]; split <;> simp
          generalize (if jp.side = true then (p, q) else (q, p)) = ab at hab ⊢
          obtain ⟨a, b⟩ := ab
          have ha := hab a (by simp)
          have hb := hab b (by simp)
          dsimp only at ⊢
          split
          · exact hrel hp _ rfl hw1 hz1 he1 rfl
          split
          · exact hrel hp _ rfl hw1 hz1 he1 rfl
          simp only [Thunk.get]
          split
          · exact hrel hp _ rfl hw1 hz1 he1 rfl
          · rename_i m d u n' hmb
            have hal : a ∈ s.live := mem_live_of_waiting ha
            have hbl : b ∈ s.live := mem_live_of_waiting hb
            have hja := mergeBranches_joins hmb
            have hna : a.node ∈ s.liveNodes := List.mem_map_of_mem hal
            have hnb : b.node ∈ s.liveNodes := List.mem_map_of_mem hbl
            obtain ⟨h1, h2, h3⟩ := hN1
            obtain ⟨_, g2, g3⟩ := hN
            have hcs : (clearFork s f
                (s.waitingCount - (s.waiting[f]?.getD []).length)).nodes.size = s.nodes.size := rfl
            refine nodesStep_of_place (hplace n (Nat.lt_succ_self n)) ⟨?_, fun x hx j hj => ?_⟩
              (fun j hj => ?_) ⟨h1, fun i hi => ?_, fun en hen => ?_⟩ ⟨?_, ?_, fun en hen => ?_⟩
              hz1 ?_ he1 (fun k ⟨ka, kb, kc⟩ => ⟨?_, ?_, kc⟩) (fun k hk => ?_)
            · simp only [size_foldl_modify]; exact hw1.1
            · exact hw1.2 x hx j hj
            · rw [hja] at hj; exact hz1 ▸ hs.2 a hal j (List.mem_of_mem_drop hj)
            · simp only [setStatus, Array.size_modify, Array.size_push]
              exact Nat.lt_succ_of_lt (hcs ▸ h2 i hi)
            · obtain ⟨ea, eb, ec, ed⟩ := h3 en hen
              obtain ⟨-, -, gc, -⟩ := g3 en (he1 ▸ hen)
              refine ⟨by simp only [setStatus, Array.size_modify, Array.size_push]; omega, ?_, ec,
                ed⟩
              rw [hcs] at ea
              show nodeStatus ((setStatus (setStatus (s.nodes.push _) a.node .joined) b.node
                .joined).modify jp.node _) en.node = _
              rw [nodeStatus_modify _ jp.node _ (fun n => { n with cont := some s.nodes.size })
                fun _ => rfl]
              have hlt : en.node < s.nodes.size := (g3 en (he1 ▸ hen)).1
              have hba : en.node ≠ a.node := fun h => gc (h ▸ hna)
              have hbb : en.node ≠ b.node := fun h => gc (h ▸ hnb)
              rw [nodeStatus_setStatus _ _ _ _
                  (by rw [size_setStatus, Array.size_push]; exact Nat.lt_succ_of_lt (g2 _ hnb)),
                ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hbb)),
                nodeStatus_setStatus _ _ _ _
                  (by rw [Array.size_push]; exact Nat.lt_succ_of_lt (g2 _ hna)),
                ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hba)), nodeStatus_push _ _ _ hlt]
              exact eb
            · simp only [setStatus, Array.size_modify, Array.size_push]; omega
            · show s.nodes.size ∉ _
              intro hm; have := hcs ▸ h2 _ hm; omega
            · show en.node ≠ s.nodes.size
              have := hcs ▸ (h3 en hen).1; omega
            · simp only [setStatus, Array.size_modify, Array.size_push]; omega
            · simp only [setStatus, Array.size_modify, Array.size_push]; omega
            · exact (hfr1 k ⟨ka, kb, kc⟩).2.1
            · show k ≠ s.nodes.size
              have := hk.1; omega
        · exact hrel hp _ rfl hw1 hz1 he1 rfl
      · exact hrel hp _ rfl hw1 hz1 he1 rfl

/-- Making a path at a fresh node wait at fork `i` (in bounds) keeps the tree. -/
private theorem wait_nodes (s : DState C σ) (e : Entry C σ) (i k : Nat) (hi : i < s.waiting.size)
    (hN : s.Nodes) (hfe : Fresh s e.node) :
    let s1 : DState C σ := { s with waiting := s.waiting.modify i (· ++ [e]), waitingCount := k }
    s1.Nodes ∧ ∀ k', Fresh s k' → k' ≠ e.node → Fresh s1 k' := by
  intro s1
  have hl : s1.liveNodes.Perm (e.node :: s.liveNodes) := by
    simp only [s1, DState.liveNodes, DState.live, Array.toList_modify, List.map_append]
    have hperm := (perm_flatten_modify_append (e := e) (i := i) (l := s.waiting.toList)
      (by simpa using hi)).map (·.node)
    simp only [List.map_cons] at hperm
    exact (List.Perm.append_left _ hperm).trans List.perm_middle
  obtain ⟨hlt, hnl, hne⟩ := hfe
  obtain ⟨h1, h2, h3⟩ := hN
  refine ⟨⟨hl.nodup_iff.2 (List.nodup_cons.2 ⟨hnl, h1⟩), fun j hj => ?_, fun en hen => ?_⟩,
    fun k' ⟨a, b, c⟩ hk => ⟨a, fun hm => ?_, c⟩⟩
  · rcases List.mem_cons.1 (hl.mem_iff.1 hj) with rfl | hj
    · exact hlt
    · exact h2 j hj
  · obtain ⟨a, b, c, d⟩ := h3 en hen
    refine ⟨a, b, fun hm => ?_, d⟩
    rcases List.mem_cons.1 (hl.mem_iff.1 hm) with h | h
    · exact hne en hen h
    · exact c h
  · rcases List.mem_cons.1 (hl.mem_iff.1 hm) with h | h
    · exact hk h
    · exact b h

/-- Placing a path keeps the tree, under any merge policy. -/
private theorem placeF_nodes {R : Run scfg C σ} : ∀ n, PlaceNodes (placeF R n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s e hs he hN hfe
  have hpush := placeNodes_push (C := C) (σ := σ) (fun p => p.joins) (fun _ _ h => h)
  unfold placeF
  split
  · exact hpush s e hs he hN hfe
  · exact hpush s e hs he hN hfe
  · rename_i j js m hj
    have hjf : j.fork < s.waiting.size := he j (by simp [hj])
    have hjs : ∀ j' ∈ js, j'.fork < s.waiting.size := fun j' h => he j' (by simp [hj, h])
    have hjoin := joinBranchesF_nodes (R := R) (m + 1) (fun k hk => ih k hk)
    split
    · obtain ⟨_, _, hw1, hz1⟩ := wait_facts s e j.fork (s.waitingCount + 1) hs hjf he
      obtain ⟨hN1, hfr1⟩ := wait_nodes s e j.fork (s.waitingCount + 1) hjf hN hfe
      obtain ⟨hw2, hz2, hN2, hsz2, he2, hfr2⟩ := hjoin _ j.fork hw1 hN1
      exact ⟨hw2, hz2.trans hz1, hN2, hsz2, he2, fun k hk hke => hfr2 k (hfr1 k hk hke)⟩
    · split
      · let s1 : DState C σ := { s with inBranches := s.inBranches.modify j.fork (· - 1) }
        have hw1 : s1.WF := ⟨by simp [s1, hs.1], hs.2⟩
        have hN1 : s1.Nodes := hN
        obtain ⟨hw2, hz2, hN2, hsz2, he2, hfr2⟩ := hjoin s1 j.fork hw1 hN1
        obtain ⟨hw3, hz3, hN3, hsz3, he3, hfr3⟩ := ih m (by omega) _ { e with joins := js } hw2
          (fun j' h => hz2 ▸ hjs j' h) hN2 (hfr2 _ hfe)
        exact ⟨hw3, hz3.trans hz2, hN3, Nat.le_trans hsz2 hsz3, he3.trans he2,
          fun k hk hke => hfr3 k (hfr2 k hk) hke⟩
      · exact hpush s e hs he hN hfe

/-- Decrementing a fork's count and letting its waiting paths continue, for each join of a list,
    keeps the tree, under any merge policy. -/
private theorem foldl_join_nodes {R : Run scfg C σ} (m : Nat) :
    ∀ (js : List Join) (s : DState C σ), s.WF → s.Nodes →
    NodesStep s (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s)
  | [], s, hs, hN => ⟨hs, rfl, hN, Nat.le_refl _, rfl, fun _ h => h⟩
  | j :: js, s, hs, hN => by
    simp only [List.foldl_cons]
    have hw0 := wf_modify_inBranches hs j.fork (· - 1)
    have h1 := joinBranchesF_nodes (R := R) m (fun k _ => placeF_nodes k)
      { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork hw0 hN
    have h2 := foldl_join_nodes (R := R) m js _ h1.1 h1.2.2.1
    exact NodesStep.trans (s := s) h1 h2

/-! ## Ending paths and steps -/

/-- Ending a path at a fresh node with an `EndedOK` status keeps the tree under any merge
    policy, and every other fresh node stays fresh. -/
private theorem endPath_nodes {R : Run scfg C σ} (hcol : R.collect = true) (s : DState C σ)
    (e : Entry C σ) (status : NodeStatus) (hs : s.WF) (hN : s.Nodes) (hfe : Fresh s e.node)
    (hst : EndedOK status) :
    (endPath R s e status).WF ∧ (endPath R s e status).waiting.size = s.waiting.size ∧
      (endPath R s e status).Nodes ∧ s.nodes.size ≤ (endPath R s e status).nodes.size ∧
      ∀ k, Fresh s k → k ≠ e.node → Fresh (endPath R s e status) k := by
  obtain ⟨hlt, hnl, hne⟩ := hfe
  unfold endPath
  dsimp only
  simp only [hcol, ↓reduceIte]
  have hN1 := nodes_record_end s
    { s with nodes := setStatus s.nodes e.node status,
             finished := s.finished +
               (match (generalizing := false) status with | .finished => 1 | _ => 0),
             ended := s.ended.push (Ended.ofEntry R.sh e status) }
    e status _ hN hlt hnl hne hst rfl rfl rfl rfl rfl
  obtain ⟨hw2, hz2, hN2, hsz2, he2, hfr2⟩ := foldl_join_nodes (R := R) (e.joins.length + 1)
    e.joins { s with nodes := setStatus s.nodes e.node status,
                     finished := s.finished +
                       (match (generalizing := false) status with | .finished => 1 | _ => 0),
                     ended := s.ended.push (Ended.ofEntry R.sh e status) } ⟨hs.1, hs.2⟩ hN1
  refine ⟨hw2, hz2, hN2, by rw [size_setStatus] at hsz2; exact hsz2, fun k ⟨a, b, c⟩ hke => ?_⟩
  refine hfr2 k ⟨by rw [size_setStatus]; exact a, b, fun en hen => ?_⟩
  rcases Array.mem_push.1 hen with h | rfl
  · exact c en h
  · exact fun h => hke h.symm

/-- Placing an outcome at a fresh node keeps the tree under any merge policy, and every other
    fresh node stays fresh. -/
private theorem placeOutcome_nodes {R : Run scfg C σ} (hcol : R.collect = true)
    (s : DState C σ) (e : Entry C σ) (b : Nat) (joins : List Join) (o : Out C)
    (st : PathState) (i : Nat) (client : σ) (regions : List OpenRegion) (hs : s.WF)
    (hN : s.Nodes) (hj : ∀ j ∈ joins, j.fork < s.waiting.size) (hi : Fresh s i) :
    (placeOutcome R s e b joins o st i client regions).WF ∧
      (placeOutcome R s e b joins o st i client regions).waiting.size = s.waiting.size ∧
      (placeOutcome R s e b joins o st i client regions).Nodes ∧
      s.nodes.size ≤ (placeOutcome R s e b joins o st i client regions).nodes.size ∧
      ∀ k, Fresh s k → k ≠ i → Fresh (placeOutcome R s e b joins o st i client regions) k := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · rename_i status hinf
      exact endPath_nodes hcol s _ status hs hN hi
        (Or.inr (Or.inl (infeasibleStatus_infeasible hinf)))
    · obtain ⟨h1, h2, h3, h4, -, h6⟩ := placeF_nodes (R := R) _ s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } hs hj hN hi
      exact ⟨h1, h2, h3, h4, h6⟩
  | stop r =>
    exact endPath_nodes hcol s
      { e with st := { st with segment := [] }, node := i, joins, client, regions } (.stopped r)
      hs hN hi (Or.inr (Or.inr rfl))

/-- Placing a target of a step at a fresh node keeps the tree under any merge policy, and every
    other fresh node stays fresh. -/
private theorem placeTarget_nodes {R : Run scfg C σ} (hcol : R.collect = true) (e : Entry C σ)
    (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) (t : Out C × PathState × Nat × Bool)
    (u : DState C σ) (hw : u.WF) (hz : u.waiting.size = N) (hN : u.Nodes) (hi : Fresh u t.2.2.1) :
    (placeTarget R e b outs mkJoin rid t u).WF ∧
      (placeTarget R e b outs mkJoin rid t u).waiting.size = N ∧
      (placeTarget R e b outs mkJoin rid t u).Nodes ∧
      u.nodes.size ≤ (placeTarget R e b outs mkJoin rid t u).nodes.size ∧
      ∀ k, Fresh u k → k ≠ t.2.2.1 → Fresh (placeTarget R e b outs mkJoin rid t u) k := by
  obtain ⟨o, st, i, side⟩ := t
  have key := fun X client regions => placeOutcome_nodes hcol { u with obls := X } e b
    (mkJoin side) o st i client regions hw hN (fun j h => hz ▸ hj side j h) hi
  unfold placeTarget
  dsimp only
  simp only [hcol, ↓reduceIte]
  split
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key _ _ _; exact ⟨h1, h2.trans hz, h3, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key _ _ _; exact ⟨h1, h2.trans hz, h3, h4, h5⟩

/-- Placing the targets of a step at distinct fresh nodes keeps the tree under any merge
    policy, and every other fresh node stays fresh. -/
private theorem foldr_nodes {R : Run scfg C σ} (hcol : R.collect = true) (e : Entry C σ)
    (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), u.WF →
    u.waiting.size = N → u.Nodes → (T.map (·.2.2.1)).Nodup → (∀ t ∈ T, Fresh u t.2.2.1) →
    (T.foldr (placeTarget R e b outs mkJoin rid) u).WF ∧
      (T.foldr (placeTarget R e b outs mkJoin rid) u).waiting.size = N ∧
      (T.foldr (placeTarget R e b outs mkJoin rid) u).Nodes ∧
      ∀ k, Fresh u k → k ∉ T.map (·.2.2.1) →
        Fresh (T.foldr (placeTarget R e b outs mkJoin rid) u) k
  | [], u, hw, hz, hN, _, _ => ⟨hw, hz, hN, fun _ h _ => h⟩
  | t :: T, u, hw, hz, hN, hnd, hfr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hw', hz', hN', hfr'⟩ := foldr_nodes hcol e b outs mkJoin rid N hj T u hw hz hN
      hnd.2 (fun t' ht' => hfr t' (by simp [ht']))
    have ht : Fresh (T.foldr (placeTarget R e b outs mkJoin rid) u) t.2.2.1 :=
      hfr' _ (hfr t (by simp)) hnd.1
    obtain ⟨h1, h2, h3, -, h5⟩ := placeTarget_nodes hcol e b outs mkJoin rid N hj t _ hw' hz'
      hN' ht
    simp only [List.foldr_cons]
    refine ⟨h1, h2, h3, fun k hk hkn => h5 k (hfr' k hk fun h => hkn (by simp [h])) ?_⟩
    intro h; exact hkn (by simp [h])

/-- Advancing a path at a fresh node keeps the tree, under any merge policy. -/
private theorem stepPath_nodes {R : Run scfg C σ} (hcol : R.collect = true)
    (hsh : EndsAllowed R.sh) (s : DState C σ) (e : Entry C σ) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hN : s.Nodes) (hfe : Fresh s e.node) :
    (stepPath R s e).WF ∧ (stepPath R s e).Nodes := by
  unfold stepPath
  split
  · rename_i status hend
    obtain ⟨h1, -, h3, -⟩ := endPath_nodes hcol s e status hs hN hfe
      (endedOK_of_allowed (hsh _ _ hend))
    exact ⟨h1, h3⟩
  · split
    · obtain ⟨h1, -, h3, -⟩ := endPath_nodes hcol s e (.stopped .replayFuelExhausted) hs hN hfe
        (Or.inr (Or.inr rfl))
      exact ⟨h1, h3⟩
    · rename_i b _
      dsimp only
      generalize R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next) = outs
      split
      · obtain ⟨h1, -, h3, -⟩ := endPath_nodes hcol s e
          (.stopped (.interrupted "a step had no outcome")) hs hN hfe (Or.inr (Or.inr rfl))
        exact ⟨h1, h3⟩
      obtain ⟨hlt, hnl, hne⟩ := hfe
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
      obtain ⟨r1, -, r3, -⟩ := foldr_nodes hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3
        targets { s3 with nodes } hw4 rfl hN4 hpnd hfr
      exact ⟨r1, r3⟩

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

/-- The explorer's loop ends with every ended path at a node of the tree whose status is its
    status, under any merge policy. -/
private theorem go_match {R : Run scfg C σ} (hcol : R.collect = true) (hsh : EndsAllowed R.sh) :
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
        obtain ⟨hw1, hN1⟩ := stepPath_nodes hcol hsh s0 e hs0 he hN0 hfe
        exact ih _ hw1 hN1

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

/-- **Under any merge policy, every path a complete run ends (`ended`) finished or is
    infeasible.** A merge ends no path: its branches' nodes become `joined`. Given:
    * `hsh` (`EndsAllowed`): the body's ended configurations are `finished` or leave part of the
      procedure unanalyzed;
    * `hj`: the start has no open joins;
    * `hc`: the run is complete (`Result.completeness`). -/
theorem exploreWith_ended_finished {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {pol : MergePolicy} {proc : String}
    (hsh : EndsAllowed sh) (hj : start.joins = [])
    (hc : (exploreWith sh maxSteps start cl pol proc).result.completeness = .complete) :
    ∀ en ∈ (exploreWith sh maxSteps start cl pol proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l := by
  have hm := go_match (R := { sh, cl, pol, proc }) rfl hsh maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [hj] at hjx
      · simp at hx⟩
    ⟨by simp [DState.liveNodes, DState.live],
     fun i hi => by simpa [DState.liveNodes, DState.live] using hi,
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

/-- **A complete `per-path` run has a path that ends with `P`, or `B` holds.** The conclusion
    of `exploreWith_covers`. Given:
    * `hsh` (`EndsAllowed`): the body's ended configurations are `finished` or leave part of the
      procedure unanalyzed;
    * `hj`: the start has no open joins;
    * `hcl` (`StepClosed`), `hstart`: as for `exploreWith_covers`;
    * `hc`: the run is complete (`Result.completeness`).

    The `B` case relates to the run only through `P`; `exploreWith_covers_obls_model` places it
    in the run's tree. -/
theorem exploreWith_covers_complete {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (hsh : EndsAllowed sh) (hj : start.joins = [])
    {P B : C → PathState → Prop} (hcl : StepClosed sh P B)
    (hstart : P start.cfg start.st)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete) :
    (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
        ∃ c, P c en.st ∧ en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
        ∃ l, en.status = .infeasible l ∧ InfeasibleWith sh P en l) ∨
      ∃ c st, P c st ∧ B c st :=
  exploreWith_covers hj hcl hstart (exploreWith_ended_finished hsh hj hc)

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

/-- Under the merge policy `pol`, a structured procedure's run is `exploreWith` from its start
    (`structuredProcStart`, `procStartState`), with no open joins, with the same ended paths and
    tree. -/
private theorem exploreProcWith_structured {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {body : List Statement}
    {isOpaque : Bool} (hb : p.body = .structured body isOpaque) (free : Bool)
    (pol : MergePolicy := .never) :
    ∃ start : Entry (StmtConfig (procCfg cfg p extraNames tag free)) σ,
      start.joins = [] ∧
      start.cfg = structuredProcStart cfg F p extraNames tag body free ∧
      start.st = procStartState cfg p extraNames tag free ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := pol)
        (procNamesFree := free)).ended =
        (exploreWith (structuredShape _) maxSteps start cl pol p.header.name.name).ended ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
          (pol := pol) (procNamesFree := free)).result.nodes =
        (exploreWith (structuredShape _) maxSteps start cl pol
          p.header.name.name).result.nodes := by
  unfold exploreProcWith
  simp only [hb]
  exact ⟨_, rfl, rfl, rfl, rfl, Result.addUnreached_nodes _ _⟩

/-- Under the merge policy `pol`, a CFG procedure's run is `exploreWith` on the wrapped CFG
    (`wrapCFG`) from its start (`cfgProcStart`, `procStartState`), with no open joins, with the
    same ended paths and tree. -/
private theorem exploreProcWith_cfg {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {g : Core.DetCFG}
    {isOpaque : Bool} (hb : p.body = .cfg g isOpaque) (free : Bool)
    (pol : MergePolicy := .never) :
    ∃ start : Entry (BlockConfig (procCfg cfg p extraNames tag free)) σ,
      start.joins = [] ∧
      start.cfg = cfgProcStart cfg F p extraNames tag g free ∧
      start.st = procStartState cfg p extraNames tag free ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := pol)
        (procNamesFree := free)).ended =
        (exploreWith (cfgShape _ (wrapCFG g ((procPres p).map CmdExt.cmd)
          ((procPosts p).map CmdExt.cmd))) maxSteps start cl pol p.header.name.name).ended ∧
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
          (pol := pol) (procNamesFree := free)).result.nodes =
        (exploreWith (cfgShape _ (wrapCFG g ((procPres p).map CmdExt.cmd)
          ((procPosts p).map CmdExt.cmd))) maxSteps start cl pol
          p.header.name.name).result.nodes := by
  unfold exploreProcWith
  simp only [hb]
  exact ⟨_, rfl, rfl, rfl, rfl, Result.addUnreached_nodes _ _⟩

/-- **Under any merge policy, every path a complete run of a procedure ends (`ended`) finished
    or is infeasible.** `exploreWith_ended_finished` for `exploreProcWith`. Given:
    * `hc`: the run is complete (`Result.completeness`). -/
theorem exploreProcWith_ended_finished {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    {pol : MergePolicy} {free : Bool}
    (hc : (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := pol)
      (procNamesFree := free)).result.completeness = .complete) :
    ∀ en ∈ (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := pol)
      (procNamesFree := free)).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l := by
  cases hb : p.body with
  | structured body isOpaque =>
    obtain ⟨start, hj, -, -, he, hn⟩ :=
      exploreProcWith_structured cfg maxSteps runFuel F p cl start? extraNames tag hb free pol
    rw [he]
    exact exploreWith_ended_finished (structuredShape_endsAllowed _) hj
      ((completeness_of_nodes hn).symm.trans hc)
  | cfg g isOpaque =>
    obtain ⟨start, hj, -, -, he, hn⟩ :=
      exploreProcWith_cfg cfg maxSteps runFuel F p cl start? extraNames tag hb free pol
    rw [he]
    exact exploreWith_ended_finished (cfgShape_endsAllowed _ _) hj
      ((completeness_of_nodes hn).symm.trans hc)
  | abstract =>
    intro en hen
    unfold exploreProcWith at hen
    simp [hb] at hen

end -- public section

end Core.SymExec
