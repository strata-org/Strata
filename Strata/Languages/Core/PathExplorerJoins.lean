/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import Strata.Util.ListUtilsProps
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete

/-! # The explorer's joins, and ways through its tree

What the explorer keeps of the joins of its paths (`JoinsOK`): every fork's count
(`DState.inBranches`) is at least the number of paths inside its branches; a path's joins name
distinct forks, and below a fork's join every path has the same joins; a path waiting at a fork
has that fork's join on top; the paths still to run are at distinct `running` nodes with no
merged continuation; and every join's node is `forked`, has no merged continuation
(`Node.cont`) yet, and is the node of no other fork. So when a fork's two branches merge, its
two waiting paths are the only paths inside its branches, and the fork's continuation is set
once. The facts cover the paths still to run, the paths being placed (their joins and nodes),
and the joins of ended paths whose forks are not yet counted down.

A tree extends another (`TreeExtends`) when each old node keeps its parent and obligations, its
status and `Node.joinedAt` unless it is `running`, and its merged continuation once set. Every
function of the explorer's loop extends the tree, except that `placeInTree` adds a one-outcome
step's obligations to the path's node. A way through the tree (`Way`) goes from the root
through `forked` nodes to children, and from a node `joined` at a fork to the node where that
fork's branches merged.

Key results: placing a path and ending one keep the joins facts and extend the tree
(`placeF_jw`, `endPath_jw`); stepping one keeps the joins facts (`stepPath_jw`); a way carries
over to an extended tree (`Way.extend`), a step (`step_way_self`, `step_way_other`,
`step_way_prefix`) and a merge (`merge_way`); every obligation on a way is an obligation of a
node of the tree (`Way.mem_node`), and so one of the run's (`Way.mem_obligations`,
`Result.mem_obligations_of_node`). -/

namespace Core.SymExec
open Imperative Lambda

public section

variable {scfg : ExploreCfg} {C σ : Type}

/-- Whether the joins `js` name fork `f`. -/
private def namesFork (js : List Join) (f : Nat) : Bool := js.any (·.fork == f)

/-- The joins facts, for the fork tables `w` (waiting paths) and `ib` (counts), the tree
    `nodes`, the paths `K` (joins and node of each) and the joins `G` of ended paths whose forks
    are not yet counted down. Over all the join lists of `K` and `G`:
    * `size`, `forks`: the two tables have one size, and every join's fork is in them;
    * `nodup`, `tails`: each list names distinct forks, and below a given fork's join every list
      has the same joins;
    * `count`: each fork's count is at least the number of lists naming it;
    * `wait`: a path waiting at a fork has that fork's join on top;
    * `nodesNodup`, `running`: the paths are at distinct `running` nodes of the tree with no
      merged continuation;
    * `jnodes`: every join's node is a `forked` node of the tree with no merged continuation;
    * `jinj`, `jfun`: joins at one node are of one fork, and joins of one fork are one record
      but for their side. -/
private structure JoinsOK (w : Array (List (Entry C σ))) (ib : Array Nat) (nodes : Array Node)
    (K : List (List Join × Nat)) (G : List (List Join)) : Prop where
  size : w.size = ib.size
  forks : ∀ js ∈ K.map (·.1) ++ G, ∀ j ∈ js, j.fork < w.size
  nodup : ∀ js ∈ K.map (·.1) ++ G, (js.map (·.fork)).Nodup
  count : ∀ f, (K.map (·.1) ++ G).countP (namesFork · f) ≤ ib[f]?.getD 0
  tails : ∃ T : Nat → List Join, ∀ js ∈ K.map (·.1) ++ G, ∀ pre j r,
    js = pre ++ j :: r → r = T j.fork
  wait : ∀ f, ∀ x : Entry C σ, x ∈ w[f]?.getD [] →
    ∃ (j : Join) (r : List Join), x.joins = j :: r ∧ j.fork = f
  nodesNodup : (K.map (·.2)).Nodup
  running : ∀ p ∈ K, p.2 < nodes.size ∧ nodeStatus nodes p.2 = .running ∧
    nodeCont nodes p.2 = none
  jnodes : ∀ js ∈ K.map (·.1) ++ G, ∀ j ∈ js,
    j.node < nodes.size ∧ nodeStatus nodes j.node = .forked ∧ nodeCont nodes j.node = none
  jinj : ∀ js ∈ K.map (·.1) ++ G, ∀ js' ∈ K.map (·.1) ++ G, ∀ j ∈ js, ∀ j' ∈ js',
    j.node = j'.node → j.fork = j'.fork
  jfun : ∀ js ∈ K.map (·.1) ++ G, ∀ js' ∈ K.map (·.1) ++ G, ∀ j ∈ js, ∀ j' ∈ js',
    j.fork = j'.fork → j = { j' with side := j.side }

/-- The joins and node of every path still to run. -/
private def DState.items (s : DState C σ) : List (List Join × Nat) :=
  s.live.map fun x => (x.joins, x.node)

/-- The joins facts for the state `s`, its paths still to run with the paths `L` being placed,
    and the joins `G` of paths at no node. -/
private abbrev JW (s : DState C σ) (L : List (List Join × Nat)) (G : List (List Join)) : Prop :=
  JoinsOK s.waiting s.inBranches s.nodes (s.items ++ L) G

/-! ## Fewer and reordered paths -/

/-- `JoinsOK` holds of the same paths and joins in another order. -/
private theorem JoinsOK.perm {w : Array (List (Entry C σ))} {ib : Array Nat} {nodes : Array Node}
    {K K' : List (List Join × Nat)} {G G' : List (List Join)} (h : JoinsOK w ib nodes K G)
    (hK : K.Perm K') (hG : G.Perm G') : JoinsOK w ib nodes K' G' := by
  have hJ : (K.map (·.1) ++ G).Perm (K'.map (·.1) ++ G') := (hK.map _).append hG
  have hm : ∀ js ∈ K'.map (·.1) ++ G', js ∈ K.map (·.1) ++ G := fun js h' => hJ.mem_iff.2 h'
  obtain ⟨T, hT⟩ := h.tails
  exact ⟨h.size, fun js h' => h.forks js (hm js h'), fun js h' => h.nodup js (hm js h'),
    fun f => hJ.countP_eq _ ▸ h.count f, ⟨T, fun js h' => hT js (hm js h')⟩,
    h.wait, (hK.map _).nodup_iff.1 h.nodesNodup,
    fun p hp => h.running p (hK.mem_iff.2 hp), fun js h' => h.jnodes js (hm js h'),
    fun js h1 js' h2 => h.jinj js (hm js h1) js' (hm js' h2),
    fun js h1 js' h2 => h.jfun js (hm js h1) js' (hm js' h2)⟩

/-- `JoinsOK` holds of fewer paths and joins. -/
private theorem JoinsOK.sublist {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K K' : List (List Join × Nat)} {G G' : List (List Join)}
    (h : JoinsOK w ib nodes K G) (hK : K'.Sublist K) (hG : G'.Sublist G) :
    JoinsOK w ib nodes K' G' := by
  have hJ : (K'.map (·.1) ++ G').Sublist (K.map (·.1) ++ G) := (hK.map _).append hG
  have hm : ∀ js ∈ K'.map (·.1) ++ G', js ∈ K.map (·.1) ++ G := fun js h' => hJ.subset h'
  obtain ⟨T, hT⟩ := h.tails
  exact ⟨h.size, fun js h' => h.forks js (hm js h'), fun js h' => h.nodup js (hm js h'),
    fun f => Nat.le_trans hJ.countP_le (h.count f), ⟨T, fun js h' => hT js (hm js h')⟩,
    h.wait, (hK.map _).nodup h.nodesNodup,
    fun p hp => h.running p (hK.subset hp), fun js h' => h.jnodes js (hm js h'),
    fun js h1 js' h2 => h.jinj js (hm js h1) js' (hm js' h2),
    fun js h1 js' h2 => h.jfun js (hm js h1) js' (hm js' h2)⟩

/-- `JoinsOK` carries over to waiting tables of the same size whose waiting paths each have the
    fork's join on top. -/
private theorem JoinsOK.waiting {w w' : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)}
    (h : JoinsOK w ib nodes K G) (hsz : w'.size = w.size)
    (hw : ∀ f, ∀ x : Entry C σ, x ∈ w'[f]?.getD [] →
      ∃ (j : Join) (r : List Join), x.joins = j :: r ∧ j.fork = f) :
    JoinsOK w' ib nodes K G :=
  ⟨hsz ▸ h.size, fun js h' j hj => hsz ▸ h.forks js h' j hj, h.nodup, h.count, h.tails, hw,
    h.nodesNodup, h.running, h.jnodes, h.jinj, h.jfun⟩

/-! ## Moving one path -/

/-- The joins and node of a path. -/
private abbrev Entry.item (e : Entry C σ) : List Join × Nat := (e.joins, e.node)

/-- Adding a path being placed to the worklist keeps the joins facts. -/
private theorem jw_push_work {s : DState C σ} {e : Entry C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} (h : JW s (e.item :: L) G) :
    JW { s with work := e :: s.work } L G := by
  have hi : ({ s with work := e :: s.work } : DState C σ).items = e.item :: s.items := by
    simp [DState.items, DState.live]
  show JoinsOK s.waiting s.inBranches s.nodes
    (({ s with work := e :: s.work } : DState C σ).items ++ L) G
  rw [hi]
  exact h.perm List.perm_middle (.refl _)

/-- `JoinsOK` holds with the joins of the first path dropped. -/
private theorem JoinsOK.clear_head {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)} {js : List Join}
    {n : Nat} (h : JoinsOK w ib nodes ((js, n) :: K) G) :
    JoinsOK w ib nodes (([], n) :: K) G := by
  have hm : ∀ x ∈ (([], n) :: K).map (·.1) ++ G,
      x = [] ∨ x ∈ ((js, n) :: K).map (·.1) ++ G := by
    intro x hx
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact .inr (.inr hx)
  obtain ⟨T, hT⟩ := h.tails
  refine ⟨h.size, fun x hx y hy => ?_, fun x hx => ?_, fun f => ?_, ⟨T, ?_⟩, h.wait,
    by simpa using h.nodesNodup, fun p hp => ?_, fun x hx y hy => ?_,
    fun x hx x' hx' y hy y' hy' => ?_, fun x hx x' hx' y hy y' hy' => ?_⟩
  · rcases hm x hx with rfl | hx
    · cases hy
    · exact h.forks x hx y hy
  · rcases hm x hx with rfl | hx
    · exact List.nodup_nil
    · exact h.nodup x hx
  · have hc := h.count f
    have h0 : namesFork ([] : List Join) f = false := rfl
    simp only [List.map_cons, List.cons_append, List.countP_cons, h0, Bool.false_eq_true,
      ↓reduceIte] at hc ⊢
    split at hc <;> omega
  · intro x hx pre y r hxe
    rcases hm x hx with rfl | hx
    · exact absurd hxe.symm (by simp)
    · exact hT x hx pre y r hxe
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.running (js, n) (by simp)
    · exact h.running p (by simp [hp])
  · rcases hm x hx with rfl | hx
    · cases hy
    · exact h.jnodes x hx y hy
  · rcases hm x hx with rfl | hx
    · cases hy
    rcases hm x' hx' with rfl | hx'
    · cases hy'
    · exact h.jinj x hx x' hx' y hy y' hy'
  · rcases hm x hx with rfl | hx
    · cases hy
    rcases hm x' hx' with rfl | hx'
    · cases hy'
    · exact h.jfun x hx x' hx' y hy y' hy'

/-- Adding a path being placed to the worklist with no open joins keeps the joins facts. -/
private theorem jw_push_clear {s : DState C σ} {e : Entry C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} (h : JW s (e.item :: L) G) :
    JW { s with work := { e with joins := [] } :: s.work } L G := by
  have h1 : JoinsOK s.waiting s.inBranches s.nodes ((e.joins, e.node) :: (s.items ++ L)) G :=
    h.perm List.perm_middle (.refl _)
  exact jw_push_work (e := { e with joins := [] })
    (h1.clear_head.perm List.perm_middle.symm (.refl _))

/-- Adding a path being placed, whose top join is fork `f`'s, to the paths waiting at `f` keeps
    the joins facts. -/
private theorem jw_wait {s : DState C σ} {e : Entry C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} {f k : Nat} {j : Join} {js : List Join} (h : JW s (e.item :: L) G)
    (hf : f < s.waiting.size) (he : e.joins = j :: js) (hj : j.fork = f) :
    JW { s with waiting := s.waiting.modify f (· ++ [e]), waitingCount := k } L G := by
  have hp : (({ s with waiting := s.waiting.modify f (· ++ [e]), waitingCount := k } :
      DState C σ).items).Perm (s.items ++ [e.item]) := by
    simp only [DState.items, DState.live, Array.toList_modify, List.map_append]
    rw [List.append_assoc]
    exact List.Perm.append_left _
      (((perm_flatten_modify_append (by simpa using hf)).trans
        (List.perm_append_singleton _ _).symm).map _ |>.trans (by simp))
  refine (JoinsOK.waiting (h.perm ?_ (.refl _)) (by simp) fun f' x hx => ?_)
  · rw [show s.items ++ e.item :: L = (s.items ++ [e.item]) ++ L by simp]
    exact List.Perm.append_right L hp.symm
  · rw [Array.getElem?_modify] at hx
    split at hx
    · rename_i hff; subst hff
      cases hw : s.waiting[f]? with
      | none => simp [hw] at hx
      | some l =>
        simp only [hw, Option.map_some, Option.getD_some, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h.wait f x (by simp [hw, hx])
        · exact ⟨j, js, he, hj⟩
    · exact h.wait f' x hx

/-! ## Counting a fork down -/

/-- A list of joins with `j` on top names fork `f` if `j` is `f`'s or the rest does. -/
private theorem namesFork_cons (j : Join) (js : List Join) (f : Nat) :
    namesFork (j :: js) f = (j.fork == f || namesFork js f) := by
  simp [namesFork, List.any_cons]

/-- Joins that do not name the fork `f` (by its id) do not name `f`. -/
private theorem namesFork_false {js : List Join} {f : Nat} (h : f ∉ js.map (·.fork)) :
    namesFork js f = false := by
  simp only [namesFork, List.any_eq_false, beq_iff_eq]
  intro x hx hxf
  exact h (hxf ▸ List.mem_map_of_mem hx)

/-- Counting fork `f` down lowers its count by one and keeps every other fork's. -/
private theorem getD_modify_sub (ib : Array Nat) (f f' : Nat) :
    (ib.modify f (· - 1))[f']?.getD 0 = if f = f' then ib[f']?.getD 0 - 1 else ib[f']?.getD 0 := by
  rw [Array.getElem?_modify]
  split
  · cases ib[f']? <;> rfl
  · rfl

/-- Dropping the top join `j` of a list lowers the number of lists naming `f` by one if `j` is
    `f`'s, and keeps it otherwise. -/
private theorem countP_drop_head {l : List (List Join)} {j : Join} {js : List Join}
    (hnd : (j :: js).map (·.fork) |>.Nodup) (f : Nat) :
    (js :: l).countP (namesFork · f) + (if j.fork = f then 1 else 0) =
      ((j :: js) :: l).countP (namesFork · f) := by
  simp only [List.map_cons, List.nodup_cons] at hnd
  simp only [List.countP_cons, namesFork_cons]
  by_cases hf : j.fork = f
  · subst hf
    simp [namesFork_false hnd.1]
  · simp [hf]

/-- A list of joins with `j` on top dropping `j` while `j`'s fork is counted down by one keeps
    the joins facts. -/
private theorem JoinsOK.drop_head {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)} {j : Join}
    {js : List Join} (h : JoinsOK w ib nodes K ((j :: js) :: G)) :
    JoinsOK w (ib.modify j.fork (· - 1)) nodes K (js :: G) := by
  have hjs : ∀ x ∈ K.map (·.1) ++ js :: G, ∀ y ∈ x,
      ∃ x' ∈ K.map (·.1) ++ (j :: js) :: G, y ∈ x' := by
    intro x hx y hy
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact ⟨x, by simp [hx], hy⟩
    · exact ⟨j :: x, by simp, List.mem_cons_of_mem _ hy⟩
    · exact ⟨x, by simp [hx], hy⟩
  have hjnd := h.nodup (j :: js) (by simp)
  obtain ⟨T, hT⟩ := h.tails
  refine ⟨by simpa using h.size, fun x hx y hy => ?_, fun x hx => ?_, fun f => ?_, ⟨T, ?_⟩,
    h.wait, h.nodesNodup, h.running, fun x hx y hy => ?_, fun x hx x' hx' y hy y' hy' => ?_,
    fun x hx x' hx' y hy y' hy' => ?_⟩
  · obtain ⟨x', hx', hy'⟩ := hjs x hx y hy; exact h.forks x' hx' y hy'
  · simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact h.nodup x (by simp [hx])
    · exact (List.nodup_cons.1 (by simpa using hjnd)).2
    · exact h.nodup x (by simp [hx])
  · have hc := h.count f
    have hd := countP_drop_head (l := K.map (·.1) ++ G) hjnd f
    rw [getD_modify_sub]
    have e1 : (K.map (·.1) ++ js :: G).countP (namesFork · f) =
        (js :: (K.map (·.1) ++ G)).countP (namesFork · f) := by
      simp [List.countP_append, List.countP_cons]; omega
    have e2 : (K.map (·.1) ++ (j :: js) :: G).countP (namesFork · f) =
        ((j :: js) :: (K.map (·.1) ++ G)).countP (namesFork · f) := by
      simp [List.countP_append, List.countP_cons]; omega
    rw [e1]; rw [e2] at hc
    split <;> rename_i hf <;> simp only [hf, ↓reduceIte] at hd <;> omega
  · intro x hx pre y r hxe
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hT x (by simp [hx]) pre y r hxe
    · exact hT (j :: x) (by simp) (j :: pre) y r (by rw [hxe]; rfl)
    · exact hT x (by simp [hx]) pre y r hxe
  · obtain ⟨x', hx', hy'⟩ := hjs x hx y hy; exact h.jnodes x' hx' y hy'
  · obtain ⟨z, hz, hyz⟩ := hjs x hx y hy
    obtain ⟨z', hz', hyz'⟩ := hjs x' hx' y' hy'
    exact h.jinj z hz z' hz' y hyz y' hyz'
  · obtain ⟨z, hz, hyz⟩ := hjs x hx y hy
    obtain ⟨z', hz', hyz'⟩ := hjs x' hx' y' hy'
    exact h.jfun z hz z' hz' y hyz y' hyz'

/-- The lists of joins of `(js, n) :: K` and `G` are those of `K` and `js :: G`, reordered. -/
private theorem joins_perm_move (K : List (List Join × Nat)) (G : List (List Join))
    (js : List Join) (n : Nat) :
    (((js, n) :: K).map (·.1) ++ G).Perm (K.map (·.1) ++ js :: G) := by
  simpa using List.perm_middle.symm

/-- A path whose joins move to the joins at no node keeps the joins facts. -/
private theorem JoinsOK.unplace {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)} {js : List Join}
    {n : Nat} (h : JoinsOK w ib nodes ((js, n) :: K) G) : JoinsOK w ib nodes K (js :: G) := by
  have hJ := joins_perm_move K G js n
  have hm : ∀ x ∈ K.map (·.1) ++ js :: G, x ∈ ((js, n) :: K).map (·.1) ++ G :=
    fun x hx => hJ.mem_iff.2 hx
  obtain ⟨T, hT⟩ := h.tails
  exact ⟨h.size, fun x hx => h.forks x (hm x hx), fun x hx => h.nodup x (hm x hx),
    fun f => hJ.countP_eq _ ▸ h.count f, ⟨T, fun x hx => hT x (hm x hx)⟩, h.wait,
    (List.nodup_cons.1 (by simpa using h.nodesNodup)).2,
    fun p hp => h.running p (List.mem_cons_of_mem _ hp), fun x hx => h.jnodes x (hm x hx),
    fun x hx x' hx' => h.jinj x (hm x hx) x' (hm x' hx'),
    fun x hx x' hx' => h.jfun x (hm x hx) x' (hm x' hx')⟩

/-- Joins at no node that move to a path at a `running` node of the tree no other path is at
    keep the joins facts. -/
private theorem JoinsOK.place {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)} {js : List Join}
    {n : Nat} (h : JoinsOK w ib nodes K (js :: G)) (hn : n < nodes.size)
    (hr : nodeStatus nodes n = .running) (hc : nodeCont nodes n = none) (hK : n ∉ K.map (·.2)) :
    JoinsOK w ib nodes ((js, n) :: K) G := by
  have hJ := (joins_perm_move K G js n).symm
  have hm : ∀ x ∈ ((js, n) :: K).map (·.1) ++ G, x ∈ K.map (·.1) ++ js :: G :=
    fun x hx => hJ.mem_iff.2 hx
  obtain ⟨T, hT⟩ := h.tails
  refine ⟨h.size, fun x hx => h.forks x (hm x hx), fun x hx => h.nodup x (hm x hx),
    fun f => hJ.countP_eq _ ▸ h.count f, ⟨T, fun x hx => hT x (hm x hx)⟩, h.wait,
    List.nodup_cons.2 ⟨hK, h.nodesNodup⟩, fun p hp => ?_, fun x hx => h.jnodes x (hm x hx),
    fun x hx x' hx' => h.jinj x (hm x hx) x' (hm x' hx'),
    fun x hx x' hx' => h.jfun x (hm x hx) x' (hm x' hx')⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨hn, hr, hc⟩
  · exact h.running p hp

/-- A path being placed that drops its top join `j`, while `j`'s fork is counted down by one,
    keeps the joins facts. -/
private theorem JoinsOK.pass {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)} {j : Join}
    {js : List Join} {n : Nat} (h : JoinsOK w ib nodes ((j :: js, n) :: K) G) :
    JoinsOK w (ib.modify j.fork (· - 1)) nodes ((js, n) :: K) G := by
  obtain ⟨hn, hr, hc⟩ := h.running _ List.mem_cons_self
  have hK : n ∉ K.map (·.2) := (List.nodup_cons.1 (by simpa using h.nodesNodup)).1
  exact h.unplace.drop_head.place hn hr hc hK

/-! ## Changing the tree -/

/-- A tree at least as large that keeps the status of the paths' nodes and the status and the
    merged continuation of the joins' nodes keeps the joins facts. -/
private theorem JoinsOK.nodes_congr {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes nodes' : Array Node} {K : List (List Join × Nat)} {G : List (List Join)}
    (h : JoinsOK w ib nodes K G) (hsz : nodes.size ≤ nodes'.size)
    (hK : ∀ p ∈ K, nodeStatus nodes' p.2 = nodeStatus nodes p.2 ∧
      nodeCont nodes' p.2 = nodeCont nodes p.2)
    (hJ : ∀ js ∈ K.map (·.1) ++ G, ∀ j ∈ js, nodeStatus nodes' j.node = nodeStatus nodes j.node ∧
      nodeCont nodes' j.node = nodeCont nodes j.node) :
    JoinsOK w ib nodes' K G := by
  refine ⟨h.size, h.forks, h.nodup, h.count, h.tails, h.wait, h.nodesNodup, fun p hp => ?_,
    fun js hjs j hj => ?_, h.jinj, h.jfun⟩
  · obtain ⟨a, b, c⟩ := h.running p hp
    exact ⟨Nat.lt_of_lt_of_le a hsz, (hK p hp).1.trans b, (hK p hp).2.trans c⟩
  · obtain ⟨a, b, c⟩ := h.jnodes js hjs j hj
    obtain ⟨d, e⟩ := hJ js hjs j hj
    exact ⟨Nat.lt_of_lt_of_le a hsz, d.trans b, e.trans c⟩

/-- A node that is not a join's node and is at no path keeps the joins facts when its status
    is set. -/
private theorem JoinsOK.setStatus {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)} {k : Nat}
    (st : NodeStatus) (h : JoinsOK w ib nodes K G) (hk : k < nodes.size)
    (hK : ∀ p ∈ K, p.2 ≠ k) (hJ : ∀ js ∈ K.map (·.1) ++ G, ∀ j ∈ js, j.node ≠ k) :
    JoinsOK w ib (setStatus nodes k st) K G :=
  h.nodes_congr (by simp [size_setStatus])
    (fun p hp => ⟨by rw [nodeStatus_setStatus _ _ _ _ hk]; simp [(hK p hp).symm],
      nodeCont_setStatus _ _ _ _⟩)
    (fun js hjs j hj => ⟨by rw [nodeStatus_setStatus _ _ _ _ hk]; simp [(hJ js hjs j hj).symm],
      nodeCont_setStatus _ _ _ _⟩)

/-- A join's node is not a path's node. -/
private theorem JoinsOK.join_ne {w : Array (List (Entry C σ))} {ib : Array Nat}
    {nodes : Array Node} {K : List (List Join × Nat)} {G : List (List Join)}
    (h : JoinsOK w ib nodes K G) {p : List Join × Nat} (hp : p ∈ K) :
    ∀ js ∈ K.map (·.1) ++ G, ∀ j ∈ js, j.node ≠ p.2 := by
  intro js hjs j hj he
  have h1 := (h.jnodes js hjs j hj).2.1
  rw [he, (h.running p hp).2.1] at h1
  cases h1

/-- Ending a path being placed: setting its node's status, with its joins kept at no node until
    its forks are counted down, keeps the joins facts. -/
private theorem jw_end {s : DState C σ} {e : Entry C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} (st : NodeStatus) (fin : Nat) (en : Array (Ended σ))
    (h : JW s (e.item :: L) G) :
    JW { s with nodes := setStatus s.nodes e.node st, finished := fin, ended := en } L
      (e.joins :: G) := by
  have h1 : JoinsOK s.waiting s.inBranches s.nodes (e.item :: (s.items ++ L)) G :=
    h.perm List.perm_middle (.refl _)
  have hne := h1.join_ne (p := e.item) List.mem_cons_self
  obtain ⟨hlt, -⟩ := h1.running _ List.mem_cons_self
  have hnK : ∀ p ∈ s.items ++ L, p.2 ≠ e.node := by
    intro p hp hpe
    have := List.nodup_cons.1 (List.map_cons .. ▸ h1.nodesNodup)
    exact this.1 (show e.node ∈ _ from hpe ▸ List.mem_map_of_mem hp)
  have h2 := h1.unplace
  exact h2.setStatus st hlt hnK (fun js hjs j hj => hne js
    ((joins_perm_move (s.items ++ L) G e.joins e.node).mem_iff.2 hjs) j hj)

/-! ## Letting a fork's waiting paths continue -/

/-- The paths still to run of `s` are those left after taking fork `f`'s waiting paths out, and
    those waiting paths. -/
private theorem items_clearFork (s : DState C σ) (f k : Nat) :
    s.items.Perm ((clearFork s f k).items ++ (s.waiting[f]?.getD []).map Entry.item) :=
  live_map_clearFork Entry.item s f k

/-- When as many paths wait at fork `f` as its count, the other paths, the paths being placed
    and the joins at no node do not name `f`. -/
private theorem JoinsOK.only {s : DState C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} {f : Nat} (k : Nat) (h : JW s L G)
    (hlen : (s.waiting[f]?.getD []).length = s.inBranches[f]?.getD 0) :
    ∀ js ∈ ((clearFork s f k).items ++ L).map (·.1) ++ G, namesFork js f = false := by
  have hP : ((s.items ++ L).map (·.1) ++ G).Perm
      ((((clearFork s f k).items ++ L).map (·.1) ++ G) ++
        (s.waiting[f]?.getD []).map (·.joins)) := by
    have := ((List.Perm.append_right L (items_clearFork s f k)).map (·.1)).append_right G
    refine this.trans ?_
    have e : ((fun x => x.1) ∘ Entry.item : Entry C σ → List Join) = (·.joins) := rfl
    simp only [List.map_append, List.map_map, e, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm.trans
      (List.Perm.of_eq (List.append_assoc _ _ _)))
  have hc := h.count f
  rw [hP.countP_eq, List.countP_append] at hc
  have hall : ((s.waiting[f]?.getD []).map (·.joins)).countP (namesFork · f) =
      (s.waiting[f]?.getD []).length := by
    rw [List.countP_eq_length.2, List.length_map]
    intro js hjs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hjs
    obtain ⟨j, r, hxj, hjf⟩ := h.wait f x hx
    rw [hxj, namesFork_cons]; simp [hjf]
  rw [hall, ← hlen] at hc
  have h0 : (((clearFork s f k).items ++ L).map (·.1) ++ G).countP (namesFork · f) = 0 := by
    omega
  intro js hjs
  exact Bool.eq_false_iff.2 fun hn => (List.countP_eq_zero.1 h0) js hjs hn

/-- A path waiting at fork `f`, with its innermost join dropped. -/
private abbrev Entry.dropItem (e : Entry C σ) : List Join × Nat := (e.joins.drop 1, e.node)

/-- Letting the paths waiting at fork `f`, as many as its count, continue unmerged with their
    innermost join dropped: the state with them taken out and `f`'s count set to zero, with them
    being placed, keeps the joins facts. -/
private theorem jw_release {s : DState C σ} {L : List (List Join × Nat)} {G : List (List Join)}
    {f : Nat} (k : Nat) (h : JW s L G)
    (hlen : (s.waiting[f]?.getD []).length = s.inBranches[f]?.getD 0) :
    JW (clearFork s f k) ((s.waiting[f]?.getD []).map Entry.dropItem ++ L) G := by
  have honly := h.only k hlen
  generalize hps : s.waiting[f]?.getD [] = ps at honly hlen
  have hwait : ∀ x ∈ ps, ∃ (j : Join) (r : List Join), x.joins = j :: r ∧ j.fork = f :=
    fun x hx => h.wait f x (hps ▸ hx)
  have hI := items_clearFork s f k
  rw [hps] at hI
  -- The paths of `s`, reordered: those left, the paths being placed, and the waiting ones.
  have h1 : JoinsOK s.waiting s.inBranches s.nodes
      (((clearFork s f k).items ++ L) ++ ps.map Entry.item) G :=
    h.perm (((List.Perm.append_right L hI).trans (by
      simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)))
      (.refl _)
  -- Every list of joins after the release is one of `s`, or the rest of one below a join of `f`.
  have hnew : ∀ js ∈ ((clearFork s f k).items ++ (ps.map Entry.dropItem ++ L)).map (·.1) ++ G,
      js ∈ (((clearFork s f k).items ++ L) ++ ps.map Entry.item).map (·.1) ++ G ∨
        ∃ j, j.fork = f ∧
          j :: js ∈ (((clearFork s f k).items ++ L) ++ ps.map Entry.item).map (·.1) ++ G := by
    intro js hjs
    simp only [List.map_append, List.mem_append, List.map_map] at hjs
    rcases hjs with (hjs | hjs | hjs) | hjs
    · exact .inl (by simp [hjs])
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hjs
      obtain ⟨j, r, hxj, hjf⟩ := hwait x hx
      refine .inr ⟨j, hjf, ?_⟩
      have hxe : j :: ((·.1) ∘ Entry.dropItem) x = x.joins := by
        simp [Function.comp, hxj]
      rw [hxe]
      simp only [List.map_append, List.mem_append, List.map_map]
      exact .inl (.inr (List.mem_map.2 ⟨x, hx, rfl⟩))
    · exact .inl (by simp [hjs])
    · exact .inl (by simp [hjs])
  have hmem : ∀ js ∈ ((clearFork s f k).items ++ (ps.map Entry.dropItem ++ L)).map (·.1) ++ G,
      ∀ y ∈ js, ∃ js' ∈ (((clearFork s f k).items ++ L) ++ ps.map Entry.item).map (·.1) ++ G,
        y ∈ js' := by
    intro js hjs y hy
    rcases hnew js hjs with h' | ⟨j, -, h'⟩
    · exact ⟨js, h', hy⟩
    · exact ⟨j :: js, h', List.mem_cons_of_mem _ hy⟩
  obtain ⟨T, hT⟩ := h1.tails
  have hsz : (clearFork s f k).waiting.size = s.waiting.size := by simp
  refine ⟨by simp [h1.size], fun js hjs y hy => ?_, fun js hjs => ?_, fun g => ?_, ⟨T, ?_⟩,
    fun f' x hx => ?_, ?_, fun p hp => ?_, fun js hjs y hy => ?_,
    fun js hjs js' hjs' y hy y' hy' => ?_, fun js hjs js' hjs' y hy y' hy' => ?_⟩
  · obtain ⟨js', h', hy'⟩ := hmem js hjs y hy
    exact hsz ▸ h1.forks js' h' y hy'
  · rcases hnew js hjs with h' | ⟨j, -, h'⟩
    · exact h1.nodup js h'
    · exact (List.nodup_cons.1 (by simpa using h1.nodup _ h')).2
  · have hc := h1.count g
    have hset : (clearFork s f k).inBranches[g]?.getD 0 =
        if f = g then 0 else s.inBranches[g]?.getD 0 := by
      show (s.inBranches.set! f 0)[g]?.getD 0 = _
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases hfg : f = g
      · subst hfg; simp only [↓reduceIte]; split <;> rfl
      · simp [hfg]
    show _ ≤ (clearFork s f k).inBranches[g]?.getD 0
    rw [hset]
    simp only [List.map_append, List.countP_append, List.map_map] at hc ⊢
    have hDI : (ps.map ((·.1) ∘ Entry.dropItem)).countP (namesFork · g) =
        if f = g then 0 else (ps.map ((·.1) ∘ Entry.item)).countP (namesFork · g) := by
      simp only [List.countP_map]
      split
      · rename_i hfg
        subst hfg
        refine List.countP_eq_zero.2 fun x hx => ?_
        obtain ⟨j, r, hxj, hjf⟩ := hwait x hx
        have hxm : x.joins ∈ (((clearFork s f k).items ++ L) ++ ps.map Entry.item).map (·.1) ++
            G := by
          simp only [List.map_append, List.mem_append, List.map_map]
          exact .inl (.inr (List.mem_map.2 ⟨x, hx, rfl⟩))
        have hnd := h1.nodup x.joins hxm
        rw [hxj] at hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [Function.comp, hxj, List.drop_succ_cons, List.drop_zero]
        rw [← hjf, namesFork_false hnd.1]; simp
      · rename_i hfg
        refine List.countP_congr fun x hx => ?_
        obtain ⟨j, r, hxj, hjf⟩ := hwait x hx
        simp only [Function.comp, hxj, List.drop_succ_cons, List.drop_zero, namesFork_cons]
        simp [hjf, hfg]
    rw [hDI]
    split
    · rename_i hfg
      subst hfg
      have hz : ∀ l : List (List Join),
          (∀ js ∈ l, js ∈ ((clearFork s f k).items ++ L).map (·.1) ++ G) →
          l.countP (namesFork · f) = 0 := fun l hl =>
        List.countP_eq_zero.2 fun js hjs => by rw [honly js (hl js hjs)]; simp
      rw [hz _ (fun js h' => by simp [h']), hz _ (fun js h' => by simp [h']),
        hz _ (fun js h' => by simp [h'])]
      exact Nat.le_refl _
    · omega
  · intro js hjs pre y r hjs'
    rcases hnew js hjs with h' | ⟨j, -, h'⟩
    · exact hT js h' pre y r hjs'
    · exact hT (j :: js) h' (j :: pre) y r (by rw [hjs']; rfl)
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hx
    split at hx
    · split at hx <;> simp at hx
    · exact h.wait f' x hx
  · have : (((clearFork s f k).items ++ (ps.map Entry.dropItem ++ L)).map (·.2)).Perm
        ((((clearFork s f k).items ++ L) ++ ps.map Entry.item).map (·.2)) := by
      simp only [List.map_append, List.map_map, List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm.trans (List.Perm.of_eq rfl))
    exact this.nodup_iff.2 h1.nodesNodup
  · simp only [List.mem_append, List.mem_map] at hp
    rcases hp with hp | (⟨x, hx, rfl⟩ | hp)
    · exact h1.running p (by simp [hp])
    · exact h1.running x.item
        (by simp only [List.mem_append, List.mem_map]; exact .inr ⟨x, hx, rfl⟩)
    · exact h1.running p (by simp [hp])
  · obtain ⟨js', h', hy'⟩ := hmem js hjs y hy
    exact h1.jnodes js' h' y hy'
  · obtain ⟨z, hz, hyz⟩ := hmem js hjs y hy
    obtain ⟨z', hz', hyz'⟩ := hmem js' hjs' y' hy'
    exact h1.jinj z hz z' hz' y hyz y' hyz'
  · obtain ⟨z, hz, hyz⟩ := hmem js hjs y hy
    obtain ⟨z', hz', hyz'⟩ := hmem js' hjs' y' hy'
    exact h1.jfun z hz z' hz' y hyz y' hyz'

/-! ## Merging -/

/-- Counting down the forks of a list of joins at no node, one by one, drops the list. -/
private theorem JoinsOK.drop_all {w : Array (List (Entry C σ))} {nodes : Array Node}
    {K : List (List Join × Nat)} {G : List (List Join)} :
    ∀ (r : List Join) (ib : Array Nat), JoinsOK w ib nodes K (r :: G) →
      JoinsOK w (r.foldl (fun l j => l.modify j.fork (· - 1)) ib) nodes K G
  | [], _, h => h.sublist (.refl _) (List.sublist_cons_self _ _)
  | j :: r, _, h => by
    simp only [List.foldl_cons]
    exact JoinsOK.drop_all r _ h.drop_head

/-- If fork `f`'s waiting paths are `a` and `b`, in either order, then both are in its waiting
    list, their joins are among the live paths' (`(s.items ++ L).map (·.1) ++ G`), and their
    innermost joins are both `f`'s, over one list of outer joins. -/
private theorem jw_waitingPair {s : DState C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} {f : Nat} (h : JW s L G) {a b : Entry C σ}
    (hab : s.waiting[f]?.getD [] = [a, b] ∨ s.waiting[f]?.getD [] = [b, a]) :
    (∀ y, y = a ∨ y = b → y ∈ s.waiting[f]?.getD []) ∧
      (∀ y, y = a ∨ y = b → y.joins ∈ (s.items ++ L).map (·.1) ++ G) ∧
      ∃ ja jb r, a.joins = ja :: r ∧ b.joins = jb :: r ∧ ja.fork = f ∧ jb.fork = f := by
  have hmemw : ∀ y, y = a ∨ y = b → y ∈ s.waiting[f]?.getD [] := by
    intro y hy; rcases hab with h' | h' <;> rcases hy with rfl | rfl <;> simp [h']
  have hlive : ∀ y, y = a ∨ y = b → y.joins ∈ (s.items ++ L).map (·.1) ++ G := by
    intro y hy
    have hyl := mem_live_of_waiting (hmemw y hy)
    simp only [List.map_append, List.mem_append, List.map_map, DState.items]
    exact .inl (.inl (List.mem_map.2 ⟨y, hyl, rfl⟩))
  obtain ⟨ja, ra, ha, hjaf⟩ := h.wait f a (hmemw a (.inl rfl))
  obtain ⟨jb, rb, hb, hjbf⟩ := h.wait f b (hmemw b (.inr rfl))
  obtain ⟨T, hT⟩ := h.tails
  have hrab : rb = ra := by
    rw [hT _ (hlive b (.inr rfl)) [] jb rb (by simp [hb]),
      hT _ (hlive a (.inl rfl)) [] ja ra (by simp [ha]), hjbf, hjaf]
  subst hrab
  exact ⟨hmemw, hlive, ja, jb, rb, ha, hb, hjaf, hjbf⟩

/-- Merging the two paths `a` and `b` waiting at fork `f`, as many as its count, into a path with
    `a`'s joins below its innermost one, at a new node `nd`: a state `t` with them taken out, the
    new node added, their nodes `joined`, the node of the innermost join `jp` of either one
    continuing at the new node and the forks below it counted down by one, with the merged path
    being placed, keeps the joins facts. -/
private theorem jw_merge {s : DState C σ} {L : List (List Join × Nat)} {G : List (List Join)}
    {f k : Nat} (h : JW s L G)
    (hlen : (s.waiting[f]?.getD []).length = s.inBranches[f]?.getD 0)
    {a b : Entry C σ} (hab : s.waiting[f]?.getD [] = [a, b] ∨ s.waiting[f]?.getD [] = [b, a])
    {jp : Join} (hjp : a.joins.head? = some jp ∨ b.joins.head? = some jp) (nd : Node)
    (hnd : nd.status = .running) (hndc : nd.cont = none) (t : DState C σ)
    (htw : t.waiting = (clearFork s f k).waiting) (htk : t.work = s.work)
    (htn : t.nodes = (setJoined (setJoined (s.nodes.push nd) a.node jp.node) b.node
      jp.node).modify jp.node fun n => { n with cont := some s.nodes.size })
    (hti : t.inBranches = (a.joins.drop 1).foldl (fun l j => l.modify j.fork (· - 1))
      (s.inBranches.set! f 0)) :
    JW t ((a.joins.drop 1, s.nodes.size) :: L) G := by
  have hr := jw_release k h hlen
  have honly := h.only k hlen
  obtain ⟨-, hlive, ja, jb, rb, ha, hb, hjaf, hjbf⟩ := jw_waitingPair h hab
  have hdr : a.joins.drop 1 = rb := by simp [ha]
  rw [hdr] at hti ⊢
  -- The path whose innermost join is `jp`.
  obtain ⟨x, hx, hxj, hjpf⟩ : ∃ x, (x = a ∨ x = b) ∧ x.joins = jp :: rb ∧ jp.fork = f := by
    rcases hjp with h' | h'
    · rw [ha] at h'; cases h'; exact ⟨a, .inl rfl, ha, hjaf⟩
    · rw [hb] at h'; cases h'; exact ⟨b, .inr rfl, hb, hjbf⟩
  have hxl := hlive x hx
  have hndx := h.nodup _ hxl
  rw [hxj] at hndx
  simp only [List.map_cons, List.nodup_cons] at hndx
  have hnda := h.nodup _ (hlive a (.inl rfl))
  rw [ha] at hnda
  simp only [List.map_cons, List.nodup_cons] at hnda
  have hraf : namesFork rb f = false := hjaf ▸ namesFork_false hnda.1
  -- The released paths `a` and `b`, in front.
  have hdrop : ∀ x, x = a ∨ x = b → x.dropItem = (rb, x.node) := by
    intro x hx; rcases hx with rfl | rfl <;> simp [Entry.dropItem, ha, hb]
  have h2 : JoinsOK (clearFork s f k).waiting (clearFork s f k).inBranches s.nodes
      ((rb, a.node) :: (rb, b.node) :: ((clearFork s f k).items ++ L)) G := by
    refine hr.perm ?_ (.refl _)
    rcases hab with h' | h' <;> rw [h'] <;>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        hdrop a (.inl rfl), hdrop b (.inr rfl)]
    · exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
    · exact (List.perm_middle.trans (List.Perm.cons _ List.perm_middle)).trans
        (List.Perm.swap _ _ _)
  obtain ⟨halt, -⟩ := h2.running _ List.mem_cons_self
  obtain ⟨hblt, -⟩ := h2.running _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnn := h2.nodesNodup
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnn
  have hneA := h2.join_ne (p := (rb, a.node)) List.mem_cons_self
  have hneB := h2.join_ne (p := (rb, b.node)) (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := h2.unplace.unplace
  -- Every list of joins left is one of `h2`'s and does not name `f`.
  have hJ3 : ∀ js ∈ ((clearFork s f k).items ++ L).map (·.1) ++ rb :: rb :: G,
      js ∈ ((rb, a.node) :: (rb, b.node) :: ((clearFork s f k).items ++ L)).map (·.1) ++ G ∧
        namesFork js f = false := by
    intro js hjs
    simp only [List.mem_append, List.mem_cons, List.map_cons] at hjs ⊢
    rcases hjs with hjs | rfl | rfl | hjs
    · exact ⟨.inl (.inr (.inr hjs)), honly js (List.mem_append_left _ hjs)⟩
    · exact ⟨.inl (.inl rfl), hraf⟩
    · exact ⟨.inl (.inl rfl), hraf⟩
    · exact ⟨.inr hjs, honly js (List.mem_append_right _ hjs)⟩
  have hjpn := h.jnodes _ hxl jp (by simp [hxj])
  have hsz1 : s.nodes.size < t.nodes.size := by
    rw [htn]; simp [setJoined]
  have h4 := h3.nodes_congr (nodes' := t.nodes) (Nat.le_of_lt hsz1) (fun p hp => ?_)
    (fun js hjs y hy => ?_)
  rotate_left
  · have hpa : p.2 ≠ a.node := fun he => hnn.1.2 (he ▸ List.mem_map_of_mem hp)
    have hpb : p.2 ≠ b.node := fun he => hnn.2.1 (he ▸ List.mem_map_of_mem hp)
    obtain ⟨hplt, hprun, -⟩ :=
      h2.running p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    have hpa' : ¬ a.node = p.2 := Ne.symm hpa
    have hpb' : ¬ b.node = p.2 := Ne.symm hpb
    have hpj : jp.node ≠ p.2 := by
      intro he; rw [← he, hjpn.2.1] at hprun; cases hprun
    refine ⟨?_, ?_⟩
    · rw [htn, nodeStatus_setCont, nodeStatus_setJoined _ _ _ _ (by simp [size_setJoined]; omega),
        nodeStatus_setJoined _ _ _ _ (by simp; omega), nodeStatus_push _ _ _ hplt]
      simp only [hpa', hpb', ↓reduceIte]
    · rw [htn, nodeCont_setCont _ _ hpj, nodeCont_setJoined, nodeCont_setJoined,
        nodeCont_push _ _ hplt]
  · obtain ⟨hjs2, hnf⟩ := hJ3 js hjs
    obtain ⟨hylt, -⟩ := h2.jnodes js hjs2 y hy
    have hya : ¬ a.node = y.node := fun he => hneA js hjs2 y hy he.symm
    have hyb : ¬ b.node = y.node := fun he => hneB js hjs2 y hy he.symm
    have hsub : ∀ js ∈ ((clearFork s f k).items ++ L).map (·.1) ++ G,
        js ∈ (s.items ++ L).map (·.1) ++ G := by
      intro js hjs
      simp only [List.map_append, List.mem_append] at hjs ⊢
      rcases hjs with (hjs | hjs) | hjs
      · exact .inl (.inl (((items_clearFork s f k).map (·.1)).mem_iff.2
          (by simp only [List.map_append]; exact List.mem_append_left _ hjs)))
      · exact .inl (.inr hjs)
      · exact .inr hjs
    have hyj : jp.node ≠ y.node := by
      intro he
      have hyin : ∃ js' ∈ (s.items ++ L).map (·.1) ++ G, y ∈ js' ∧ namesFork js' f = false ∨
          y ∈ rb := by
        simp only [List.mem_append, List.mem_cons] at hjs
        rcases hjs with hjs | rfl | rfl | hjs
        · exact ⟨js, hsub js (List.mem_append_left _ hjs), .inl ⟨hy, hnf⟩⟩
        · exact ⟨_, hlive a (.inl rfl), .inr hy⟩
        · exact ⟨_, hlive a (.inl rfl), .inr hy⟩
        · exact ⟨js, hsub js (List.mem_append_right _ hjs), .inl ⟨hy, hnf⟩⟩
      obtain ⟨js', hjs', hy'⟩ := hyin
      rcases hy' with ⟨hy', hnf'⟩ | hy'
      · have hf := h.jinj _ hxl js' hjs' jp (by simp [hxj]) y hy' he
        have : namesFork js' f = true := by
          simp only [namesFork, List.any_eq_true, beq_iff_eq]
          exact ⟨y, hy', hf ▸ hjpf⟩
        rw [hnf'] at this; cases this
      · have hf := h.jinj _ hxl _ hxl jp (by simp [hxj]) y (by simp [hxj, hy']) he
        exact hndx.1 (by rw [hf]; exact List.mem_map_of_mem hy')
    refine ⟨?_, ?_⟩
    · rw [htn, nodeStatus_setCont, nodeStatus_setJoined _ _ _ _ (by simp [size_setJoined]; omega),
        nodeStatus_setJoined _ _ _ _ (by simp; omega), nodeStatus_push _ _ _ hylt]
      simp only [hya, hyb, ↓reduceIte]
    · rw [htn, nodeCont_setCont _ _ hyj, nodeCont_setJoined, nodeCont_setJoined,
        nodeCont_push _ _ hylt]
  have h5 := (JoinsOK.drop_all rb _ h4).place (n := s.nodes.size) hsz1 ?_ ?_ ?_
  rotate_left
  · rw [htn, nodeStatus_setCont, nodeStatus_setJoined _ _ _ _ (by simp [size_setJoined]; omega),
      nodeStatus_setJoined _ _ _ _ (by simp; omega), nodeStatus_push_self]
    have h1 : ¬ b.node = s.nodes.size := by omega
    have h2 : ¬ a.node = s.nodes.size := by omega
    simp only [h1, h2, ↓reduceIte, hnd]
  · have hjs : jp.node ≠ s.nodes.size := by omega
    rw [htn, nodeCont_setCont _ _ hjs, nodeCont_setJoined, nodeCont_setJoined]
    unfold nodeCont; simp [hndc]
  · intro hm
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
    obtain ⟨hplt, -⟩ := h2.running p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    omega
  have hti' : (rb.foldl (fun l j => l.modify j.fork (· - 1)) (clearFork s f k).inBranches) =
      t.inBranches := hti.symm
  have hitems : t.items = (clearFork s f k).items := by
    simp only [DState.items, DState.live, htw, htk]
  show JoinsOK t.waiting t.inBranches t.nodes (t.items ++ (rb, s.nodes.size) :: L) G
  rw [hitems, htw, ← hti']
  exact h5.perm List.perm_middle.symm (.refl _)

/-! ## A step -/

/-- What opening a join does: the paths still to run and the tree stay; every fork the path is
    inside counts the outcomes beyond the first; and either every outcome keeps the path's joins
    and the waiting table stays, or the step has two outcomes, a new fork is added (numbered by
    the table's size, at the path's node, with no waiting paths and count two), and each outcome
    has the new fork's join on top of the path's joins. -/
private theorem openJoin_cases (sh : ProcBodyShape scfg C) (s : DState C σ) (e : Entry C σ)
    (outs : Outcomes C) :
    (openJoin sh s e outs).1.live = s.live ∧ (openJoin sh s e outs).1.nodes = s.nodes ∧
      (((∀ side, (openJoin sh s e outs).2 side = e.joins) ∧
          (openJoin sh s e outs).1.waiting = s.waiting ∧
          (openJoin sh s e outs).1.inBranches =
            e.joins.foldl (fun l j => l.modify j.fork (· + (outs.length - 1))) s.inBranches) ∨
        (outs.length = 2 ∧ (openJoin sh s e outs).1.waiting = s.waiting.push [] ∧
          (openJoin sh s e outs).1.inBranches =
            (e.joins.foldl (fun l j => l.modify j.fork (· + (outs.length - 1)))
              s.inBranches).push 2 ∧
          ∀ side, ∃ J : Join, (openJoin sh s e outs).2 side = J :: e.joins ∧
            J.fork = s.inBranches.size ∧ J.node = e.node)) := by
  unfold openJoin
  dsimp only
  split
  · exact ⟨rfl, rfl, .inl ⟨fun _ => rfl, rfl, rfl⟩⟩
  · split
    · rename_i g site hg _
      refine ⟨by simp [DState.live], rfl, .inr ⟨forkGuard_length hg, rfl, rfl, fun side =>
        ⟨_, rfl, by rw [size_foldl_modify], rfl⟩⟩⟩
    · exact ⟨rfl, rfl, .inl ⟨fun _ => rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, rfl, .inl ⟨fun _ => rfl, rfl, rfl⟩⟩

/-- The joins `openJoin` gives a step's outcomes: the path's joins, or one new join record,
    with each outcome's side, on top of them. -/
private theorem openJoin_joins (sh : ProcBodyShape scfg C) (s : DState C σ) (e : Entry C σ)
    (outs : Outcomes C) :
    (openJoin sh s e outs).2 = (fun _ => e.joins) ∨
      ∃ J0 : Join, ∀ side, (openJoin sh s e outs).2 side = { J0 with side := side } :: e.joins := by
  unfold openJoin
  dsimp only
  split
  · exact .inl rfl
  · split
    · rename_i g site _ _
      refine .inr ⟨{ fork := _, site := site, side := true, node := e.node, guard := g,
                     basePcLen := e.st.pc.length, baseChoices := e.st.choices.length,
                     baseNext := e.st.next }, fun _ => rfl⟩
    · exact .inl rfl
    · exact .inl rfl

/-- Adding `d` to the count of each fork of a list of joins with distinct forks in the table
    adds `d` to those forks' counts and keeps every other count. -/
private theorem getD_foldl_modify_add (d : Nat) :
    ∀ (js : List Join) (ib : Array Nat), (js.map (·.fork)).Nodup →
      (∀ j ∈ js, j.fork < ib.size) → ∀ g,
      (js.foldl (fun l j => l.modify j.fork (· + d)) ib)[g]?.getD 0 =
        ib[g]?.getD 0 + (if g ∈ js.map (·.fork) then d else 0)
  | [], ib, _, _, g => by simp
  | j :: js, ib, hnd, hlt, g => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [getD_foldl_modify_add d js _ hnd.2 (fun j' hj' => by
      simpa using hlt j' (List.mem_cons_of_mem _ hj')) g]
    rw [Array.getElem?_modify]
    have hj := hlt j List.mem_cons_self
    by_cases hg : j.fork = g
    · subst hg
      have : j.fork ∉ js.map (·.fork) := hnd.1
      simp [this, Array.getElem?_eq_getElem hj]
    · simp only [hg, ↓reduceIte, List.map_cons, List.mem_cons]
      by_cases hm : g ∈ js.map (·.fork)
      · simp [hm]
      · simp [hm, Ne.symm hg]

/-- What putting a step's outcomes in the tree does, for the joins facts: the tree grows, there
    is one target per outcome, the status and the merged continuation of every other node and the
    merged continuation of the path's node stay, the targets' nodes are distinct; and either the
    step has one outcome, which stays at the path's node with its status, or the path's node is
    `forked` and every target is at a new `running` node with no merged continuation. -/
private theorem placeInTree_joins (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (he : e.node < nodes.size) :
    nodes.size ≤ (placeInTree nodes e outs).1.size ∧
      (placeInTree nodes e outs).2.length = outs.length ∧
      (∀ k < nodes.size, k ≠ e.node →
        nodeStatus (placeInTree nodes e outs).1 k = nodeStatus nodes k ∧
          nodeCont (placeInTree nodes e outs).1 k = nodeCont nodes k) ∧
      nodeCont (placeInTree nodes e outs).1 e.node = nodeCont nodes e.node ∧
      ((placeInTree nodes e outs).2.map (·.2.2.1)).Nodup ∧
      ((outs.length = 1 ∧ nodeStatus (placeInTree nodes e outs).1 e.node = nodeStatus nodes e.node ∧
          ∀ t ∈ (placeInTree nodes e outs).2, t.2.2.1 = e.node) ∨
        (nodeStatus (placeInTree nodes e outs).1 e.node = .forked ∧
          ∀ t ∈ (placeInTree nodes e outs).2, nodes.size ≤ t.2.2.1 ∧
            t.2.2.1 < (placeInTree nodes e outs).1.size ∧
            nodeStatus (placeInTree nodes e outs).1 t.2.2.1 = .running ∧
            nodeCont (placeInTree nodes e outs).1 t.2.2.1 = none)) := by
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      ns.size ≤ r.1.size ∧ r.2.length = ts.length + l.length ∧
        (∀ k < ns.size, nodeStatus r.1 k = nodeStatus ns k ∧ nodeCont r.1 k = nodeCont ns k) ∧
        ((ts.map (·.2.2.1)).Nodup → (∀ t ∈ ts, t.2.2.1 < ns.size) →
          (r.2.map (·.2.2.1)).Nodup) ∧
        (∀ t ∈ r.2, t ∈ ts ∨ (ns.size ≤ t.2.2.1 ∧ t.2.2.1 < r.1.size ∧
          nodeStatus r.1 t.2.2.1 = .running ∧ nodeCont r.1 t.2.2.1 = none)) := by
    intro l
    induction l with
    | nil => intro ns ts; exact ⟨Nat.le_refl _, by simp, fun _ _ => ⟨rfl, rfl⟩, fun h _ => h,
        fun t ht => .inl ht⟩
    | cons x l ih =>
      intro ns ts
      rw [List.foldl_cons]
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (addObls (ns.push
          { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1), startPc := x.1.2.pc,
            startDefs := x.1.2.defs }) ns.size x.1.2.segment)
        (ts ++ [(x.1.1, x.1.2, ns.size, x.2 == 0)])
      have hsz : (addObls (ns.push
          { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1), startPc := x.1.2.pc,
            startDefs := x.1.2.defs }) ns.size x.1.2.segment).size = ns.size + 1 := by
        simp [addObls]
      have i1' := i1
      rw [hsz] at i1'
      refine ⟨Nat.le_trans (Nat.le_succ _) i1', i2.trans (by simp; omega), fun k hk => ?_,
        fun hnd hlt => i4 ?_ ?_,
        fun t ht => ?_⟩
      · obtain ⟨a, b⟩ := i3 k (by omega)
        rw [a, b, nodeStatus_addObls, nodeCont_addObls, nodeStatus_push _ _ _ hk,
          nodeCont_push _ _ hk]
        exact ⟨rfl, rfl⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨hnd, by simp, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        have := hlt t ht
        omega
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact Nat.lt_of_lt_of_le (hlt t ht) (by omega)
        · simp only [List.mem_singleton] at ht; subst ht; simp; omega
      · rcases i5 t ht with ht' | h'
        · rcases List.mem_append.1 ht' with ht' | ht'
          · exact .inl ht'
          · simp only [List.mem_singleton] at ht'
            subst ht'
            refine .inr ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) i1', ?_, ?_⟩
            · obtain ⟨a, -⟩ := i3 ns.size (by omega)
              rw [a, nodeStatus_addObls, nodeStatus_push_self]
            · obtain ⟨-, b⟩ := i3 ns.size (by omega)
              rw [b, nodeCont_addObls]
              unfold nodeCont; simp
        · exact .inr ⟨by omega, h'.2.1, h'.2.2⟩
  unfold placeInTree
  split
  · rename_i o st
    refine ⟨by simp [addObls], rfl, fun k _ _ => ⟨nodeStatus_addObls .., nodeCont_addObls ..⟩,
      nodeCont_addObls .., by simp, .inl ⟨rfl, nodeStatus_addObls .., fun t ht => ?_⟩⟩
    simp only [List.mem_singleton] at ht; subst ht; rfl
  · obtain ⟨i1, i2, i3, i4, i5⟩ := hfold outs.zipIdx (setStatus nodes e.node .forked) []
    have hss : (setStatus nodes e.node .forked).size = nodes.size := size_setStatus ..
    refine ⟨hss ▸ i1, by simpa using i2, fun k hk hke => ?_, ?_, i4 (by simp) (by simp),
      .inr ⟨?_, fun t ht => ?_⟩⟩
    · obtain ⟨a, b⟩ := i3 k (hss ▸ hk)
      rw [a, b, nodeStatus_setStatus _ _ _ _ he, nodeCont_setStatus]
      simp [Ne.symm hke]
    · obtain ⟨-, b⟩ := i3 e.node (hss ▸ he)
      rw [b, nodeCont_setStatus]
    · obtain ⟨a, -⟩ := i3 e.node (hss ▸ he)
      rw [a, nodeStatus_setStatus _ _ _ _ he]
      simp
    · rcases i5 t ht with ht' | h'
      · cases ht'
      · exact ⟨hss ▸ h'.1, h'.2⟩

/-- Joins name fork `g` when one of them is `g`'s. -/
private theorem namesFork_iff (js : List Join) (g : Nat) :
    namesFork js g = true ↔ g ∈ js.map (·.fork) := by
  simp only [namesFork, List.any_eq_true, beq_iff_eq, List.mem_map]

/-- Among lists that all are `js`, every one names `g` if `js` does, and none
    otherwise. -/
private theorem countP_const {α : Type} (l : List α) (js : List Join) (F : α → List Join)
    (hF : ∀ a ∈ l, F a = js) (g : Nat) :
    (l.map F).countP (namesFork · g) = if namesFork js g then l.length else 0 := by
  rw [List.countP_map]
  split
  · rename_i h
    exact List.countP_eq_length.2 fun a ha => by simp [Function.comp, hF a ha, h]
  · rename_i h
    exact List.countP_eq_zero.2 fun a ha => by simp [Function.comp, hF a ha, h]

/-- A step of a path being placed, with at least one outcome: opening its join (`openJoin`) and
    putting its outcomes in the tree (`placeInTree`), with the targets being placed with their
    joins and nodes, keeps the joins facts. -/
private theorem jw_step (sh : ProcBodyShape scfg C) {s : DState C σ} {e : Entry C σ}
    {L : List (List Join × Nat)} {G : List (List Join)} (outs : Outcomes C) (hne : outs ≠ [])
    (h : JW s (e.item :: L) G) :
    JW { (openJoin sh s e outs).1 with
          nodes := (placeInTree (openJoin sh s e outs).1.nodes e outs).1 }
      ((placeInTree (openJoin sh s e outs).1.nodes e outs).2.map
        (fun t => ((openJoin sh s e outs).2 t.2.2.2, t.2.2.1)) ++ L) G := by
  have h1 : JoinsOK s.waiting s.inBranches s.nodes (e.item :: (s.items ++ L)) G :=
    h.perm List.perm_middle (.refl _)
  obtain ⟨helt, herun, hecont⟩ := h1.running _ List.mem_cons_self
  have hnn := h1.nodesNodup
  simp only [List.map_cons, List.nodup_cons] at hnn
  have heJ : e.joins ∈ (e.item :: (s.items ++ L)).map (·.1) ++ G := by simp
  have henod := h1.nodup _ heJ
  have hefk := h1.forks _ heJ
  have hjne := h1.join_ne (p := e.item) List.mem_cons_self
  obtain ⟨hlive, hnodes, hoj⟩ := openJoin_cases sh s e outs
  have hrec := openJoin_joins sh s e outs
  rw [hnodes]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := placeInTree_joins s.nodes e outs helt
  generalize openJoin sh s e outs = oj at hlive hnodes hoj hrec
  generalize placeInTree s.nodes e outs = pt at p1 p2 p3 p4 p5 p6
  obtain ⟨s3, mk⟩ := oj
  obtain ⟨nodes', targets⟩ := pt
  dsimp only at hlive hnodes hoj hrec p1 p2 p3 p4 p5 p6 ⊢
  have hitems : ({ s3 with nodes := nodes' } : DState C σ).items = s.items := by
    simp only [DState.items]; rw [show ({ s3 with nodes := nodes' } : DState C σ).live = s3.live
      from rfl, hlive]
  show JoinsOK s3.waiting s3.inBranches nodes'
    (({ s3 with nodes := nodes' } : DState C σ).items ++
      (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)) G
  rw [hitems]
  -- The facts of the paths of `s` in the tree after the step.
  have hK0 : ∀ p ∈ s.items ++ L, p.2 < s.nodes.size ∧ p.2 ≠ e.node ∧
      nodeStatus nodes' p.2 = .running ∧ nodeCont nodes' p.2 = none := by
    intro p hp
    obtain ⟨a, b, c⟩ := h1.running p (List.mem_cons_of_mem _ hp)
    have hne' : p.2 ≠ e.node := fun he => hnn.1 (he ▸ List.mem_map_of_mem hp)
    obtain ⟨d, f⟩ := p3 p.2 a hne'
    exact ⟨a, hne', d.trans b, f.trans c⟩
  -- The targets' facts in the new tree.
  have hT : ∀ t ∈ targets, t.2.2.1 < nodes'.size ∧ nodeStatus nodes' t.2.2.1 = .running ∧
      nodeCont nodes' t.2.2.1 = none ∧ t.2.2.1 ∉ (s.items ++ L).map (·.2) := by
    intro t ht
    rcases p6 with ⟨_, hst, hte⟩ | ⟨_, hte⟩
    · rw [hte t ht]
      exact ⟨Nat.lt_of_lt_of_le helt p1, hst.trans herun, p4.trans hecont, hnn.1⟩
    · obtain ⟨a, b, c, d⟩ := hte t ht
      refine ⟨b, c, d, fun hm => ?_⟩
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
      have := (hK0 p hp).1
      omega
  -- The nodes of the joins of `s` in the tree after the step.
  have hJ0 : ∀ js ∈ (e.item :: (s.items ++ L)).map (·.1) ++ G, ∀ j ∈ js,
      nodeStatus nodes' j.node = nodeStatus s.nodes j.node ∧
        nodeCont nodes' j.node = nodeCont s.nodes j.node := by
    intro js hjs j hj
    exact p3 j.node (h1.jnodes js hjs j hj).1 (hjne js hjs j hj)
  have hnodup :
      ((s.items ++ (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)).map (·.2)).Nodup := by
    have hperm : ((s.items ++ (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)).map (·.2)).Perm
        (targets.map (·.2.2.1) ++ (s.items ++ L).map (·.2)) := by
      simp only [List.map_append, List.map_map]
      exact (List.Perm.append_left _ (List.perm_append_comm)).trans (by
        simp only [← List.append_assoc]
        exact List.perm_append_comm.trans (by simp only [List.append_assoc]; exact .refl _))
    refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨p5, hnn.2, ?_⟩)
    intro a ha b hb hab
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact (hT t ht).2.2.2 (hab ▸ hb)
  -- Lists of joins: those of `s`, and the targets'.
  have hperm :
      ((s.items ++ (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)).map (·.1) ++ G).Perm
      (((s.items ++ L).map (·.1) ++ G) ++ targets.map (fun t => mk t.2.2.2)) := by
    simp only [List.map_append, List.map_map, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine List.perm_append_comm.trans ?_
    simp only [List.append_assoc]
    exact List.Perm.of_eq rfl
  have hold : ∀ js ∈ (s.items ++ L).map (·.1) ++ G,
      js ∈ (e.item :: (s.items ++ L)).map (·.1) ++ G := by
    intro js hjs; simp only [List.map_cons, List.cons_append, List.mem_cons]; exact .inr hjs
  have hcls : ∀ js ∈
      (s.items ++ (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)).map (·.1) ++ G,
      js ∈ (s.items ++ L).map (·.1) ++ G ∨ ∃ t ∈ targets, js = mk t.2.2.2 := by
    intro js hjs
    rcases List.mem_append.1 (hperm.mem_iff.1 hjs) with h' | h'
    · exact .inl h'
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h'
      exact .inr ⟨t, ht, rfl⟩
  have hoc : ∀ g, (if namesFork e.joins g then 1 else 0) +
      ((s.items ++ L).map (·.1) ++ G).countP (namesFork · g) ≤ s.inBranches[g]?.getD 0 := by
    intro g
    have hc := h1.count g
    simp only [List.map_cons, List.cons_append, List.countP_cons] at hc
    by_cases hg : namesFork e.joins g = true
    · simp only [hg, ↓reduceIte] at hc ⊢; omega
    · simp only [hg, ↓reduceIte, Bool.false_eq_true] at hc ⊢; omega
  have hbig : ∀ g, s.waiting.size ≤ g →
      ((s.items ++ L).map (·.1) ++ G).countP (namesFork · g) = 0 ∧ namesFork e.joins g = false := by
    intro g hg
    refine ⟨List.countP_eq_zero.2 fun js hjs hn => ?_, Bool.eq_false_iff.2 fun hn => ?_⟩
    · obtain ⟨j, hj, hjf⟩ := List.mem_map.1 ((namesFork_iff js g).1 hn)
      have := h1.forks js (hold js hjs) j hj
      omega
    · obtain ⟨j, hj, hjf⟩ := List.mem_map.1 ((namesFork_iff _ g).1 hn)
      have := hefk j hj
      omega
  have hn1 : 1 ≤ outs.length := by
    cases outs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  obtain ⟨T, hTt⟩ := h1.tails
  rcases hoj with ⟨hmk, hw3, hib3⟩ | ⟨hlen2, hw3, hib3, hmk⟩
  · -- Every outcome keeps the path's joins.
    have hcls' : ∀ js ∈
        (s.items ++ (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)).map (·.1) ++ G,
        js ∈ (e.item :: (s.items ++ L)).map (·.1) ++ G := by
      intro js hjs
      rcases hcls js hjs with h' | ⟨t, _, rfl⟩
      · exact hold js h'
      · rw [hmk]; exact heJ
    have hsz3 : s3.inBranches.size = s.inBranches.size := by rw [hib3, size_foldl_modify]
    refine ⟨by rw [hw3, hsz3]; exact h1.size,
      fun js hjs j hj => hw3 ▸ h1.forks js (hcls' js hjs) j hj,
      fun js hjs => h1.nodup js (hcls' js hjs), fun g => ?_,
      ⟨T, fun js hjs => hTt js (hcls' js hjs)⟩, hw3 ▸ h1.wait, hnodup, fun p hp => ?_,
      fun js hjs j hj => ?_, fun js hjs js' hjs' => h1.jinj js (hcls' js hjs) js' (hcls' js' hjs'),
      fun js hjs js' hjs' => h1.jfun js (hcls' js hjs) js' (hcls' js' hjs')⟩
    · rw [hperm.countP_eq, List.countP_append, hib3,
        getD_foldl_modify_add _ _ _ henod (fun j hj => h1.size ▸ hefk j hj),
        countP_const targets e.joins (fun t => mk t.2.2.2) (fun t _ => hmk _), p2]
      have hc := hoc g
      by_cases hg : namesFork e.joins g
      · have hm := (namesFork_iff _ g).1 hg
        simp only [hg, hm, ↓reduceIte] at hc ⊢
        omega
      · have hm : g ∉ e.joins.map (·.fork) := fun hm => hg ((namesFork_iff _ g).2 hm)
        simp only [hg, hm, ↓reduceIte, Bool.false_eq_true] at hc ⊢
        omega
    · rcases List.mem_append.1 hp with hp | hp
      · exact ⟨Nat.lt_of_lt_of_le (hK0 p (List.mem_append_left _ hp)).1 p1,
          (hK0 p (List.mem_append_left _ hp)).2.2⟩
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        exact ⟨(hT t ht).1, (hT t ht).2.1, (hT t ht).2.2.1⟩
      · exact ⟨Nat.lt_of_lt_of_le (hK0 p (List.mem_append_right _ hp)).1 p1,
          (hK0 p (List.mem_append_right _ hp)).2.2⟩
    · obtain ⟨a, b, c⟩ := h1.jnodes js (hcls' js hjs) j hj
      obtain ⟨d, f⟩ := hJ0 js (hcls' js hjs) j hj
      exact ⟨Nat.lt_of_lt_of_le a p1, d.trans b, f.trans c⟩
  · -- A new fork's join on top of the path's joins.
    have hF : s.inBranches.size = s.waiting.size := h1.size.symm
    have hfk : nodeStatus nodes' e.node = .forked := by
      rcases p6 with ⟨h1', _⟩ | ⟨h2', _⟩
      · omega
      · exact h2'
    have hcls2 : ∀ js ∈
        (s.items ++ (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)).map (·.1) ++ G,
        js ∈ (e.item :: (s.items ++ L)).map (·.1) ++ G ∨
          ∃ J : Join, js = J :: e.joins ∧ J.fork = s.waiting.size ∧ J.node = e.node ∧
            ∃ side, mk side = J :: e.joins := by
      intro js hjs
      rcases hcls js hjs with h' | ⟨t, _, rfl⟩
      · exact .inl (hold js h')
      · obtain ⟨J, hJ, hJf, hJn⟩ := hmk t.2.2.2
        exact .inr ⟨J, hJ, hF ▸ hJf, hJn, t.2.2.2, hJ⟩
    have hel : ∀ js ∈
        (s.items ++ (targets.map (fun t => (mk t.2.2.2, t.2.2.1)) ++ L)).map (·.1) ++ G,
        ∀ y ∈ js, (∃ js' ∈ (e.item :: (s.items ++ L)).map (·.1) ++ G, y ∈ js') ∨
          (y.fork = s.waiting.size ∧ y.node = e.node ∧ ∃ side, mk side = y :: e.joins) := by
      intro js hjs y hy
      rcases hcls2 js hjs with h' | ⟨J, rfl, hJf, hJn, hsd⟩
      · exact .inl ⟨js, h', hy⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr ⟨hJf, hJn, hsd⟩
        · exact .inl ⟨e.joins, heJ, hy⟩
    have hct : ∀ g, (targets.map (fun t => mk t.2.2.2)).countP (namesFork · g) =
        if g = s.waiting.size then targets.length
        else if namesFork e.joins g then targets.length else 0 := by
      intro g
      rw [List.countP_map]
      split
      · rename_i hg
        refine List.countP_eq_length.2 fun t _ => ?_
        obtain ⟨J, hJ, hJf, -⟩ := hmk t.2.2.2
        simp only [Function.comp, hJ, namesFork_cons, hF ▸ hJf, hg, beq_self_eq_true,
          Bool.true_or]
      · rename_i hg
        have hc : ∀ t ∈ targets, namesFork (mk t.2.2.2) g = namesFork e.joins g := by
          intro t _
          obtain ⟨J, hJ, hJf, -⟩ := hmk t.2.2.2
          rw [hJ, namesFork_cons]
          have : (J.fork == g) = false := by simp [hF ▸ hJf, Ne.symm hg]
          simp [this]
        split
        · rename_i hn
          exact List.countP_eq_length.2 fun t ht => by simp [Function.comp, hc t ht, hn]
        · rename_i hn
          exact List.countP_eq_zero.2 fun t ht => by simp [Function.comp, hc t ht, hn]
    have hfsz : (e.joins.foldl (fun l j => l.modify j.fork (· + (outs.length - 1)))
        s.inBranches).size = s.waiting.size := by rw [size_foldl_modify, hF]
    refine ⟨by rw [hw3, hib3]; simp [hfsz], fun js hjs y hy => ?_, fun js hjs => ?_,
      fun g => ?_, ⟨fun x => if x = s.waiting.size then e.joins else T x, ?_⟩,
      fun f' x hx => ?_, hnodup, fun p hp => ?_, fun js hjs y hy => ?_,
      fun js hjs js' hjs' y hy y' hy' => ?_, fun js hjs js' hjs' y hy y' hy' => ?_⟩
    · rw [hw3, Array.size_push]
      rcases hel js hjs y hy with ⟨js', h', hy'⟩ | ⟨hyf, -⟩
      · have := h1.forks js' h' y hy'; omega
      · omega
    · rcases hcls2 js hjs with h' | ⟨J, rfl, hJf, -⟩
      · exact h1.nodup js h'
      · refine List.nodup_cons.2 ⟨fun hm => ?_, henod⟩
        obtain ⟨j, hj, hjf⟩ := List.mem_map.1 hm
        have hjf' : j.fork = J.fork := hjf
        have := hefk j hj
        omega
    · rw [hperm.countP_eq, List.countP_append, hib3, hct g, Array.getElem?_push, hfsz]
      have hoc' := hoc g
      by_cases hg : g = s.waiting.size
      · subst hg
        simp only [↓reduceIte, Option.getD_some, (hbig _ (Nat.le_refl _)).1]
        rw [p2, hlen2]
        omega
      · simp only [hg, ↓reduceIte]
        rw [getD_foldl_modify_add _ _ _ henod (fun j hj => h1.size ▸ hefk j hj)]
        by_cases hn : namesFork e.joins g
        · have hm := (namesFork_iff _ g).1 hn
          simp only [hn, hm, ↓reduceIte] at hoc' ⊢
          rw [p2, hlen2]
          omega
        · have hm : g ∉ e.joins.map (·.fork) := fun hm => hn ((namesFork_iff _ g).2 hm)
          simp only [hn, hm, ↓reduceIte, Bool.false_eq_true] at hoc' ⊢
          omega
    · intro js hjs pre y r hjs'
      rcases hcls2 js hjs with h' | ⟨J, rfl, hJf, -⟩
      · have hyf : y.fork ≠ s.waiting.size := by
          have := h1.forks js h' y (by rw [hjs']; simp)
          omega
        simp only [hyf, ↓reduceIte]
        exact hTt js h' pre y r hjs'
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hjs'
          obtain ⟨rfl, rfl⟩ := hjs'
          simp [hJf]
        | cons x pre =>
          simp only [List.cons_append, List.cons.injEq] at hjs'
          have hyf : y.fork ≠ s.waiting.size := by
            have := hefk y (by rw [hjs'.2]; simp)
            omega
          simp only [hyf, ↓reduceIte]
          exact hTt _ heJ pre y r hjs'.2
    · rw [hw3, Array.getElem?_push] at hx
      split at hx
      · simp at hx
      · exact h1.wait f' x hx
    · rcases List.mem_append.1 hp with hp | hp
      · exact ⟨Nat.lt_of_lt_of_le (hK0 p (List.mem_append_left _ hp)).1 p1,
          (hK0 p (List.mem_append_left _ hp)).2.2⟩
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        exact ⟨(hT t ht).1, (hT t ht).2.1, (hT t ht).2.2.1⟩
      · exact ⟨Nat.lt_of_lt_of_le (hK0 p (List.mem_append_right _ hp)).1 p1,
          (hK0 p (List.mem_append_right _ hp)).2.2⟩
    · rcases hel js hjs y hy with ⟨js', h', hy'⟩ | ⟨-, hyn, -⟩
      · obtain ⟨a, b, c⟩ := h1.jnodes js' h' y hy'
        obtain ⟨d, f⟩ := hJ0 js' h' y hy'
        exact ⟨Nat.lt_of_lt_of_le a p1, d.trans b, f.trans c⟩
      · rw [hyn]
        exact ⟨Nat.lt_of_lt_of_le helt p1, hfk, p4.trans hecont⟩
    · intro hyy
      rcases hel js hjs y hy with ⟨z, hz, hyz⟩ | ⟨hyf, hyn, -⟩ <;>
        rcases hel js' hjs' y' hy' with ⟨z', hz', hyz'⟩ | ⟨hyf', hyn', -⟩
      · exact h1.jinj z hz z' hz' y hyz y' hyz' hyy
      · exact absurd (hyy.trans hyn') (hjne z hz y hyz)
      · exact absurd (hyy.symm.trans hyn) (hjne z' hz' y' hyz')
      · exact hyf.trans hyf'.symm
    · intro hyy
      rcases hel js hjs y hy with ⟨z, hz, hyz⟩ | ⟨hyf, -, sd, hsd⟩ <;>
        rcases hel js' hjs' y' hy' with ⟨z', hz', hyz'⟩ | ⟨hyf', -, sd', hsd'⟩
      · exact h1.jfun z hz z' hz' y hyz y' hyz' hyy
      · have := h1.forks z hz y hyz; omega
      · have := h1.forks z' hz' y' hyz'; omega
      · rcases hrec with hc | ⟨J0, hJ0⟩
        · rw [hc] at hsd
          exact absurd (congrArg List.length hsd) (by simp)
        · rw [hJ0] at hsd hsd'
          obtain ⟨rfl, -⟩ := List.cons.inj hsd
          obtain ⟨rfl, -⟩ := List.cons.inj hsd'
          rfl

/-! ## The loop -/

/-- Taking the first path off the worklist makes it a path being placed. -/
private theorem jw_pop {s : DState C σ} {e : Entry C σ} {rest : List (Entry C σ)}
    {L : List (List Join × Nat)} {G : List (List Join)} (hw : s.work = e :: rest)
    (h : JW s L G) : JW { s with work := rest } (e.item :: L) G := by
  have hi : s.items = e.item :: ({ s with work := rest } : DState C σ).items := by
    simp [DState.items, DState.live, hw]
  show JoinsOK s.waiting s.inBranches s.nodes
    (({ s with work := rest } : DState C σ).items ++ e.item :: L) G
  have h' : JoinsOK s.waiting s.inBranches s.nodes (s.items ++ L) G := h
  rw [hi] at h'
  exact h'.perm List.perm_middle.symm (.refl _)

/-- Putting every waiting path back on the worklist with no joins keeps the joins facts. -/
private theorem jw_releaseWaiting {s : DState C σ} (h : JW s [] []) :
    JW (releaseWaiting s) [] [] := by
  have hfold : ∀ (l : List (Entry C σ)) (t : DState C σ),
      (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).work =
          l.reverse.map (fun p => { p with joins := [] }) ++ t.work ∧
        (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).waiting =
          t.waiting ∧
        (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).inBranches =
          t.inBranches ∧
        (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).nodes =
          t.nodes := by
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
  have hnil : ((s.waiting.map (fun _ => ([] : List (Entry C σ)))).toList).flatten = [] := by
    simp only [Array.toList_map]
    induction s.waiting.toList <;> simp_all
  let W : List (List Join × Nat) :=
    s.waiting.toList.flatten.reverse.map (fun p => (([] : List Join), p.node))
  let K : List (List Join × Nat) :=
    s.work.map Entry.item ++ s.waiting.toList.flatten.map Entry.item
  have hitems : (releaseWaiting s).items = W ++ s.work.map Entry.item := by
    simp only [releaseWaiting, DState.items, DState.live]
    rw [h1, h2]
    simp only [hnil, List.append_nil, List.map_append, List.map_map, W]
    rfl
  have h0 : JoinsOK s.waiting s.inBranches s.nodes K [] := by
    have hold : s.items ++ [] = K := by simp [DState.items, DState.live, K]
    rwa [JW, hold] at h
  have hcls : ∀ js ∈ (W ++ s.work.map Entry.item).map (·.1) ++ [],
      js = [] ∨ js ∈ K.map (·.1) ++ [] := by
    intro js hjs
    simp only [List.append_nil, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp, W, K] at hjs ⊢
    rcases hjs with ⟨p, _, rfl⟩ | ⟨p, hp, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨p, hp, rfl⟩)
  have hnodes : ((W ++ s.work.map Entry.item).map (·.2)).Perm (K.map (·.2)) := by
    simp only [List.map_append, List.map_map, W, K]
    refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
    exact ((List.reverse_perm _).map _).trans (List.Perm.of_eq rfl)
  obtain ⟨T, hT⟩ := h0.tails
  have hw : (releaseWaiting s).waiting = s.waiting.map (fun _ => []) := by
    simp only [releaseWaiting]; exact h2
  have hib : (releaseWaiting s).inBranches = s.inBranches := by
    simp only [releaseWaiting]; exact h3
  have hn : (releaseWaiting s).nodes = s.nodes := by
    simp only [releaseWaiting]; exact h4
  show JoinsOK (releaseWaiting s).waiting (releaseWaiting s).inBranches (releaseWaiting s).nodes
    ((releaseWaiting s).items ++ []) []
  rw [hw, hib, hn, hitems]
  refine ⟨by simp [h0.size], fun js hjs j hj => ?_, fun js hjs => ?_, fun g => ?_,
    ⟨T, fun js hjs pre j r he => ?_⟩, fun f x hx => ?_, ?_, fun p hp => ?_, fun js hjs j hj => ?_,
    fun js hjs js' hjs' j hj j' hj' => ?_, fun js hjs js' hjs' j hj j' hj' => ?_⟩
  · rcases hcls js (by simpa using hjs) with rfl | h'
    · cases hj
    · simpa using h0.forks js h' j hj
  · rcases hcls js (by simpa using hjs) with rfl | h'
    · simp
    · exact h0.nodup js h'
  · refine Nat.le_trans ?_ (h0.count g)
    simp only [List.append_nil, List.map_append, List.map_map, List.countP_append, W, K]
    have : (s.waiting.toList.flatten.reverse.map
        ((·.1) ∘ fun p => (([] : List Join), p.node))).countP
        (namesFork · g) = 0 := List.countP_eq_zero.2 fun js hjs => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hjs; simp [namesFork]
    omega
  · rcases hcls js (by simpa using hjs) with rfl | h'
    · simp at he
    · exact hT js h' pre j r he
  · simp only [Array.getElem?_map] at hx
    cases hf : s.waiting[f]? <;> simp [hf] at hx
  · simpa using hnodes.nodup_iff.2 h0.nodesNodup
  · have hm : p.2 ∈ K.map (·.2) :=
      hnodes.mem_iff.1 (List.mem_map_of_mem (by simpa using hp))
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
    rw [← hqe]
    exact h0.running q hq
  · rcases hcls js (by simpa using hjs) with rfl | h'
    · cases hj
    · exact h0.jnodes js h' j hj
  · rcases hcls js (by simpa using hjs) with rfl | h'
    · cases hj
    rcases hcls js' (by simpa using hjs') with rfl | h''
    · cases hj'
    exact h0.jinj js h' js' h'' j hj j' hj'
  · rcases hcls js (by simpa using hjs) with rfl | h'
    · cases hj
    rcases hcls js' (by simpa using hjs') with rfl | h''
    · cases hj'
    exact h0.jfun js h' js' h'' j hj j' hj'

/-- The start: one path, at the root, with no joins. -/
private theorem jw_start (start : Entry C σ) (hj : start.joins = []) :
    JW ({ work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
          next := start.st.next } : DState C σ) [] [] := by
  let s0 : DState C σ :=
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
  have hi : s0.items = [([], 0)] := by
    simp [s0, DState.items, DState.live, hj]
  show JoinsOK #[] #[] #[{ parent := none, cond := none }] (_ ++ []) []
  rw [hi]
  have hm : ∀ js ∈ ([(([] : List Join), 0)] ++ ([] : List (List Join × Nat))).map
      (fun p : List Join × Nat => p.1) ++ ([] : List (List Join)), js = [] := by simp
  refine ⟨rfl, fun js hjs j hj => ?_, fun js hjs => ?_, fun g => ?_,
    ⟨fun _ => [], fun js hjs pre j r he => ?_⟩, fun f x hx => by simp at hx, by simp,
    fun p hp => ?_, fun js hjs j hj => ?_, fun js hjs _ _ j hj => ?_,
    fun js hjs _ _ j hj => ?_⟩
  · rw [hm js hjs] at hj; cases hj
  · rw [hm js hjs]; simp
  · simp [namesFork]
  · rw [hm js hjs] at he; simp at he
  · simp only [List.append_nil, List.mem_singleton] at hp
    subst hp
    simp [nodeStatus, nodeCont]
  · rw [hm js hjs] at hj; cases hj
  · rw [hm js hjs] at hj; cases hj
  · rw [hm js hjs] at hj; cases hj

/-! ## Keeping the tree -/

/-- The tree `b` extends the tree `a`: it has at least as many nodes, and each node of `a` is
    in `b` with the same parent and obligations, the same status and `Node.joinedAt` unless it
    is `running`, and the same merged continuation once it has one. -/
private structure TreeExtends (a b : Array Node) : Prop where
  size : a.size ≤ b.size
  keep : ∀ (k : Nat) (n : Node), a[k]? = some n → ∃ n' : Node, b[k]? = some n' ∧
    n'.parent = n.parent ∧
    n'.obls = n.obls ∧ (n.status ≠ .running → n'.status = n.status ∧ n'.joinedAt = n.joinedAt) ∧
    (n.cont.isSome → n'.cont = n.cont)

/-- A tree extends itself. -/
private theorem TreeExtends.refl (a : Array Node) : TreeExtends a a :=
  ⟨Nat.le_refl _, fun _ n h => ⟨n, h, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩

/-- `TreeExtends` is transitive. -/
private theorem TreeExtends.trans {a b c : Array Node} (h₁ : TreeExtends a b)
    (h₂ : TreeExtends b c) : TreeExtends a c := by
  refine ⟨Nat.le_trans h₁.size h₂.size, fun k n hk => ?_⟩
  obtain ⟨n', h', p1, o1, s1, c1⟩ := h₁.keep k n hk
  obtain ⟨n'', h'', p2, o2, s2, c2⟩ := h₂.keep k n' h'
  refine ⟨n'', h'', p2.trans p1, o2.trans o1, fun hs => ?_, fun hc => ?_⟩
  · have h2 := s2 (by rw [(s1 hs).1]; exact hs)
    exact ⟨h2.1.trans (s1 hs).1, h2.2.trans (s1 hs).2⟩
  · rw [c2 (by rw [c1 hc]; exact hc), c1 hc]

/-- Adding a node extends the tree. -/
private theorem treeExtends_push (a : Array Node) (nd : Node) : TreeExtends a (a.push nd) := by
  refine ⟨by simp, fun k n hk => ⟨n, ?_, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩
  have hlt : k < a.size := (Array.getElem?_eq_some_iff.1 hk).1
  rw [Array.getElem?_push_lt hlt]
  exact (Array.getElem?_eq_getElem hlt).symm.trans hk

/-- Setting the status of a `running` node extends the tree. -/
private theorem treeExtends_setStatus (a : Array Node) (k : Nat) (st : NodeStatus)
    (hk : nodeStatus a k = .running) : TreeExtends a (setStatus a k st) := by
  refine ⟨by simp [size_setStatus], fun i n hi => ?_⟩
  unfold setStatus
  by_cases hik : k = i
  · subst hik
    refine ⟨{ n with status := st }, by simp [Array.getElem?_modify, hi], rfl, rfl, fun hs => ?_,
      fun _ => rfl⟩
    unfold nodeStatus at hk; rw [hi] at hk; exact absurd hk hs
  · exact ⟨n, by simp [Array.getElem?_modify, hik, hi], rfl, rfl, fun _ => ⟨rfl, rfl⟩,
      fun _ => rfl⟩

/-- Setting the merged continuation of a node that has none extends the tree. -/
private theorem treeExtends_setCont (a : Array Node) (k c : Nat) (hk : nodeCont a k = none) :
    TreeExtends a (a.modify k fun n => { n with cont := some c }) := by
  refine ⟨by simp, fun i n hi => ?_⟩
  by_cases hik : k = i
  · subst hik
    refine ⟨{ n with cont := some c }, by simp [Array.getElem?_modify, hi], rfl, rfl,
      fun _ => ⟨rfl, rfl⟩, fun hc => ?_⟩
    unfold nodeCont at hk; rw [hi] at hk
    have hk' : n.cont = none := hk
    rw [hk'] at hc; cases hc
  · exact ⟨n, by simp [Array.getElem?_modify, hik, hi], rfl, rfl, fun _ => ⟨rfl, rfl⟩,
      fun _ => rfl⟩

/-- Marking a `running` node `joined` extends the tree. -/
private theorem treeExtends_setJoined (a : Array Node) (k f : Nat)
    (hk : nodeStatus a k = .running) : TreeExtends a (setJoined a k f) := by
  refine ⟨by simp [size_setJoined], fun i n hi => ?_⟩
  rw [getElem?_setJoined, hi]
  by_cases hik : k = i
  · subst hik
    refine ⟨{ n with status := .joined, joinedAt := some f }, by simp, rfl, rfl, fun hs => ?_,
      fun _ => rfl⟩
    unfold nodeStatus at hk; rw [hi] at hk; exact absurd hk hs
  · exact ⟨n, by simp [hik], rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Merging the two paths `a` and `b` waiting at fork `f` extends the tree: their nodes are
    `running` and distinct, and the node of either one's innermost join has no merged
    continuation. -/
private theorem merge_treeExtends {s : DState C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} {f : Nat} (h : JW s L G) {a b : Entry C σ}
    (hab : s.waiting[f]?.getD [] = [a, b] ∨ s.waiting[f]?.getD [] = [b, a])
    {jp : Join} (hjp : a.joins.head? = some jp ∨ b.joins.head? = some jp) (nd : Node) :
    TreeExtends s.nodes ((setJoined (setJoined (s.nodes.push nd) a.node jp.node) b.node
      jp.node).modify jp.node fun n => { n with cont := some s.nodes.size }) := by
  have hmemw : ∀ x, x = a ∨ x = b → x.item ∈ s.items ++ L := by
    intro x hx
    have : x ∈ s.waiting[f]?.getD [] := by
      rcases hab with h' | h' <;> rcases hx with rfl | rfl <;> simp [h']
    exact List.mem_append_left _ (List.mem_map_of_mem (mem_live_of_waiting this))
  obtain ⟨hal, har, -⟩ := h.running _ (hmemw a (.inl rfl))
  obtain ⟨hbl, hbr, -⟩ := h.running _ (hmemw b (.inr rfl))
  have hab' : a.node ≠ b.node := by
    have hnd : (s.items.map (·.2)).Nodup :=
      (List.sublist_append_left _ _ |>.map _ |>.nodup (by simpa using h.nodesNodup))
    have hp := ((items_clearFork s f 0).map (·.2)).nodup_iff.1 hnd
    have hw : (((s.waiting[f]?.getD []).map Entry.item).map (·.2)).Nodup :=
      (List.nodup_append.1 (by simpa using hp)).2.1
    rcases hab with h' | h' <;> rw [h'] at hw <;>
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_false_eq_true, List.nodup_nil, and_true] at hw
    · exact hw
    · exact Ne.symm hw
  obtain ⟨x, hx, hjx⟩ : ∃ x, (x = a ∨ x = b) ∧ jp ∈ x.joins := by
    rcases hjp with h' | h'
    · exact ⟨a, .inl rfl, List.mem_of_mem_head? h'⟩
    · exact ⟨b, .inr rfl, List.mem_of_mem_head? h'⟩
  obtain ⟨hjl, -, hjc⟩ := h.jnodes x.joins
    (List.mem_append_left _ (List.mem_map.2 ⟨x.item, hmemw x hx, rfl⟩)) jp hjx
  refine (((treeExtends_push _ nd).trans (treeExtends_setJoined _ _ _ ?_)).trans
    (treeExtends_setJoined _ _ _ ?_)).trans (treeExtends_setCont _ _ _ ?_)
  · rw [nodeStatus_push _ _ _ hal]; exact har
  · rw [nodeStatus_setJoined (s.nodes.push nd) a.node jp.node b.node
      (by have : a.node < s.nodes.size := hal; simp only [Array.size_push]; omega),
      nodeStatus_push _ _ _ hbl]
    simp only [hab', ↓reduceIte]; exact hbr
  · rw [nodeCont_setJoined, nodeCont_setJoined, nodeCont_push _ _ hjl]; exact hjc

/-! ## Placing paths -/

/-- Passing a path's top join `j`: counting `j`'s fork down by one, with the path being placed
    with the rest of its joins. -/
private theorem jw_pass {s : DState C σ} {e : Entry C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} {j : Join} {js : List Join} (he : e.joins = j :: js)
    (h : JW s (e.item :: L) G) :
    JW { s with inBranches := s.inBranches.modify j.fork (· - 1) }
      ({ e with joins := js }.item :: L) G := by
  have h1 : JoinsOK s.waiting s.inBranches s.nodes ((j :: js, e.node) :: (s.items ++ L)) G := by
    have := h.perm List.perm_middle (.refl _)
    simpa [Entry.item, he] using this
  have h2 := h1.pass
  show JoinsOK s.waiting (s.inBranches.modify j.fork (· - 1)) s.nodes
    (s.items ++ (js, e.node) :: L) G
  exact h2.perm List.perm_middle.symm (.refl _)

/-- A placement that consumes the path being placed `it e`: from a state with it being placed,
    the result keeps the joins facts, and extends the tree. -/
private def PlaceJ (gf : DState C σ → Entry C σ → DState C σ)
    (it : Entry C σ → List Join × Nat) : Prop :=
  ∀ s e L G, JW s (it e :: L) G → JW (gf s e) L G ∧ TreeExtends s.nodes (gf s e).nodes

/-- Folding a placement over paths being placed consumes them. -/
private theorem foldl_placeJ {gf : DState C σ → Entry C σ → DState C σ}
    {it : Entry C σ → List Join × Nat} (hg : PlaceJ gf it) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ) (L : List (List Join × Nat))
      (G : List (List Join)), JW s (ps.map it ++ L) G →
      JW (ps.foldl gf s) L G ∧ TreeExtends s.nodes (ps.foldl gf s).nodes
  | [], s, _, _, h => ⟨h, .refl _⟩
  | p :: ps, s, L, G, h => by
    obtain ⟨h1, t1⟩ := hg s p _ G h
    obtain ⟨h2, t2⟩ := foldl_placeJ hg ps (gf s p) L G h1
    exact ⟨h2, t1.trans t2⟩

/-- Placing the path being placed (`JW`) keeps the joins facts and extends the tree, and so does
    letting a fork's paths continue. -/
private theorem loopKeeps_jw (R : Run scfg C σ) :
    LoopKeeps R (fun s e t => ∀ L G, JW s (e.item :: L) G → JW t L G ∧ TreeExtends s.nodes t.nodes)
      (fun s t => ∀ L G, JW s L G → JW t L G ∧ TreeExtends s.nodes t.nodes) where
  push _ _ _ _ _ h := ⟨jw_push_work h, .refl _⟩
  pushNoJoins _ _ _ _ h := ⟨jw_push_clear h, .refl _⟩
  wait s e j _ _ hj _ hJ L G h :=
    hJ L G (jw_wait h (h.forks e.joins (by simp [Entry.item]) j (by simp [hj])) hj rfl)
  pass _ _ _ _ _ _ hj _ _ hJ hP L G h :=
    let ⟨h2, t2⟩ := hJ _ G (jw_pass hj h)
    let ⟨h3, t3⟩ := hP L G h2
    ⟨h3, t2.trans t3⟩
  stay _ _ _ h := ⟨h, .refl _⟩
  release s f _ _ hlen hP L G h :=
    foldl_placeJ (fun t e L G h => hP t { e with joins := e.joins.drop 1 } L G h) _ _ _ _
      (jw_release (s.waitingCount - (s.waiting[f]?.getD []).length) h hlen)
  merge s f n jp a b m d u n' hlen hab hjp' _ _ hmb hP L G h := by
    have hja := mergeBranches_joins hmb
    refine (fun H => ⟨H.1, (merge_treeExtends h hab hjp' _).trans H.2⟩) (hP _ _ L G ?_)
    show JW _ ((m.joins, s.nodes.size) :: L) G
    rw [hja]
    exact jw_merge (k := 0) h hlen hab hjp' _ rfl rfl _ rfl rfl rfl
      (by simp only [joinedState, hja])

/-- Letting the paths waiting at fork `f` continue, merged or not, keeps the joins facts and the
    tree. -/
private theorem joinBranchesF_jw {R : Run scfg C σ} (n : Nat) (s : DState C σ) (f : Nat)
    (L : List (List Join × Nat)) (G : List (List Join)) (h : JW s L G) :
    JW (joinBranchesF R n s f) L G ∧ TreeExtends s.nodes (joinBranchesF R n s f).nodes :=
  joinBranchesF_keeps (loopKeeps_jw R) n s f L G h

/-- Placing a path keeps the joins facts and the tree. -/
private theorem placeF_jw {R : Run scfg C σ} (n : Nat) : PlaceJ (placeF R n) Entry.item :=
  fun s e L G h => placeF_keeps (loopKeeps_jw R) n s e L G h

/-- Counting down the forks of an ended path's joins, one by one, letting their waiting paths
    continue, keeps the joins facts and the tree. -/
private theorem foldl_join_jw {R : Run scfg C σ} (m : Nat) :
    ∀ (js : List Join) (s : DState C σ) (L : List (List Join × Nat)) (G : List (List Join)),
      JW s L (js :: G) →
      JW (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s) L G ∧
      TreeExtends s.nodes (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s).nodes
  | [], _, _, _, h => ⟨h.sublist (.refl _) (List.sublist_cons_self _ _), .refl _⟩
  | j :: js, s, L, G, h => by
    rw [List.foldl_cons]
    obtain ⟨h1, t1⟩ := joinBranchesF_jw m
      { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork L (js :: G) h.drop_head
    obtain ⟨h2, t2⟩ := foldl_join_jw m js _ L G h1
    exact ⟨h2, t1.trans t2⟩

/-- Ending a path being placed keeps the joins facts and the tree. -/
private theorem endPath_jw {R : Run scfg C σ} (s : DState C σ) (e : Entry C σ)
    (status : NodeStatus) (L : List (List Join × Nat)) (G : List (List Join))
    (h : JW s (e.item :: L) G) :
    JW (endPath R s e status) L G ∧ TreeExtends s.nodes (endPath R s e status).nodes := by
  unfold endPath
  obtain ⟨h1, t1⟩ := foldl_join_jw _ e.joins _ L G (jw_end status _ _ h)
  have hr : nodeStatus s.nodes e.node = .running :=
    (h.running e.item (List.mem_append_right _ List.mem_cons_self)).2.1
  exact ⟨h1, (treeExtends_setStatus _ _ _ hr).trans t1⟩

/-- Placing an outcome with joins `joins` at node `i`, being placed, keeps the joins facts and
    the tree. -/
private theorem placeOutcome_jw {R : Run scfg C σ} (s : DState C σ) (e : Entry C σ) (b : Nat)
    (joins : List Join) (o : Out C) (st : PathState) (i : Nat) (client : σ)
    (regions : List OpenRegion) (L : List (List Join × Nat)) (G : List (List Join))
    (h : JW s ((joins, i) :: L) G) :
    JW (placeOutcome R s e b joins o st i client regions) L G ∧
      TreeExtends s.nodes (placeOutcome R s e b joins o st i client regions).nodes := by
  unfold placeOutcome
  split
  · split
    · exact endPath_jw _ _ _ L G h
    · exact placeF_jw _ _ _ L G h
  · exact endPath_jw _ _ _ L G h

/-- Placing a target of a step, being placed with its joins and node, keeps the joins facts and
    the tree. -/
private theorem placeTarget_jw {R : Run scfg C σ} (e : Entry C σ) (b : Nat) (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid : Nat) (t : Out C × PathState × Nat × Bool)
    (u : DState C σ) (L : List (List Join × Nat)) (G : List (List Join))
    (h : JW u ((mkJoin t.2.2.2, t.2.2.1) :: L) G) :
    JW (placeTarget R e b outs mkJoin rid t u) L G ∧
      TreeExtends u.nodes (placeTarget R e b outs mkJoin rid t u).nodes := by
  obtain ⟨o, st, i, side⟩ := t
  unfold placeTarget
  dsimp only
  split
  · split <;> exact placeOutcome_jw _ _ _ _ _ _ _ _ _ L G h
  · split <;> exact placeOutcome_jw _ _ _ _ _ _ _ _ _ L G h

/-- Placing a step's targets, being placed with their joins and nodes, keeps the joins facts and
    the tree. -/
private theorem foldr_jw {R : Run scfg C σ} (e : Entry C σ) (b : Nat) (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid : Nat) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ)
      (L : List (List Join × Nat)) (G : List (List Join)),
      JW u (T.map (fun t => (mkJoin t.2.2.2, t.2.2.1)) ++ L) G →
      JW (T.foldr (placeTarget R e b outs mkJoin rid) u) L G ∧
        TreeExtends u.nodes (T.foldr (placeTarget R e b outs mkJoin rid) u).nodes
  | [], _, _, _, h => ⟨h, .refl _⟩
  | t :: T, u, L, G, h => by
    rw [List.foldr_cons]
    obtain ⟨h1, t1⟩ := foldr_jw e b outs mkJoin rid T u _ G (h.perm (List.Perm.append_left _
      (by simp only [List.map_cons, List.cons_append]; exact List.perm_middle.symm)) (.refl _))
    obtain ⟨h2, t2⟩ := placeTarget_jw e b outs mkJoin rid t _ L G h1
    exact ⟨h2, t1.trans t2⟩

/-- Advancing a path being placed keeps the joins facts. -/
private theorem stepPath_jw {R : Run scfg C σ} (s : DState C σ) (e : Entry C σ)
    (L : List (List Join × Nat)) (G : List (List Join)) (h : JW s (e.item :: L) G) :
    JW (stepPath R s e) L G := by
  unfold stepPath
  split
  · exact (endPath_jw _ _ _ L G h).1
  · split
    · exact (endPath_jw _ _ _ L G h).1
    · rename_i b _
      dsimp only
      split
      · exact (endPath_jw _ _ _ L G h).1
      · rename_i hne
        have hne' : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next) ≠ [] :=
          fun h' => hne (by rw [h']; rfl)
        exact (foldr_jw e b _ _ _ _ _ L G
          (jw_step R.sh (s := recordStep R s e _) _ hne' h)).1

/-! ## Ways through the tree -/

/-- A way through the tree `nodes` from the root to node `i`. `os` are the obligations of the
    nodes on it, root's first, each node's in the order it holds them; `stk` are the forks it
    has entered and not left, innermost first. A way steps from a `forked` node to one of its
    children, entering that fork, or from a node `joined` at a fork on `stk` (`Node.joinedAt`)
    to the node where that fork's branches merged (`Node.cont`), leaving that fork and every
    fork entered after it. -/
inductive Way (nodes : Array Node) : Nat → List Obl → List Nat → Prop
  | root {n : Node} : nodes[0]? = some n → Way nodes 0 n.obls.toList []
  | child {f c : Nat} {os : List Obl} {stk : List Nat} {nf n : Node} : Way nodes f os stk →
      nodes[f]? = some nf → nf.status = .forked → nodes[c]? = some n → n.parent = some f →
      Way nodes c (os ++ n.obls.toList) (f :: stk)
  | merge {a f i : Nat} {os : List Obl} {stk₁ stk : List Nat} {na nf n : Node} :
      Way nodes a os (stk₁ ++ f :: stk) → nodes[a]? = some na → na.status = .joined →
      na.joinedAt = some f → nodes[f]? = some nf → nf.cont = some i → nodes[i]? = some n →
      Way nodes i (os ++ n.obls.toList) stk

/-- A way through a tree is one through every tree that extends it. -/
private theorem Way.extend {nodes nodes' : Array Node} (ht : TreeExtends nodes nodes') {i : Nat}
    {os : List Obl} {stk : List Nat} (h : Way nodes i os stk) : Way nodes' i os stk := by
  induction h with
  | root hn =>
    obtain ⟨n', h', -, ho, -, -⟩ := ht.keep _ _ hn
    rw [← ho]; exact .root h'
  | child _ hf hfs hc hp ih =>
    obtain ⟨nf', hf', -, -, hs, -⟩ := ht.keep _ _ hf
    obtain ⟨n', hc', hp', ho, -, -⟩ := ht.keep _ _ hc
    rw [← ho]
    exact .child ih hf' (by rw [(hs (by rw [hfs]; intro h; cases h)).1, hfs]) hc' (hp'.trans hp)
  | merge _ ha has haj hf hfc hi ih =>
    obtain ⟨na', ha', -, -, hs, -⟩ := ht.keep _ _ ha
    obtain ⟨nf', hf', -, -, -, hc⟩ := ht.keep _ _ hf
    obtain ⟨n', hi', -, ho, -, -⟩ := ht.keep _ _ hi
    have hs' := hs (by rw [has]; intro h; cases h)
    rw [← ho]
    exact .merge ih ha' (by rw [hs'.1, has]) (by rw [hs'.2, haj]) hf'
      (by rw [hc (by rw [hfc]; rfl), hfc]) hi'

/-- Adding obligations to a `running` node keeps every way, and extends the obligations of a way
    to that node with them, oldest first. -/
private theorem Way.add_obls {nodes : Array Node} {k : Nat} (seg : List Obl)
    (hk : nodeStatus nodes k = .running) {i : Nat} {os : List Obl} {stk : List Nat}
    (h : Way nodes i os stk) :
    Way (addObls nodes k seg) i (if i = k then os ++ seg.reverse else os) stk := by
  have hne : ∀ f nf, nodes[f]? = some nf → nf.status ≠ .running → f ≠ k := by
    intro f nf hf hs he
    subst he
    unfold nodeStatus at hk; rw [hf] at hk; exact hs hk
  have hget : ∀ c n, nodes[c]? = some n → ∃ n', (addObls nodes k seg)[c]? = some n' ∧
      n'.parent = n.parent ∧ n'.status = n.status ∧ n'.cont = n.cont ∧ n'.joinedAt = n.joinedAt ∧
      n'.obls.toList = (if c = k then n.obls.toList ++ seg.reverse else n.obls.toList) := by
    intro c n hc
    rw [getElem?_addObls, hc]
    by_cases hkc : k = c
    · subst hkc; simp
    · simp [hkc, Ne.symm hkc]
  induction h with
  | root hn =>
    obtain ⟨n', h', -, -, -, -, ho⟩ := hget _ _ hn
    have hr := Way.root h'
    rw [ho] at hr
    by_cases h0 : (0 : Nat) = k <;> simp only [h0, ↓reduceIte] at hr ⊢ <;> exact hr
  | @child f c os stk nf n hw hf hfs hc hp ih =>
    have hfk : f ≠ k := hne f nf hf (by rw [hfs]; intro h; cases h)
    simp only [hfk, ↓reduceIte] at ih
    obtain ⟨nf', hf', -, hs, -, -, -⟩ := hget _ _ hf
    obtain ⟨n', hc', hp', -, -, -, ho⟩ := hget _ _ hc
    have hr := Way.child ih hf' (hs.trans hfs) hc' (hp'.trans hp)
    rw [ho] at hr
    by_cases hck : c = k <;> simp only [hck, ↓reduceIte, List.append_assoc] at hr ⊢ <;>
      exact hr
  | @merge a f i os stk₁ stk na nf n hw ha has haj hf hfc hi ih =>
    have hak : a ≠ k := hne a na ha (by rw [has]; intro h; cases h)
    simp only [hak, ↓reduceIte] at ih
    obtain ⟨na', ha', -, hs, -, hj, -⟩ := hget _ _ ha
    obtain ⟨nf', hf', -, -, hc, -, -⟩ := hget _ _ hf
    obtain ⟨n', hi', -, -, -, -, ho⟩ := hget _ _ hi
    have hr := Way.merge ih ha' (hs.trans has) (hj.trans haj) hf' (hc.trans hfc) hi'
    rw [ho] at hr
    by_cases hik : i = k <;> simp only [hik, ↓reduceIte, List.append_assoc] at hr ⊢ <;>
      exact hr

/-- Every obligation on a way through a tree is an obligation of some node of the tree. -/
theorem Way.mem_node {nodes : Array Node} {i : Nat} {os : List Obl} {stk : List Nat}
    (h : Way nodes i os stk) :
    ∀ o ∈ os, ∃ (j : Nat) (n : Node), nodes[j]? = some n ∧ o ∈ n.obls.toList := by
  induction h with
  | root hn => exact fun o ho => ⟨0, _, hn, ho⟩
  | child _ _ _ hc _ ih =>
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact ih o ho
    · exact ⟨_, _, hc, ho⟩
  | merge _ _ _ _ _ _ hi ih =>
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact ih o ho
    · exact ⟨_, _, hi, ho⟩

/-- Every obligation on a way through a result's tree is one of the result's obligations. -/
theorem Way.mem_obligations {r : Result} {i : Nat} {os : List Obl} {stk : List Nat}
    (h : Way r.nodes i os stk) : ∀ o ∈ os, o ∈ r.obligations :=
  fun o ho =>
    let ⟨_, _, hj, hn⟩ := h.mem_node o ho
    Result.mem_obligations_of_node hj hn

/-- Adding a node with obligations extends the tree. -/
private theorem treeExtends_push_addObls (a : Array Node) (nd : Node) (os : List Obl) :
    TreeExtends a (addObls (a.push nd) a.size os) := by
  refine ⟨by simp [addObls], fun k n hk => ⟨n, ?_, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩
  have hlt : k < a.size := (Array.getElem?_eq_some_iff.1 hk).1
  have hne : a.size ≠ k := Nat.ne_of_gt hlt
  rw [getElem?_addObls]
  simp only [hne, ↓reduceIte]
  rw [Array.getElem?_push_lt hlt]
  exact (Array.getElem?_eq_getElem hlt).symm.trans hk

/-- Adding `os` to the node added last appends `os`, reversed, to its obligations. -/
private theorem getElem?_addObls_push (a : Array Node) (nd : Node) (os : List Obl) :
    (addObls (a.push nd) a.size os)[a.size]? =
      some { nd with obls := nd.obls ++ os.reverse.toArray } := by
  rw [getElem?_addObls]; simp

/-- Putting several outcomes in the tree extends it, makes the path's node `forked`, and puts each
    target at a node whose parent is the path's node and whose obligations are the target's,
    oldest first. -/
private theorem placeInTree_way (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (he : e.node < nodes.size) (hr : nodeStatus nodes e.node = .running)
    (h1 : ∀ x, outs ≠ [x]) :
    TreeExtends nodes (placeInTree nodes e outs).1 ∧
      (∃ nf, (placeInTree nodes e outs).1[e.node]? = some nf ∧ nf.status = .forked) ∧
      ∀ t ∈ (placeInTree nodes e outs).2, ∃ n, (placeInTree nodes e outs).1[t.2.2.1]? = some n ∧
        n.parent = some e.node ∧ n.obls.toList = t.2.1.segment.reverse := by
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      TreeExtends ns r.1 ∧
        ((∀ t ∈ ts, ∃ n, ns[t.2.2.1]? = some n ∧ n.parent = some e.node ∧
            n.obls.toList = t.2.1.segment.reverse) →
          ∀ t ∈ r.2, ∃ n, r.1[t.2.2.1]? = some n ∧ n.parent = some e.node ∧
            n.obls.toList = t.2.1.segment.reverse) := by
    intro l
    induction l with
    | nil => intro ns ts; exact ⟨.refl _, fun h => h⟩
    | cons x l ih =>
      intro ns ts
      rw [List.foldl_cons]
      obtain ⟨i1, i2⟩ := ih (addObls (ns.push
          { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1), startPc := x.1.2.pc,
            startDefs := x.1.2.defs }) ns.size x.1.2.segment)
        (ts ++ [(x.1.1, x.1.2, ns.size, x.2 == 0)])
      have hg := treeExtends_push_addObls ns
        { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1), startPc := x.1.2.pc,
          startDefs := x.1.2.defs } x.1.2.segment
      refine ⟨hg.trans i1, fun hts => i2 fun t ht => ?_⟩
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨n, hn, hp, ho⟩ := hts t ht
        obtain ⟨n', hn', hp', ho', -, -⟩ := hg.keep _ _ hn
        exact ⟨n', hn', hp'.trans hp, by rw [ho']; exact ho⟩
      · simp only [List.mem_singleton] at ht
        subst ht
        exact ⟨_, getElem?_addObls_push _ _ _, rfl, by simp⟩
  unfold placeInTree
  split
  · rename_i o st; exact absurd rfl (h1 (o, st))
  · obtain ⟨i1, i2⟩ := hfold outs.zipIdx (setStatus nodes e.node .forked) []
    have h0 := treeExtends_setStatus nodes e.node .forked hr
    refine ⟨h0.trans i1, ?_, i2 (fun t ht => by cases ht)⟩
    have hn : ∃ n, nodes[e.node]? = some n := ⟨_, Array.getElem?_eq_getElem he⟩
    obtain ⟨n, hn⟩ := hn
    have hs : (setStatus nodes e.node .forked)[e.node]? = some { n with status := .forked } := by
      unfold setStatus; rw [Array.getElem?_modify]; simp [hn]
    obtain ⟨n', hn', -, -, hst, -⟩ := i1.keep _ _ hs
    exact ⟨n', hn', (hst (by intro h; cases h)).1⟩

/-! ## Ways through a run's steps -/

/-- A tree that keeps another keeps the status of each node that is not `running`. -/
private theorem TreeExtends.status {a b : Array Node} (h : TreeExtends a b) {k : Nat}
    (hk : nodeStatus a k ≠ .running) : nodeStatus b k = nodeStatus a k := by
  unfold nodeStatus at hk ⊢
  cases hn : a[k]? with
  | none => rw [hn] at hk; exact absurd rfl hk
  | some n =>
    rw [hn] at hk
    obtain ⟨n', hn', -, -, hs, -⟩ := h.keep k n hn
    rw [hn']
    exact congrArg (Option.getD · .running) (congrArg some (hs hk).1)

/-- A node whose status is not `running` is in the tree, with that status. -/
private theorem node_of_status {nodes : Array Node} {k : Nat} {st : NodeStatus}
    (h : nodeStatus nodes k = st) (hst : st ≠ .running) :
    ∃ n, nodes[k]? = some n ∧ n.status = st := by
  unfold nodeStatus at h
  cases hn : nodes[k]? with
  | none => rw [hn] at h; exact absurd h.symm hst
  | some n => rw [hn] at h; exact ⟨n, rfl, h⟩

/-- A node with a merged continuation is in the tree, with that continuation. -/
private theorem node_of_cont {nodes : Array Node} {k i : Nat} (h : nodeCont nodes k = some i) :
    ∃ n, nodes[k]? = some n ∧ n.cont = some i := by
  unfold nodeCont at h
  cases hn : nodes[k]? with
  | none => rw [hn] at h; cases h
  | some n => rw [hn] at h; exact ⟨n, rfl, h⟩

/-- The two paths a merge at the join `j` merges: `a` on the fork's then-branch and `b` on its
    else-branch, each with a join of the fork on top of one list of outer joins, the two joins one
    record but for their side, and `j` one of them. -/
def MergeJoins (j : Join) (a b : Entry C σ) : Prop :=
  ∃ ja jb r, a.joins = ja :: r ∧ b.joins = jb :: r ∧ ja = { jb with side := ja.side } ∧
    ja.side = true ∧ jb.side = false ∧ (j = ja ∨ j = jb)

/-- The two paths `a` and `b` agree outside the environment a merge replaces: putting one
    environment at the join in each configuration gives one configuration. -/
@[expose] def JoinAgree (sh : ProcBodyShape scfg C) (a b : Entry C σ) : Prop :=
  ∀ e, sh.merging.setJoinEnv a.cfg e = sh.merging.setJoinEnv b.cfg e

/-- The two paths `a` and `b` are both at the site of the join `j` (`atJoin`). -/
@[expose] def AtJoinBoth (sh : ProcBodyShape scfg C) (j : Join) (a b : Entry C σ) : Prop :=
  sh.merging.atJoin j.site a.cfg = true ∧ sh.merging.atJoin j.site b.cfg = true

/-- The two paths waiting at fork `f`, `a` with a then-side join on top and `b` with an
    else-side one, one of whose top joins is `jp`, are `MergeJoins` at `jp`. -/
private theorem jw_mergeJoins {s : DState C σ} {L : List (List Join × Nat)}
    {G : List (List Join)} {f : Nat} (h : JW s L G) {a b : Entry C σ}
    (hab : s.waiting[f]?.getD [] = [a, b] ∨ s.waiting[f]?.getD [] = [b, a])
    {jp : Join} (hjp : a.joins.head? = some jp ∨ b.joins.head? = some jp)
    (hsd : ∃ ja jb, a.joins.head? = some ja ∧ b.joins.head? = some jb ∧ ja.side = true ∧
      jb.side = false) : MergeJoins jp a b := by
  obtain ⟨-, hlive, ja, jb, rb, ha, hb, hjaf, hjbf⟩ := jw_waitingPair h hab
  obtain ⟨ja', jb', ha', hb', hsa, hsb⟩ := hsd
  rw [ha] at ha'; rw [hb] at hb'
  simp only [List.head?_cons, Option.some.injEq] at ha' hb'
  subst ha' hb'
  refine ⟨ja, jb, rb, ha, hb,
    h.jfun _ (hlive a (.inl rfl)) _ (hlive b (.inr rfl)) ja (by simp [ha]) jb (by simp [hb])
      (hjaf.trans hjbf.symm), hsa, hsb, ?_⟩
  rcases hjp with h' | h'
  · rw [ha] at h'; simp only [List.head?_cons, Option.some.injEq] at h'; exact .inl h'.symm
  · rw [hb] at h'; simp only [List.head?_cons, Option.some.injEq] at h'; exact .inr h'.symm

/-- Merging the two paths `a` and `b` waiting at fork `f`: a way to the node of either one, at
    whose fork nodes its joins' nodes are, continues to the merged path's new node, at whose fork
    nodes the merged path's joins' nodes are. -/
private theorem merge_way {s : DState C σ} {L : List (List Join × Nat)} {G : List (List Join)}
    {f : Nat} (h : JW s L G) {a b : Entry C σ}
    (hab : s.waiting[f]?.getD [] = [a, b] ∨ s.waiting[f]?.getD [] = [b, a])
    {jp : Join} (hjp : a.joins.head? = some jp ∨ b.joins.head? = some jp) (nd : Node)
    {x : Entry C σ} (hx : x = a ∨ x = b) {os : List Obl} {stk : List Nat}
    (hw : Way s.nodes x.node os stk) (hj : (x.joins.map (·.node)).Sublist stk) :
    ∃ stk', Way ((setJoined (setJoined (s.nodes.push nd) a.node jp.node) b.node
      jp.node).modify jp.node fun n => { n with cont := some s.nodes.size })
      s.nodes.size (os ++ nd.obls.toList) stk' ∧
      (((a.joins.drop 1).map (·.node)).Sublist stk') := by
  obtain ⟨hmemw, hlive, ja, jb, rb, ha, hb, hjaf, hjbf⟩ := jw_waitingPair h hab
  -- `jp` is `f`'s join, at the node of `x`'s innermost join.
  obtain ⟨y, hy, hyj⟩ : ∃ y, (y = a ∨ y = b) ∧ jp ∈ y.joins := by
    rcases hjp with h' | h'
    · exact ⟨a, .inl rfl, List.mem_of_mem_head? h'⟩
    · exact ⟨b, .inr rfl, List.mem_of_mem_head? h'⟩
  have hjpf : jp.fork = f := by
    rcases hjp with h' | h'
    · rw [ha] at h'; cases h'; exact hjaf
    · rw [hb] at h'; cases h'; exact hjbf
  obtain ⟨jx, hxj, hjxf⟩ : ∃ jx, x.joins = jx :: rb ∧ jx.fork = f := by
    rcases hx with rfl | rfl
    · exact ⟨ja, ha, hjaf⟩
    · exact ⟨jb, hb, hjbf⟩
  have hnode : jx.node = jp.node := by
    have := h.jfun _ (hlive x hx) _ (hlive y hy) jx (by simp [hxj]) jp hyj (hjxf.trans hjpf.symm)
    rw [this]
  rw [hxj, List.map_cons, hnode] at hj
  obtain ⟨stk₁, stk₂, hstk, hsub⟩ := List.exists_split_of_cons_sublist hj
  subst hstk
  -- The tree after the merge keeps that of `s`.
  have hsame := merge_treeExtends h hab hjp nd
  have hw' := Way.extend hsame hw
  -- Facts about the paths' nodes.
  have hitem : ∀ y, y = a ∨ y = b → y.item ∈ s.items ++ L := by
    intro y hy
    exact List.mem_append_left _ (List.mem_map_of_mem (mem_live_of_waiting (hmemw y hy)))
  obtain ⟨hxl, -⟩ := h.running _ (hitem x hx)
  obtain ⟨hal, -⟩ := h.running _ (hitem a (.inl rfl))
  obtain ⟨hbl, -⟩ := h.running _ (hitem b (.inr rfl))
  obtain ⟨hjl, -, -⟩ := h.jnodes y.joins (List.mem_append_left _
    (List.mem_map.2 ⟨y.item, hitem y hy, rfl⟩)) jp hyj
  have hxl' : x.node < s.nodes.size := hxl
  have hal' : a.node < s.nodes.size := hal
  have hbl' : b.node < s.nodes.size := hbl
  let N := (setJoined (setJoined (s.nodes.push nd) a.node jp.node) b.node jp.node).modify jp.node
    fun n => { n with cont := some s.nodes.size }
  have hjx : jp.node ≠ x.node := by
    intro he
    obtain ⟨-, hjs, -⟩ := h.jnodes y.joins (List.mem_append_left _
      (List.mem_map.2 ⟨y.item, hitem y hy, rfl⟩)) jp hyj
    obtain ⟨-, hxr, -⟩ := h.running _ (hitem x hx)
    have hxr' : nodeStatus s.nodes x.node = .running := hxr
    rw [he, hxr'] at hjs; cases hjs
  obtain ⟨nx, hnx, hnxs, hnxj⟩ : ∃ n, N[x.node]? = some n ∧ n.status = .joined ∧
      n.joinedAt = some jp.node := by
    simp only [N]
    rw [Array.getElem?_modify]
    simp only [hjx, ↓reduceIte]
    by_cases hbx : b.node = x.node
    · rw [← hbx]
      exact setJoined_at _ _ _ (by simp [size_setJoined]; omega)
    · rw [getElem?_setJoined_ne _ _ hbx]
      rcases hx with rfl | rfl
      · exact setJoined_at _ _ _ (by simp; omega)
      · exact absurd rfl hbx
  have hjc : nodeCont N jp.node = some s.nodes.size := by
    simp only [N]
    unfold nodeCont
    rw [Array.getElem?_modify]
    have hsz : jp.node <
        (setJoined (setJoined (s.nodes.push nd) a.node jp.node) b.node jp.node).size := by
      simp only [size_setJoined, Array.size_push]; omega
    rw [Array.getElem?_eq_getElem hsz]
    simp
  obtain ⟨nf, hnf, hnfc⟩ := node_of_cont hjc
  have hi : N[s.nodes.size]? = some nd := by
    have h1 : jp.node ≠ s.nodes.size := by omega
    have h2 : b.node ≠ s.nodes.size := by omega
    have h3 : a.node ≠ s.nodes.size := by omega
    simp only [N, setJoined, Array.getElem?_modify, h1, h2, h3, ↓reduceIte,
      Array.getElem?_push_size]
  refine ⟨stk₂, ?_, by rw [ha]; simpa using hsub⟩
  exact .merge hw' hnx hnxs hnxj hnf hnfc hi

/-- A step of a path being placed: a way to the path's node, at whose fork nodes its joins' nodes
    are, continues to each target's node with the target's obligations appended, oldest first,
    and the target's joins' nodes at its fork nodes. -/
private theorem step_way_self (sh : ProcBodyShape scfg C) {s : DState C σ} {e : Entry C σ}
    {L : List (List Join × Nat)} {G : List (List Join)} (outs : Outcomes C)
    (h : JW s (e.item :: L) G) {os : List Obl} {stk : List Nat}
    (hw : Way s.nodes e.node os stk) (hj : (e.joins.map (·.node)).Sublist stk) :
    ∀ t ∈ (placeInTree (openJoin sh s e outs).1.nodes e outs).2, ∃ stk',
      Way (placeInTree (openJoin sh s e outs).1.nodes e outs).1 t.2.2.1
        (os ++ t.2.1.segment.reverse) stk' ∧
      (((openJoin sh s e outs).2 t.2.2.2).map (·.node)).Sublist stk' := by
  obtain ⟨-, hnodes, hoj⟩ := openJoin_cases sh s e outs
  rw [hnodes]
  obtain ⟨hlt, hr, -⟩ := h.running e.item (List.mem_append_right _ List.mem_cons_self)
  by_cases h1 : ∃ x, outs = [x]
  · obtain ⟨x, rfl⟩ := h1
    intro t ht
    simp only [placeInTree, List.mem_singleton] at ht
    subst ht
    have hmk : (openJoin sh s e [x]).2 true = e.joins := by
      rcases hoj with ⟨hmk, -⟩ | ⟨h2, -⟩
      · exact hmk true
      · simp at h2
    refine ⟨stk, ?_, by rw [hmk]; exact hj⟩
    have ha := Way.add_obls x.2.segment hr hw
    simp only [↓reduceIte] at ha
    exact ha
  · have h1' : ∀ x, outs ≠ [x] := fun x hx => h1 ⟨x, hx⟩
    obtain ⟨hsame, ⟨nf, hnf, hnfs⟩, ht⟩ := placeInTree_way s.nodes e outs hlt hr h1'
    intro t htm
    obtain ⟨n, hn, hnp, hno⟩ := ht t htm
    refine ⟨e.node :: stk, ?_, ?_⟩
    · have hc := Way.child (Way.extend hsame hw) hnf hnfs hn hnp
      rw [hno] at hc
      exact hc
    · rcases hoj with ⟨hmk, -⟩ | ⟨-, -, -, hmk⟩
      · rw [hmk]; exact hj.cons _
      · obtain ⟨J, hJ, -, hJn⟩ := hmk t.2.2.2
        rw [hJ, List.map_cons, hJn]
        exact hj.cons_cons _

/-- A step of a path being placed keeps every way to another node. -/
private theorem step_way_other (sh : ProcBodyShape scfg C) {s : DState C σ} {e : Entry C σ}
    {L : List (List Join × Nat)} {G : List (List Join)} (outs : Outcomes C)
    (h : JW s (e.item :: L) G) {i : Nat} {os : List Obl} {stk : List Nat}
    (hw : Way s.nodes i os stk) (hi : i ≠ e.node) :
    Way (placeInTree (openJoin sh s e outs).1.nodes e outs).1 i os stk := by
  obtain ⟨-, hnodes, -⟩ := openJoin_cases sh s e outs
  rw [hnodes]
  obtain ⟨hlt, hr, -⟩ := h.running e.item (List.mem_append_right _ List.mem_cons_self)
  by_cases h1 : ∃ x, outs = [x]
  · obtain ⟨x, rfl⟩ := h1
    have ha := Way.add_obls x.2.segment hr hw
    simp only [hi, ↓reduceIte] at ha
    exact ha
  · exact Way.extend (placeInTree_way s.nodes e outs hlt hr fun x hx => h1 ⟨x, hx⟩).1 hw

/-- A step of a path being placed keeps every way, with possibly more obligations. -/
private theorem step_way_prefix (sh : ProcBodyShape scfg C) {s : DState C σ} {e : Entry C σ}
    {L : List (List Join × Nat)} {G : List (List Join)} (outs : Outcomes C)
    (h : JW s (e.item :: L) G) {i : Nat} {os : List Obl} {stk : List Nat}
    (hw : Way s.nodes i os stk) :
    ∃ os', os <+: os' ∧ Way (placeInTree (openJoin sh s e outs).1.nodes e outs).1 i os' stk := by
  by_cases hi : i = e.node
  · obtain ⟨-, hnodes, -⟩ := openJoin_cases sh s e outs
    rw [hnodes]
    obtain ⟨hlt, hr, -⟩ := h.running e.item (List.mem_append_right _ List.mem_cons_self)
    by_cases h1 : ∃ x, outs = [x]
    · obtain ⟨x, rfl⟩ := h1
      have ha := Way.add_obls x.2.segment hr hw
      simp only [hi, ↓reduceIte] at ha
      subst hi
      exact ⟨_, List.prefix_append _ _, ha⟩
    · exact ⟨os, List.prefix_refl _,
        Way.extend (placeInTree_way s.nodes e outs hlt hr fun x hx => h1 ⟨x, hx⟩).1 hw⟩
  · exact ⟨os, List.prefix_refl _, step_way_other sh outs h hw hi⟩

/-- Recording the paths still to run when the run stops early extends the tree, and gives each of
    their nodes the status it records, when that is not `running`. -/
private theorem markUnfinished_treeExtends (sh : ProcBodyShape scfg C) {s : DState C σ}
    (h : JW s [] []) (status : NodeStatus) (collect : Bool) :
    TreeExtends s.nodes (markUnfinished sh s status collect).nodes ∧
      ∀ y ∈ s.live, (sh.ended y.cfg).getD status ≠ .running →
        nodeStatus (markUnfinished sh s status collect).nodes y.node =
          (sh.ended y.cfg).getD status := by
  have hfold : ∀ (l : List (Entry C σ)) (t : DState C σ), (l.map (·.node)).Nodup →
      (∀ y ∈ l, y.node < t.nodes.size ∧ nodeStatus t.nodes y.node = .running) →
      TreeExtends t.nodes (l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := if collect then s.ended.push (Ended.ofEntry sh e status)
                   else s.ended }) t).nodes ∧
      ∀ y ∈ l, (sh.ended y.cfg).getD status ≠ .running →
        nodeStatus (l.foldl (fun s e =>
          let status := (sh.ended e.cfg).getD status
          { s with nodes := setStatus s.nodes e.node status,
                   ended := if collect then s.ended.push (Ended.ofEntry sh e status)
                     else s.ended }) t).nodes y.node = (sh.ended y.cfg).getD status := by
    intro l
    induction l with
    | nil => intro t _ _; exact ⟨.refl _, fun _ h => by cases h⟩
    | cons y l ih =>
      intro t hnd hr
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.foldl_cons]
      obtain ⟨hyl, hyr⟩ := hr y List.mem_cons_self
      have h0 := treeExtends_setStatus t.nodes y.node ((sh.ended y.cfg).getD status) hyr
      let t' : DState C σ :=
        { t with nodes := setStatus t.nodes y.node ((sh.ended y.cfg).getD status),
                 ended := if collect then
                     t.ended.push (Ended.ofEntry sh y ((sh.ended y.cfg).getD status))
                   else t.ended }
      obtain ⟨i1, i2⟩ := ih t' hnd.2 (fun z hz => by
        have hzy : y.node ≠ z.node := fun he => hnd.1 (he ▸ List.mem_map_of_mem hz)
        obtain ⟨a, b⟩ := hr z (List.mem_cons_of_mem _ hz)
        refine ⟨by simp only [t', size_setStatus]; exact a, ?_⟩
        show nodeStatus (setStatus t.nodes y.node _) z.node = _
        rw [nodeStatus_setStatus _ _ _ _ hyl]
        simp [hzy, b])
      refine ⟨h0.trans i1, fun z hz hzs => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · have hst : nodeStatus (setStatus t.nodes z.node ((sh.ended z.cfg).getD status)) z.node =
            (sh.ended z.cfg).getD status := by
          rw [nodeStatus_setStatus _ _ _ _ hyl]; simp
        rw [i1.status (by rw [hst]; exact hzs)]
        exact hst
      · exact i2 z hz hzs
  unfold markUnfinished
  have hlive : s.work ++ s.waiting.toList.flatten = s.live := rfl
  rw [hlive]
  refine hfold s.live s ?_ fun y hy => ?_
  · have hnd := h.nodesNodup
    simp only [DState.items, List.append_nil, List.map_map] at hnd
    exact hnd
  · obtain ⟨a, b, -⟩ := h.running y.item
      (List.mem_append_left _ (List.mem_map_of_mem hy))
    exact ⟨a, b⟩

end

end Core.SymExec
