/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh

/-! # Freshness of the path explorer under any merge policy

What the explorer's loop keeps when paths may merge at joins: a property `Q` of the paths still
to run, at the explorer's symbol counter, holds after every step, merge and release of the
loop, when merging two paths with `Q` gives a path with `Q` at the counter after the merge
(asked only of a policy that ever merges).

Key results:
* freshness (`PathExplorerFresh`) under every merge policy: `exploreWith_fresh`, and
  `structured_exploreWith_fresh`, `cfg_exploreWith_fresh`, `exploreProcWith_fresh` for
  structured and CFG bodies and procedures, which take the policy as an argument (by default the
  policy that never merges); `exploreWith_fresh_never` needs no premise on merges;
* a merge keeps a path's data below the counter (`mergeEnvs_below`, `mergeBranches_fresh`) when
  the kind of body allows it (`JoinFresh`), as structured and CFG bodies do
  (`structuredShape_joinFresh`, `cfgShape_joinFresh`). -/

namespace Core.SymExec
open Imperative Lambda

public section

variable {scfg : ExploreCfg} {C σ : Type}

/-! ## The tree's obligations -/

/-- Every node of `b` has no obligations, or those of the node at its index in `a`. -/
private def OblsKept (a b : Array Node) : Prop :=
  ∀ (k : Nat) (nd : Node), b[k]? = some nd →
    nd.obls = #[] ∨ ∃ nd' : Node, a[k]? = some nd' ∧ nd.obls = nd'.obls

/-- A tree keeps its own obligations. -/
private theorem OblsKept.refl (a : Array Node) : OblsKept a a :=
  fun _ nd h => .inr ⟨nd, h, rfl⟩

/-- `OblsKept` is transitive. -/
private theorem OblsKept.trans {a b c : Array Node} (h₁ : OblsKept a b) (h₂ : OblsKept b c) :
    OblsKept a c := by
  intro k nd h
  rcases h₂ k nd h with h | ⟨nd', h', he⟩
  · exact .inl h
  · rcases h₁ k nd' h' with h1 | ⟨nd'', h'', he'⟩
    · exact .inl (he.trans h1)
    · exact .inr ⟨nd'', h'', he.trans he'⟩

/-- Changing nodes without touching their obligations keeps `OblsKept`. -/
private theorem oblsKept_modify (a : Array Node) (i : Nat) (g : Node → Node)
    (hg : ∀ n, (g n).obls = n.obls) : OblsKept a (a.modify i g) := by
  intro k nd h
  rw [Array.getElem?_modify] at h
  split at h
  · cases ha : a[k]? with
    | none => rw [ha] at h; cases h
    | some n => rw [ha] at h; cases h; exact .inr ⟨n, rfl, hg n⟩
  · exact .inr ⟨nd, h, rfl⟩

/-- Adding a node with no obligations keeps `OblsKept`. -/
private theorem oblsKept_push (a : Array Node) (n : Node) (hn : n.obls = #[]) :
    OblsKept a (a.push n) := by
  intro k nd h
  rw [Array.getElem?_push] at h
  split at h
  · cases h; exact .inl hn
  · exact .inr ⟨nd, h, rfl⟩

/-- A tree whose nodes keep `NodesBelow`'s obligations is `NodesBelow` when the first is. -/
private theorem NodesBelow.of_oblsKept {pre : String} {n : Nat} {a b : Array Node}
    (h : OblsKept a b) (ha : NodesBelow pre n a) : NodesBelow pre n b := by
  intro k nd hk o ho
  rcases h k nd hk with h | ⟨nd', h', he⟩
  · rw [h] at ho; simp at ho
  · exact ha k nd' h' o (he ▸ ho)

/-! ## Properties merges keep -/

/-- Merging two paths that have `Q` at the explorer's counter `n` gives a path that has `Q` at
    the counter after the merge, which is at least `n`. -/
private def MergeKeeps (sh : ProcBodyShape scfg C) (Q : Nat → C → PathState → Prop) : Prop :=
  ∀ (j : Join) (n : Nat) (a b : Entry C σ) (m : Entry C σ) (d u n' : Nat),
    mergeBranches sh j n a b = some (m, d, u, n') →
    Q n a.cfg a.st → Q n b.cfg b.st → n ≤ n' ∧ Q n' m.cfg m.st

/-- Every path still to run has `Q` at `n`. -/
private def AllQ (Q : Nat → C → PathState → Prop) (n : Nat) (s : DState C σ) : Prop :=
  ∀ x ∈ s.live, Q n x.cfg x.st

/-- What a part of the loop keeps from `s` to `t`, for a property `Q` of paths at a counter:
    the fork tables stay consistent and keep their size, the counter does not go down, the
    ended paths and the recorded obligations stay, the tree keeps its obligations, and the
    paths still to run have `Q` at `t`'s counter. -/
private def InvStep (Q : Nat → C → PathState → Prop) (s t : DState C σ) : Prop :=
  t.WF ∧ t.waiting.size = s.waiting.size ∧ s.next ≤ t.next ∧ t.ended = s.ended ∧
    t.obls = s.obls ∧ OblsKept s.nodes t.nodes ∧ AllQ Q t.next t

/-- What placing a path keeps, for a property `Q` of paths at a counter: from a state whose
    paths still to run have `Q`, placing a path that has `Q` gives a state reached by an
    `InvStep`. -/
private def PlaceInv (Q : Nat → C → PathState → Prop)
    (g : DState C σ → Entry C σ → DState C σ) : Prop :=
  ∀ s e, s.WF → (∀ j ∈ e.joins, j.fork < s.waiting.size) → AllQ Q s.next s →
    Q s.next e.cfg e.st → InvStep Q s (g s e)

/-- `InvStep` composes. -/
private theorem InvStep.trans {Q : Nat → C → PathState → Prop} {s t u : DState C σ}
    (h₁ : InvStep Q s t) (h₂ : InvStep Q t u) : InvStep Q s u :=
  ⟨h₂.1, h₂.2.1.trans h₁.2.1, Nat.le_trans h₁.2.2.1 h₂.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1, h₂.2.2.2.2.2.2⟩

/-- Folding a placement that keeps `Q` over paths that have `Q` keeps `Q`. -/
private theorem foldl_placeInv {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    {g : DState C σ → Entry C σ → DState C σ} (hg : PlaceInv Q g) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ), s.WF →
    (∀ p ∈ ps, ∀ j ∈ p.joins, j.fork < s.waiting.size) → AllQ Q s.next s →
    (∀ p ∈ ps, Q s.next p.cfg p.st) →
    InvStep Q s (ps.foldl g s)
  | [], s, hs, _, hA, _ =>
    ⟨hs, rfl, Nat.le_refl _, rfl, rfl, .refl _, hA⟩
  | p :: ps, s, hs, hj, hA, hps => by
    have h1 := hg s p hs (hj p (by simp)) hA (hps p (by simp))
    exact h1.trans (foldl_placeInv hQm hg ps (g s p) h1.1
      (fun q hq j hjq => h1.2.1 ▸ hj q (by simp [hq]) j hjq) h1.2.2.2.2.2.2
      (fun q hq => hQm _ _ _ _ h1.2.2.1 (hps q (by simp [hq]))))

/-- A placement of each path with its innermost join dropped keeps `Q` if the placement does. -/
private theorem placeInv_drop {Q : Nat → C → PathState → Prop}
    {g : DState C σ → Entry C σ → DState C σ} (hg : PlaceInv Q g) :
    PlaceInv Q (fun s p => g s { p with joins := p.joins.drop 1 }) :=
  fun s e hs he hA hq => hg s { e with joins := e.joins.drop 1 } hs
    (fun j hj => he j (List.mem_of_mem_drop hj)) hA hq

/-- Adding a path to the worklist, with its joins replaced by `J` of them, keeps `Q`. -/
private theorem placeInv_push {Q : Nat → C → PathState → Prop} (J : Entry C σ → List Join)
    (hJ : ∀ e, ∀ j ∈ J e, j ∈ e.joins) :
    PlaceInv Q (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := J p } :: s.work }) := by
  intro s e hs he hA hq
  refine ⟨wf_push_work hs fun j hj => he j (hJ e j hj), rfl, Nat.le_refl _, rfl, rfl, .refl _,
    fun x hx => ?_⟩
  simp only [DState.live, List.mem_append, List.mem_cons] at hx
  rcases hx with (rfl | hx) | hx
  · exact hq
  · exact hA x (by simp [DState.live, hx])
  · exact hA x (by simp [DState.live, hx])

/-- The paths still to run after taking fork `f`'s waiting paths out are paths of `s`. -/
private theorem live_clearFork (s : DState C σ) (f k : Nat) :
    ∀ x ∈ (clearFork s f k).live, x ∈ s.live := fun x hx => by
  have h := (live_map_clearFork id s f k).mem_iff (a := x)
  simp only [List.map_id] at h
  exact h.2 (List.mem_append_left _ hx)

/-- Placing a path from a state `T` that keeps the facts `InvStep` asks for from `s`, with a
    placement that keeps `Q`, keeps them. -/
private theorem invStep_of_place {Q : Nat → C → PathState → Prop}
    {g : DState C σ → Entry C σ → DState C σ} (hg : PlaceInv Q g) {s T : DState C σ}
    {E : Entry C σ} (hw : T.WF) (hj : ∀ j ∈ E.joins, j.fork < T.waiting.size)
    (hA : AllQ Q T.next T) (hq : Q T.next E.cfg E.st) (hz : T.waiting.size = s.waiting.size)
    (hn : s.next ≤ T.next) (he : T.ended = s.ended) (ho : T.obls = s.obls)
    (hk : OblsKept s.nodes T.nodes) : InvStep Q s (g T E) := by
  have hT : InvStep Q s T := ⟨hw, hz, hn, he, ho, hk, hA⟩
  exact hT.trans (hg T E hw hj hA hq)

/-- Letting the paths waiting at fork `f` continue, merged or not, keeps `Q` when merges keep
    it, given that placing with fuel below `n` does. -/
private theorem joinBranchesF_inv {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q)
    (n : Nat) (hplace : ∀ m < n, PlaceInv Q (placeF R m)) (s : DState C σ) (f : Nat)
    (hs : s.WF) (hA : AllQ Q s.next s) : InvStep Q s (joinBranchesF R n s f) := by
  rw [joinBranchesF]
  dsimp only
  split
  · exact ⟨hs, rfl, Nat.le_refl _, rfl, rfl, .refl _, hA⟩
  · obtain ⟨_, hw1, hz1, he1⟩ := clear_facts s f
      (s.waitingCount - (s.waiting[f]?.getD []).length) hs
    have hrel : ∀ {g : DState C σ → Entry C σ → DState C σ}, PlaceInv Q g →
        ∀ (t : DState C σ), t.live = (clearFork s f
          (s.waitingCount - (s.waiting[f]?.getD []).length)).live → t.WF →
          t.waiting.size = s.waiting.size → t.next = s.next → t.ended = s.ended →
          t.obls = s.obls → t.nodes = s.nodes →
        InvStep Q s ((s.waiting[f]?.getD []).foldl g t) := by
      intro g hg t hl ht hz hn he ho hnd
      obtain ⟨hw, hz', hn', he', ho', hk, hA'⟩ :=
        foldl_placeInv hQm hg (s.waiting[f]?.getD []) t ht
        (fun p hp j hj => hz ▸ hs.2 p (mem_live_of_waiting hp) j hj)
        (fun x hx => hn ▸ hA x (live_clearFork s f _ x (hl ▸ hx)))
        (fun p hp => hn ▸ hA p (mem_live_of_waiting hp))
      exact ⟨hw, hz'.trans hz, hn ▸ hn', he'.trans he, ho'.trans ho, hnd ▸ hk, hA'⟩
    have hpush0 : PlaceInv Q (fun (s : DState C σ) (p : Entry C σ) =>
        { s with work := { p with joins := p.joins.drop 1 } :: s.work }) :=
      placeInv_push (·.joins.drop 1) fun _ _ h => List.mem_of_mem_drop h
    match n with
    | 0 => exact hrel hpush0 _ rfl hw1 hz1 rfl he1 rfl rfl
    | n + 1 =>
      have hp := placeInv_drop (hplace n (Nat.lt_succ_self n))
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
          · exact hrel hp _ rfl hw1 hz1 rfl he1 rfl rfl
          split
          · exact hrel hp _ rfl hw1 hz1 rfl he1 rfl rfl
          rename_i hpolv
          have hpol : ∃ v, R.pol v = true :=
            ⟨_, by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hpolv⟩
          simp only [Thunk.get]
          split
          · exact hrel hp _ rfl hw1 hz1 rfl he1 rfl rfl
          · rename_i m d u n' hmb
            have hal : a ∈ s.live := mem_live_of_waiting ha
            obtain ⟨hnn, hQ⟩ := hM hpol jp s.next a b m d u n' hmb (hA a hal)
              (hA b (mem_live_of_waiting hb))
            have hja := mergeBranches_joins hmb
            refine invStep_of_place (hplace n (Nat.lt_succ_self n)) ⟨?_, fun x hx j hj => ?_⟩
              (fun j hj => ?_) (fun x hx => ?_) hQ hz1 hnn rfl rfl ?_
            · simp only [size_foldl_modify]; exact hw1.1
            · exact hw1.2 x hx j hj
            · rw [hja] at hj; exact hz1 ▸ hs.2 a hal j (List.mem_of_mem_drop hj)
            · exact hQm _ _ _ _ hnn (hA x (live_clearFork s f
                (s.waitingCount - (s.waiting[f]?.getD []).length) x hx))
            · unfold setStatus
              refine ((((oblsKept_push _ _ rfl).trans (oblsKept_modify _ _ _ ?_)).trans
                (oblsKept_modify _ _ _ ?_)).trans (oblsKept_modify _ _ _ ?_)) <;> intro _ <;> rfl
        · exact hrel hp _ rfl hw1 hz1 rfl he1 rfl rfl
      · exact hrel hp _ rfl hw1 hz1 rfl he1 rfl rfl

/-- Placing a path keeps `Q` when merges keep it. -/
private theorem placeF_inv {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q) :
    ∀ n, PlaceInv Q (placeF R n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s e hs he hA hq
  unfold placeF
  split
  · exact placeInv_push (·.joins) (fun _ _ h => h) s e hs he hA hq
  · exact placeInv_push (·.joins) (fun _ _ h => h) s e hs he hA hq
  · rename_i j js m hj
    have hjf : j.fork < s.waiting.size := he j (by simp [hj])
    have hjs : ∀ j' ∈ js, j'.fork < s.waiting.size := fun j' h => he j' (by simp [hj, h])
    have hjoin := joinBranchesF_inv hQm hM (m + 1) (fun k hk => ih k hk)
    split
    · obtain ⟨_, _, hw1, hz1⟩ := wait_facts s e j.fork (s.waitingCount + 1) hs hjf he
      have h1 : InvStep Q s
          { s with waiting := s.waiting.modify j.fork (· ++ [e]),
                   waitingCount := s.waitingCount + 1 } := by
        refine ⟨hw1, hz1, Nat.le_refl _, rfl, rfl, .refl _, fun x hx => ?_⟩
        simp only [DState.live, List.mem_append, Array.toList_modify] at hx
        rw [mem_flatten_modify_append (by simpa using hjf)] at hx
        rcases hx with hx | hx | rfl
        · exact hA x (by simp [DState.live, hx])
        · exact hA x (by simp [DState.live, hx])
        · exact hq
      exact h1.trans (hjoin _ j.fork hw1 h1.2.2.2.2.2.2)
    · split
      · let s1 : DState C σ := { s with inBranches := s.inBranches.modify j.fork (· - 1) }
        have hw1 : s1.WF := ⟨by simp [s1, hs.1], hs.2⟩
        have h1 : InvStep Q s s1 := ⟨hw1, rfl, Nat.le_refl _, rfl, rfl, .refl _, hA⟩
        have h2 := h1.trans (hjoin s1 j.fork hw1 hA)
        exact h2.trans (ih m (by omega) _ { e with joins := js } h2.1
          (fun j' h => h2.2.1 ▸ hjs j' h) h2.2.2.2.2.2.2 (hQm _ _ _ _ h2.2.2.1 hq))
      · exact placeInv_push (·.joins) (fun _ _ h => h) s e hs he hA hq

/-- Decrementing a fork's count and letting its waiting paths continue, for each join of a list
    in turn, keeps `Q` when merges keep it. -/
private theorem foldl_join_inv {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q)
    (m : Nat) :
    ∀ (js : List Join) (s : DState C σ), s.WF → AllQ Q s.next s →
    InvStep Q s (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s)
  | [], s, hs, hA => ⟨hs, rfl, Nat.le_refl _, rfl, rfl, .refl _, hA⟩
  | j :: js, s, hs, hA => by
    simp only [List.foldl_cons]
    have hw0 := wf_modify_inBranches hs j.fork (· - 1)
    have h1 : InvStep Q s _ := joinBranchesF_inv hQm hM m (fun k _ => placeF_inv hQm hM k)
      { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork hw0 hA
    exact h1.trans (foldl_join_inv hQm hM m js _ h1.1 h1.2.2.2.2.2.2)

/-- Ending a path keeps `Q` for the paths still to run when merges keep it, and records the
    ended path if the run records ended paths. -/
private theorem endPath_inv {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF)
    (hA : AllQ Q s.next s) :
    (endPath R s e status).WF ∧ (endPath R s e status).waiting.size = s.waiting.size ∧
      s.next ≤ (endPath R s e status).next ∧
      (endPath R s e status).ended =
        (if R.collect then s.ended.push (Ended.ofEntry R.sh e status) else s.ended) ∧
      (endPath R s e status).obls = s.obls ∧ OblsKept s.nodes (endPath R s e status).nodes ∧
      AllQ Q (endPath R s e status).next (endPath R s e status) := by
  unfold endPath
  dsimp only
  obtain ⟨hw, hz, hn, he, ho, hk, hA'⟩ := foldl_join_inv hQm hM (e.joins.length + 1) e.joins
    { s with nodes := setStatus s.nodes e.node status,
             finished := s.finished + (match status with | .finished => 1 | _ => 0),
             ended := if R.collect then s.ended.push (Ended.ofEntry R.sh e status) else s.ended }
    ⟨hs.1, hs.2⟩ hA
  have h0 : OblsKept s.nodes (setStatus s.nodes e.node status) := by
    unfold setStatus; exact oblsKept_modify _ _ _ fun _ => rfl
  exact ⟨hw, hz, hn, he, ho, h0.trans hk, hA'⟩

/-! ## A step -/

/-- What a part of a step keeps, from `s` to `t`, for a property `Q` of the paths still to run:
    the fork tables stay consistent and keep their size, the counter does not go down, every
    ended path of `t` is one of `s` or has `E`, every recorded obligation of `t` is one of `s`
    or has `O`, the tree keeps its obligations, and every path still to run in `t` has `Q` at
    `t`'s counter. -/
private structure RunStep (Q : Nat → C → PathState → Prop) (E : Ended σ → Prop)
    (O : ClientObl σ → Prop) (s t : DState C σ) : Prop where
  wf : t.WF
  size : t.waiting.size = s.waiting.size
  next : s.next ≤ t.next
  ended : ∀ en ∈ t.ended, en ∈ s.ended ∨ E en
  obls : ∀ co ∈ t.obls, co ∈ s.obls ∨ O co
  nodes : OblsKept s.nodes t.nodes
  live : AllQ Q t.next t

/-- `RunStep` composes. -/
private theorem RunStep.trans {Q : Nat → C → PathState → Prop} {E : Ended σ → Prop}
    {O : ClientObl σ → Prop} {s t u : DState C σ} (h₁ : RunStep Q E O s t)
    (h₂ : RunStep Q E O t u) : RunStep Q E O s u where
  wf := h₂.wf
  size := h₂.size.trans h₁.size
  next := Nat.le_trans h₁.next h₂.next
  ended en h := (h₂.ended en h).elim (h₁.ended en) .inr
  obls co h := (h₂.obls co h).elim (h₁.obls co) .inr
  nodes := h₁.nodes.trans h₂.nodes
  live := h₂.live

/-- `RunStep` for weaker properties of the new ended paths and obligations. -/
private theorem RunStep.weaken {Q : Nat → C → PathState → Prop} {E E' : Ended σ → Prop}
    {O O' : ClientObl σ → Prop} {s t : DState C σ} (h : RunStep Q E O s t)
    (hE : ∀ en, E en → E' en) (hO : ∀ co, O co → O' co) : RunStep Q E' O' s t where
  wf := h.wf
  size := h.size
  next := h.next
  ended en h' := (h.ended en h').imp id (hE en)
  obls co h' := (h.obls co h').imp id (hO co)
  nodes := h.nodes
  live := h.live

/-- Ending the path `e` is a `RunStep` whose new ended path is `e`'s record. -/
private theorem endPath_run {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF) (hA : AllQ Q s.next s) :
    RunStep Q (fun en => en = Ended.ofEntry R.sh e status) (fun _ => False) s
      (endPath R s e status) := by
  obtain ⟨hw, hz, hn, he, ho, hk, hA'⟩ := endPath_inv hQm hM s e status hs hA
  refine ⟨hw, hz, hn, fun en hen => ?_, fun co hco => .inl (ho ▸ hco), hk, hA'⟩
  rw [he] at hen
  split at hen
  · rcases Array.mem_push.1 hen with h | h
    · exact .inl h
    · exact .inr h
  · exact .inl hen

/-- Placing an outcome `o` of `e`'s step, with path state `st`, is a `RunStep` whose new ended
    path is a `NewEnded` one, when merges keep `Q` and a continuing outcome has `Q`. -/
private theorem placeOutcome_run {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q)
    (s : DState C σ) (e : Entry C σ) (b : Nat) (joins : List Join) (o : Out C)
    (st : PathState) (i : Nat) (client : σ) (regions : List OpenRegion) (hs : s.WF)
    (hj : ∀ j ∈ joins, j.fork < s.waiting.size) (hA : AllQ Q s.next s)
    (hq : ∀ c', o = .ok c' → Q s.next c' { st with segment := [] }) :
    RunStep Q (NewEnded R e o st) (fun _ => False) s
      (placeOutcome R s e b joins o st i client regions) := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · rename_i status _
      refine (endPath_run hQm hM s _ status hs hA).weaken (fun en hen => ?_) (fun _ h => h)
      subst hen
      exact ⟨rfl, .inr ⟨c', rfl, rfl⟩⟩
    · obtain ⟨hw, hz, hn, he, ho, hk, hA'⟩ := placeF_inv hQm hM _ s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } hs hj hA (hq c' rfl)
      exact ⟨hw, hz, hn, fun en hen => .inl (he ▸ hen), fun co hco => .inl (ho ▸ hco), hk, hA'⟩
  | stop r =>
    refine (endPath_run hQm hM s _ (.stopped r) hs hA).weaken (fun en hen => ?_) (fun _ h => h)
    subst hen
    exact ⟨rfl, .inl rfl⟩

/-- Placing a target of `e`'s step is a `RunStep` whose new ended path is a `NewEnded` one of
    the target and whose new obligations are the target's, when merges keep `Q` and the
    target, if it continues, has `Q`. -/
private theorem placeTarget_run {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) (t : Out C × PathState × Nat × Bool)
    (u : DState C σ) (hw : u.WF) (hz : u.waiting.size = N) (hA : AllQ Q u.next u)
    (hq : ∀ c', t.1 = .ok c' → Q u.next c' { t.2.1 with segment := [] }) :
    RunStep Q (NewEnded R e t.1 t.2.1) (fun co => co.obl ∈ t.2.1.segment) u
      (placeTarget R e b outs mkJoin rid t u) := by
  obtain ⟨o, st, i, side⟩ := t
  have key : ∀ X client regions,
      (∀ co ∈ X, co ∈ u.obls ∨ co.obl ∈ st.segment) →
      RunStep Q (NewEnded R e o st) (fun co => co.obl ∈ st.segment) u
        (placeOutcome R { u with obls := X } e b (mkJoin side) o st i client regions) := by
    intro X client regions hX
    have h := placeOutcome_run hQm hM { u with obls := X } e b (mkJoin side) o st i client
      regions hw (fun j h => hz ▸ hj side j h) hA hq
    exact ⟨h.wf, h.size, h.next, h.ended, fun co hco => (h.obls co hco).elim (hX co) False.elim,
      h.nodes, h.live⟩
  have hrec : ∀ client, ∀ co ∈ (st.segment.reverse.zipIdx.foldl (fun acc (x : Obl × Nat) =>
      acc.push { node := i, index := ((u.nodes[i]?.map (·.obls.size)).getD 0 -
        st.segment.length) + x.2, obl := x.1, client }) u.obls),
      co ∈ u.obls ∨ co.obl ∈ st.segment := by
    intro client co hco
    rcases mem_record_obls _ _ _ _ _ co hco with h | h
    · exact Or.inl h
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      exact Or.inr (hxe ▸ List.mem_reverse.1 (List.fst_mem_of_mem_zipIdx hx))
  unfold placeTarget
  dsimp only
  split
  · split
    · exact key _ _ _ (hrec _)
    · exact key _ _ _ (fun co h => .inl h)
  · split
    · exact key _ _ _ (hrec _)
    · exact key _ _ _ (fun co h => .inl h)

/-- Placing the targets of `e`'s step is a `RunStep` whose new ended paths are `NewEnded` ones
    of the targets and whose new obligations are the targets', when merges keep `Q` and every
    continuing target has `Q`. -/
private theorem foldr_run {R : Run scfg C σ} {Q : Nat → C → PathState → Prop}
    (hQm : ∀ n m c st, n ≤ m → Q n c st → Q m c st)
    (hM : (∃ v, R.pol v = true) → MergeKeeps (σ := σ) R.sh Q)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), u.WF →
    u.waiting.size = N → AllQ Q u.next u →
    (∀ t ∈ T, ∀ c', t.1 = .ok c' → Q u.next c' { t.2.1 with segment := [] }) →
    RunStep Q (fun en => ∃ t ∈ T, NewEnded R e t.1 t.2.1 en)
      (fun co => ∃ t ∈ T, co.obl ∈ t.2.1.segment) u
      (T.foldr (placeTarget R e b outs mkJoin rid) u)
  | [], u, hw, _, hA, _ => ⟨hw, rfl, Nat.le_refl _, fun en h => .inl h, fun co h => .inl h,
      .refl _, hA⟩
  | t :: T, u, hw, hz, hA, hq => by
    have h1 := foldr_run hQm hM e b outs mkJoin rid N hj T u hw hz hA
      (fun t' ht' => hq t' (List.mem_cons_of_mem _ ht'))
    have h2 := placeTarget_run hQm hM e b outs mkJoin rid N hj t _ h1.wf (h1.size.trans hz)
      h1.live (fun c' hc => hQm _ _ _ _ h1.next (hq t (List.mem_cons_self ..) c' hc))
    simp only [List.foldr_cons]
    exact (h1.weaken (fun en ⟨t', ht', h⟩ => ⟨t', List.mem_cons_of_mem _ ht', h⟩)
      (fun co ⟨t', ht', h⟩ => ⟨t', List.mem_cons_of_mem _ ht', h⟩)).trans
      (h2.weaken (fun en h => ⟨t, List.mem_cons_self .., h⟩)
        (fun co h => ⟨t, List.mem_cons_self .., h⟩))

/-! ## Freshness of a merge -/

/-- A merge of two environments and path states below the counter `n` is below `n`: its
    store, its path condition and definitions, and each merged value it reports, which belongs
    to a variable that is not a symbol. -/
theorem mergeEnvs_below {j : Join} {ea eb em : @IEnv Expression (symLang scfg)}
    {sa sb st : PathState} {ds : List (CoreIdent × Expression.Expr)} {n : Nat}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) (hea : EnvBelow scfg n ea)
    (heb : EnvBelow scfg n eb) (hsa : StateBelow scfg.pre n sa)
    (hsb : StateBelow scfg.pre n sb) :
    EnvBelow scfg n em ∧ StateBelow scfg.pre n st ∧
      ∀ p ∈ ds, isSymName scfg.pre p.1 = false ∧ SymsBelow scfg.pre n p.2 := by
  letI := symLang scfg
  obtain ⟨_, _, _, la, _, ma, _, hpa, _, _⟩ := mergeEnvs_shape h
  have hg : SymsBelow scfg.pre n j.guard :=
    hsa.1 (la, j.guard, ma) (by rw [hpa]; simp)
  obtain ⟨diffs, hd, hem, hst, hds⟩ := mergeEnvs_some h
  subst hds hem hst
  have hmem := foldlM_diffs_mem j.guard ea.store eb.store _ [] ds (by simp) hd
  refine ⟨⟨fun x v hv => ?_, hea.2⟩, ⟨fun p hp => ?_, fun d hd' => ?_, ?_⟩, fun p hp => ?_⟩
  · have hfold := foldlM_diffs j.guard ea.store eb.store _ [] ds [] (by intro y; simp) hd x
    simp only [List.nil_append] at hfold
    have hv' : (ds.foldl (fun σ x => σ.update x.fst x.snd) ea.store).get x = some v := hv
    rw [hfold] at hv'
    split at hv'
    · unfold mergedVal at hv'
      split at hv'
      · rename_i va vb hxa hxb
        simp only [Option.some.injEq] at hv'
        have ha := hea.1 x va hxa
        split at hv'
        · exact hv' ▸ ha
        · subst hv'
          exact ⟨ha.1, symsBelow_ite hg ha.2 (heb.1 x vb hxb).2⟩
      · exact hea.1 x v hv'
    · exact hea.1 x v hv'
  · simp only [List.mem_append] at hp
    have hown : ∀ (pc : List PCEntry) (q : PCEntry),
        q ∈ (pc.take (pc.length - j.basePcLen)).dropLast → q ∈ pc :=
      fun pc q hq => List.mem_of_mem_take ((List.dropLast_prefix _).subset hq)
    rcases hp with (hp | hp) | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact symsBelow_ite hg symsBelow_true (hsb.1 q (hown _ q hq))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact symsBelow_ite hg (hsa.1 q (hown _ q hq)) symsBelow_true
    · exact hsa.1 p (List.mem_of_mem_drop hp)
  · simp only [mergeDefs, List.mem_append] at hd'
    rcases hd' with (hd' | hd') | hd'
    · exact hsb.2.1 d ((List.takeWhile_prefix _).subset hd')
    · exact hsa.2.1 d ((List.takeWhile_prefix _).subset hd')
    · exact hsa.2.1 d ((List.dropWhile_suffix _).subset hd')
  · exact mergeEnvs_memoSound h hsa.2.2
  · obtain ⟨va, vb, hxa, hxb, hv⟩ := hmem p hp
    have ha := hea.1 p.1 va hxa
    exact ⟨ha.1, hv ▸ symsBelow_ite hg ha.2 (heb.1 p.1 vb hxb).2⟩

/-- Naming a join's merged values (`nameJoinValues`, counting from `next`) keeps an environment
    and a path state below `next` below the counter after the naming, when each merged value is
    below `next` and belongs to a variable that is not a symbol. -/
private theorem nameJoinValues_below (next : Nat) (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (ds : List (CoreIdent × Expression.Expr)) (env : @IEnv Expression (symLang scfg))
    (st : PathState) (henv : EnvBelow scfg next env) (hst : StateBelow scfg.pre next st)
    (hds : ∀ p ∈ ds, isSymName scfg.pre p.1 = false ∧ SymsBelow scfg.pre next p.2) :
    next ≤ (nameJoinValues next ta tb ds env st).2.2.2 ∧
      EnvBelow scfg (nameJoinValues next ta tb ds env st).2.2.2
        (nameJoinValues next ta tb ds env st).1 ∧
      StateBelow scfg.pre (nameJoinValues next ta tb ds env st).2.2.2
        (nameJoinValues next ta tb ds env st).2.1 := by
  letI := symLang scfg
  obtain ⟨new, h1, h2, h3, h4, h5⟩ := nameJoinValues_spec next ta tb ds env st
  have hmemo := nameJoinValues_memoSound next ta tb ds env st hst.2.2
  generalize nameJoinValues next ta tb ds env st = r at h1 h2 h3 h4 h5 hmemo ⊢
  have hdefs : DefsBelow scfg.pre r.2.2.2 r.2.1.defs := by
    rw [h1]
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨x, v, ty, k, hxv, _, hk, rfl⟩ := h4 d hd
      exact ⟨symsBelow_mkSym _ ty _ hk, ((hds _ hxv).2).mono h2⟩
    · exact ⟨(hst.2.1 d hd).1.mono h2, (hst.2.1 d hd).2.mono h2⟩
  refine ⟨h2, ⟨fun y v hv => ?_, ?_⟩, ⟨?_, hdefs, ?_⟩⟩
  · rcases h5 y with hy | ⟨s, v0, v', i, hs, hyv, _, hd⟩
    · have hv' : env.store.get y = some v := by
        have : r.1.store.get y = some v := hv
        rw [hy] at this; exact this
      exact ⟨(henv.1 y v hv').1, (henv.1 y v hv').2.mono h2⟩
    · have hv' : r.1.store.get y = some v := hv
      rw [hs] at hv'
      cases hv'
      exact ⟨(hds _ hyv).1, (hdefs _ hd).1⟩
  · rw [h3]; exact henv.2
  · rw [h1]; exact hst.1.mono h2
  · exact hmemo

/-- What merging needs of a kind of configuration for freshness, for a property `P` of a
    configuration at a counter: the environment at a join of a configuration with `P` at `n` is
    below `n`, dropping variables at a join keeps an environment below `n`, and replacing the
    environment at the join by one below `n` keeps `P` at `n`. -/
def JoinFresh (sh : ProcBodyShape scfg C) (P : C → Nat → Prop) : Prop :=
  (∀ c n e, P c n → sh.merging.joinEnv c = some e → EnvBelow scfg n e) ∧
  (∀ site n e, EnvBelow scfg n e → EnvBelow scfg n (sh.merging.dropAtJoin site e)) ∧
  (∀ c n e, P c n → EnvBelow scfg n e → P (sh.merging.setJoinEnv c e) n)

/-- A merge of two branches whose configurations have `P` and whose path states are below the
    explorer's counter `n` gives a path whose configuration has `P` and whose path state is below
    the counter after the merge, which is at least `n`, when merging keeps freshness (`JoinFresh`)
    and `P` is monotone in the counter. -/
theorem mergeBranches_fresh {sh : ProcBodyShape scfg C} {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hJ : JoinFresh sh P) {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n'))
    (ha : P a.cfg n ∧ StateBelow scfg.pre n a.st) (hb : P b.cfg n ∧ StateBelow scfg.pre n b.st) :
    n ≤ n' ∧ P m.cfg n' ∧ StateBelow scfg.pre n' m.st := by
  obtain ⟨ea, eb, em, st, ds, hea, heb, hm, -, hcfg, hst, -, hn'⟩ := mergeBranches_eq h
  obtain ⟨h1, h2, h3⟩ := mergeEnvs_below hm (hJ.2.1 _ _ _ (hJ.1 _ _ _ ha.1 hea))
    (hJ.2.1 _ _ _ (hJ.1 _ _ _ hb.1 heb)) ha.2 hb.2
  obtain ⟨g1, g2, g3⟩ := nameJoinValues_below n a.st.types b.st.types ds em st h1 h2 h3
  rw [hn']
  refine ⟨g1, ?_, hst ▸ g3⟩
  rw [hcfg]
  exact hJ.2.2 _ _ _ (hPm _ _ _ g1 ha.1) g2

/-- The property of a path freshness keeps: its configuration has `P` at the counter, and its
    path state is below it. -/
private abbrev FreshQ (P : C → Nat → Prop) : Nat → C → PathState → Prop :=
  fun n c st => P c n ∧ StateBelow scfg.pre n st

/-- Merges keep a configuration with `P` and a path state below the counter, when merging keeps
    freshness (`JoinFresh`) and `P` is monotone in the counter. -/
private theorem mergeKeeps_fresh {sh : ProcBodyShape scfg C} {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hJ : JoinFresh sh P) :
    MergeKeeps (σ := σ) sh (FreshQ (scfg := scfg) P) :=
  fun _ _ _ _ _ _ _ _ h ha hb => mergeBranches_fresh hPm hJ h ha hb

/-! ## Freshness of the explorer under any merge policy -/

/-- `FreshQ` is monotone in the counter when `P` is. -/
private theorem freshQ_mono {P : C → Nat → Prop} (hPm : ∀ k n m, n ≤ m → P k n → P k m) :
    ∀ n m c st, n ≤ m → FreshQ (scfg := scfg) P n c st → FreshQ (scfg := scfg) P m c st :=
  fun _ _ _ _ h q => ⟨hPm _ _ _ h q.1, q.2.mono h⟩

/-- Every path still to run has a configuration with `P` and a path state below the counter
    (`InvAt`'s condition) exactly when every one has `FreshQ` (`AllQ`). -/
private theorem invAt_live {P : C → Nat → Prop} {n : Nat} {s : DState C σ} :
    (∀ k ∈ s.liveKeys, P k.1 n ∧ StateBelow scfg.pre n k.2.1) ↔
      AllQ (FreshQ (scfg := scfg) P) n s := by
  unfold DState.liveKeys AllQ
  constructor
  · intro h x hx; exact h x.key (List.mem_map_of_mem hx)
  · intro h k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact h x hx

/-- A `RunStep` of `FreshQ` from a state `InvAt` its counter, whose new ended paths and
    obligations are below the new counter, ends `InvAt` the new counter. -/
private theorem invAt_of_run {P : C → Nat → Prop} {s t : DState C σ} {E : Ended σ → Prop}
    {O : ClientObl σ → Prop} (hI : InvAt (scfg := scfg) P s.next s)
    (h : RunStep (FreshQ (scfg := scfg) P) E O s t)
    (hE : ∀ en, E en →
      StoreBelow scfg.pre t.next en.env.store.get ∧ PcBelow scfg.pre t.next en.st.pc)
    (hO : ∀ co, O co → OblBelow scfg.pre t.next co.obl) :
    InvAt (scfg := scfg) P t.next t := by
  refine ⟨invAt_live.2 h.live, fun en hen => ?_, fun co hco => ?_,
    NodesBelow.of_oblsKept h.nodes (hI.2.2.2.mono h.next)⟩
  · rcases h.ended en hen with h' | h'
    · exact ⟨(hI.2.1 en h').1.mono h.next, (hI.2.1 en h').2.mono h.next⟩
    · exact hE en h'
  · rcases h.obls co hco with h' | h'
    · exact (hI.2.2.1 co h').mono h.next
    · exact hO co h'

/-- Under any merge policy, ending a path that has `P` and a path state below the counter
    keeps `InvAt`. -/
private theorem endPath_fresh {R : Run scfg C σ} {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hJ : (∃ v, R.pol v = true) → JoinFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF)
    (hI : InvAt (scfg := scfg) P s.next s) (hE : P e.cfg s.next ∧ StateBelow scfg.pre s.next e.st) :
    (endPath R s e status).WF ∧ s.next ≤ (endPath R s e status).next ∧
      InvAt (scfg := scfg) P (endPath R s e status).next (endPath R s e status) := by
  have h := endPath_run (freshQ_mono hPm) (fun hp => mergeKeeps_fresh hPm (hJ hp)) s e status hs
    (invAt_live.1 hI.1)
  refine ⟨h.wf, h.next, invAt_of_run hI h (fun en hen => ?_) (fun _ h => h.elim)⟩
  subst hen
  exact ⟨(henv _ _ hE.1).mono h.next, hE.2.1.mono h.next⟩

/-- Under any merge policy, advancing a path that has `P` and a path state below the counter
    keeps `InvAt` at the new counter, when steps keep `P` (`StepFresh`), `P` gives a store below
    the counter, and merging keeps freshness if the policy ever merges (`JoinFresh`). -/
private theorem stepPath_fresh {R : Run scfg C σ} {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hstep : StepFresh R.sh P)
    (hJ : (∃ v, R.pol v = true) → JoinFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get)
    (s : DState C σ) (e : Entry C σ) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (hI : InvAt (scfg := scfg) P s.next s) (hE : P e.cfg s.next ∧ StateBelow scfg.pre s.next e.st) :
    (stepPath R s e).WF ∧ s.next ≤ (stepPath R s e).next ∧
      InvAt (scfg := scfg) P (stepPath R s e).next (stepPath R s e) := by
  unfold stepPath
  split
  · exact endPath_fresh hPm hJ henv s e _ hs hI hE
  · split
    · exact endPath_fresh hPm hJ henv s e _ hs hI hE
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact endPath_fresh hPm hJ henv s e _ hs hI hE
      have hout : ∀ x ∈ outs, s.next ≤ x.2.next ∧ PathBelow scfg.pre x.2.next x.2 ∧
          ∀ k', x.1 = .ok k' → P k' x.2.next := by
        rw [← houts]; exact hstep (b + 1) s.next e.cfg e.st hE.1 hE.2
      have hN : s.next ≤ (recordStep R s e outs).next ∧
          ∀ x ∈ outs, x.2.next ≤ (recordStep R s e outs).next := by
        unfold recordStep
        exact foldl_max_le _ (fun n x => ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩) outs _
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, he3, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      have hf3 := openJoin_frame R.sh (recordStep R s e outs) e outs
      generalize (recordStep R s e outs).next = N at hN hf3
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 he3 hk3 hf3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 he3 hk3 hf3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have he3' : s3.ended = s.ended := he3
      have hk3' : s3.live = s.live := hk3
      have ho3' : s3.obls = s.obls := hf3.1
      have hx3' : s3.next = N := hf3.2
      have hI' := hI.mono hPm hN.1
      have hseg : ∀ x ∈ outs, ∀ o ∈ x.2.segment, OblBelow scfg.pre N o := fun x hx o ho =>
        ((hout x hx).2.1.2 o ho).mono (hN.2 x hx)
      have hpt := placeInTree_fresh (pre := scfg.pre) s3.nodes e outs (hn3' ▸ hI'.2.2.2) hseg
      generalize placeInTree s3.nodes e outs = pt at hpt
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at hpt ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      have hI4 :
          InvAt (scfg := scfg) P ({ s3 with nodes } : DState C σ).next { s3 with nodes } := by
        show InvAt (scfg := scfg) P s3.next _
        rw [hx3']
        refine ⟨fun k hk => hI'.1 k ?_, fun en hen => hI'.2.1 en (he3' ▸ hen),
          fun co hco => hI'.2.2.1 co (ho3' ▸ hco), hpt.1⟩
        have hk' : k ∈ s3.liveKeys := hk
        unfold DState.liveKeys at hk' ⊢
        rwa [hk3'] at hk'
      have h := foldr_run (freshQ_mono hPm) (fun hp => mergeKeeps_fresh hPm (hJ hp)) e b outs mkJoin
        s.nextRegion s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl (invAt_live.1 hI4.1)
        (fun t ht c' hc => by
          have hto := hpt.2 t ht
          obtain ⟨_, h2, h3⟩ := hout _ hto
          show FreshQ P s3.next c' { t.2.1 with segment := [] }
          rw [hx3']
          exact ⟨hPm _ _ _ (hN.2 _ hto) (h3 c' hc), h2.stateBelow.mono (hN.2 _ hto)⟩)
      refine ⟨h.wf, ?_, invAt_of_run hI4 h (fun en ⟨t, ht, h2, h1⟩ => ?_)
        (fun co ⟨t, ht, hco⟩ => ?_)⟩
      · exact Nat.le_trans hN.1 (hx3' ▸ h.next)
      · have hto := hpt.2 t ht
        have hle : N ≤ (targets.foldr (placeTarget R e b outs mkJoin s.nextRegion)
            { s3 with nodes }).next := hx3' ▸ h.next
        refine ⟨?_, ?_⟩
        · rcases h1 with h1 | ⟨c', hc', h1⟩
          · exact h1 ▸ (henv _ _ hE.1).mono (Nat.le_trans hN.1 hle)
          · exact h1 ▸ (henv _ _ ((hout _ hto).2.2 c' hc')).mono
              (Nat.le_trans (hN.2 _ hto) hle)
        rw [h2]
        exact PcBelow.mono (hout _ hto).2.1.pc (Nat.le_trans (hN.2 _ hto) hle)
      · exact (hseg _ (hpt.2 t ht) _ hco).mono (hx3' ▸ h.next)

/-- Under any merge policy, the explorer's loop from a state `InvAt` its counter ends with a
    result `ExploredBelow` its counter, which is at least the start's. -/
private theorem go_fresh {R : Run scfg C σ} (hcol : R.collect = true)
    {P : C → Nat → Prop} (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hstep : StepFresh R.sh P)
    (hJ : (∃ v, R.pol v = true) → JoinFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → InvAt (scfg := scfg) P s.next s →
      s.next ≤ (exploreWith.go R.sh R finishF fuel s).next ∧
      ExploredBelow scfg.pre (exploreWith.go R.sh R finishF fuel s).next
        (exploreWith.go R.sh R finishF fuel s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hI
    simp only [exploreWith.go, hcol]
    obtain ⟨h1, h2⟩ := markUnfinished_fresh R.sh henv s .outOfWork hI
    refine ⟨Nat.le_of_eq h2.symm, ?_⟩
    rw [← h2] at h1
    exact exploredBelow_finish h1
  | succ fuel ih =>
    intro s hs hI
    simp only [exploreWith.go, hcol]
    split
    · obtain ⟨h1, h2⟩ := markUnfinished_fresh R.sh henv s .overPathLimit hI
      refine ⟨Nat.le_of_eq h2.symm, ?_⟩
      rw [← h2] at h1
      exact exploredBelow_finish h1
    · split
      · split
        · exact ⟨Nat.le_refl _, exploredBelow_finish hI⟩
        · obtain ⟨hn, he, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          obtain ⟨ho, hx⟩ := releaseWaiting_frame s
          have hI' : InvAt (scfg := scfg) P (releaseWaiting s).next (releaseWaiting s) := by
            rw [hx]
            exact ⟨fun k hk => hI.1 k (hl.mem_iff.1 hk), he ▸ hI.2.1,
              fun co hco => hI.2.2.1 co (ho ▸ hco), hn ▸ hI.2.2.2⟩
          obtain ⟨h1, h2⟩ := ih _ (releaseWaiting_ok s hs).2 hI'
          exact ⟨hx ▸ h1, h2⟩
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hkeys : s.liveKeys = e.key :: s0.liveKeys := by
          simp [DState.liveKeys, DState.live, hwork, s0]
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        have hI0 : InvAt (scfg := scfg) P s0.next s0 :=
          ⟨fun k hk => hI.1 k (hkeys ▸ List.mem_cons_of_mem _ hk), hI.2.1, hI.2.2.1, hI.2.2.2⟩
        have hE := hI.1 e.key (hkeys ▸ List.mem_cons_self ..)
        obtain ⟨g0, g1, g2⟩ := stepPath_fresh hPm hstep hJ henv s0 e hs0 he hI0 hE
        obtain ⟨h1, h2⟩ := ih _ g0 g2
        exact ⟨Nat.le_trans g1 h1, h2⟩

/-- **Under any merge policy, a run mentions only symbols below its final counter.** The final
    counter is at least the start's, and every ended path's store and path condition, every
    recorded obligation and every obligation in the tree mention only symbols below it
    (`ExploredBelow`; it does not cover `Result.unreached`). Given:
    * `hj`: the start has no open joins;
    * `hPm`: `P` is monotone in the counter;
    * `hstep` (`StepFresh`): steps keep `P`;
    * `henv`: `P` gives a store below the counter;
    * `hjoin` (`JoinFresh`), if the policy ever merges: merging keeps `P` and the environment
      below the counter;
    * `hstart`, `hst` (`StateBelow`): the start has `P`, its path condition and definitions are
      below its counter, and its memo records only definitions.

    This bounds the symbols; it does not say that different paths' symbols differ. -/
theorem exploreWith_fresh {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {pol : MergePolicy} {proc : String}
    (hj : start.joins = []) {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hstep : StepFresh sh P)
    (hjoin : (∃ v, pol v = true) → JoinFresh sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (sh.env k)).store.get)
    (hstart : P start.cfg start.st.next) (hst : StateBelow scfg.pre start.st.next start.st) :
    start.st.next ≤ (exploreWith sh maxSteps start cl pol proc).next ∧
      ExploredBelow scfg.pre (exploreWith sh maxSteps start cl pol proc).next
        (exploreWith sh maxSteps start cl pol proc) := by
  have h := go_fresh (R := { sh, cl, pol, proc }) rfl hPm hstep hjoin henv maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨fun k hk => by
      simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; exact ⟨hstart, hst⟩,
     fun en hen => by simp at hen,
     fun co hco => by simp at hco,
     fun k nd hk o ho => by
      cases k with
      | zero =>
        simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk; simp at ho
      | succ k => simp at hk⟩
  unfold exploreWith
  exact h

/-! ## Structured and CFG bodies -/

/-- A structured body meets what merging needs for freshness (`JoinFresh`), for configurations
    below the counter (`CfgBelow`): the environment at a join is below the counter, and putting
    an environment below the counter back at the join keeps the configuration below it. -/
theorem structuredShape_joinFresh (scfg : ExploreCfg) :
    JoinFresh (structuredShape scfg) (fun k n => CfgBelow scfg n k) := by
  letI := symLang scfg
  refine ⟨fun c n e hc he => ?_, fun _ _ _ h => h, fun c n e hc he => ?_⟩
  · have hd := CfgBelow.deepest hc
    change (match deepest c with | .terminal e => some e | _ => none) = some e at he
    split at he
    · rename_i e' hde
      cases he
      rw [hde] at hd
      exact hd
    · cases he
  · exact CfgBelow.replaceDeepest he hc

/-- A CFG body meets what merging needs for freshness (`JoinFresh`), for configurations below
    the counter (`BlockCfgBelow`): the environment at a join is below the counter, dropping
    variables at the join keeps it below the counter, and putting an environment below the
    counter back at the join keeps the configuration below it. -/
theorem cfgShape_joinFresh (scfg : ExploreCfg) (g : Core.DetCFG) :
    JoinFresh (cfgShape scfg g) (fun k n => BlockCfgBelow scfg n k) := by
  letI := symLang scfg
  refine ⟨fun c n e hc he => ?_, fun site n e h => ?_, fun c n e hc he => ?_⟩
  · cases c with
    | atBlock => cases he; exact hc.2
    | inBlock => cases he
    | terminal => cases he; exact hc
  · cases site with
    | block j =>
      refine ⟨?_, h.2⟩
      rw [(cfgShape_dropAtJoin_block g j e).2]
      exact storeBelow_dropVars _ h.1
    | _ => exact h
  · cases c with
    | atBlock => exact ⟨hc.1, he⟩
    | inBlock => exact hc
    | terminal => exact he

/-- **Under `per-path`, a run mentions only symbols below its final counter.**
    `exploreWith_fresh` for the policy that never merges, without its premise on merges
    (`hjoin`). Given:
    * `hj`: the start has no open joins;
    * `hPm`: `P` is monotone in the counter;
    * `hstep` (`StepFresh`): steps keep `P`;
    * `henv`: `P` gives a store below the counter;
    * `hstart`, `hst` (`StateBelow`): the start has `P`, its path condition and definitions are
      below its counter, and its memo records only definitions. -/
theorem exploreWith_fresh_never {sh : ProcBodyShape scfg C} {maxSteps : Nat} {start : Entry C σ}
    {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = []) {P : C → Nat → Prop} (hPm : ∀ k n m, n ≤ m → P k n → P k m)
    (hstep : StepFresh sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (sh.env k)).store.get)
    (hstart : P start.cfg start.st.next) (hst : StateBelow scfg.pre start.st.next start.st) :
    start.st.next ≤ (exploreWith sh maxSteps start cl .never proc).next ∧
      ExploredBelow scfg.pre (exploreWith sh maxSteps start cl .never proc).next
        (exploreWith sh maxSteps start cl .never proc) :=
  exploreWith_fresh hj hPm hstep (fun h => absurd h MergePolicy.never_merges) henv hstart hst

/-- **Under any merge policy, a run on a structured body mentions only symbols below its final
    counter.** The final counter is at least the start's, and the run is `ExploredBelow` it,
    under the merge policy `pol` (by default the policy that never merges). Given:
    * `hj`: the start has no open joins;
    * `hstart` (`CfgBelow`): the start configuration's stores are below the start's counter, its
      statements name no symbol, and its factory is well formed;
    * `hst` (`StateBelow`): the start's path condition and definitions are below its counter,
      and its memo records only definitions.

    Without `pol` the theorem is about the policy that never merges; for a run under another
    policy `p`, pass `(pol := p)`. -/
theorem structured_exploreWith_fresh {maxSteps : Nat} {start : Entry (StmtConfig scfg) σ}
    {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = []) (hstart : CfgBelow scfg start.st.next start.cfg)
    (hst : StateBelow scfg.pre start.st.next start.st) (pol : MergePolicy := .never) :
    start.st.next ≤ (exploreWith (structuredShape scfg) maxSteps start cl pol proc).next ∧
      ExploredBelow scfg.pre
        (exploreWith (structuredShape scfg) maxSteps start cl pol proc).next
        (exploreWith (structuredShape scfg) maxSteps start cl pol proc) :=
  exploreWith_fresh (P := fun k n => CfgBelow scfg n k) hj
    (fun _ _ _ h hk => CfgBelow.mono h hk)
    (fun fuel seed k st hk hpc o ho =>
      let h := structured_step_seed_fresh fuel seed k st hk hpc.1 hpc.2.1 hpc.2.2 o ho
      ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun _ => structuredShape_joinFresh scfg) (fun _ _ hk => (CfgBelow.getEnv hk).1) hstart hst

/-- **Under any merge policy, a run on a CFG body mentions only symbols below its final
    counter.** As `structured_exploreWith_fresh`, with `hstart` (`BlockCfgBelow`) for a CFG
    start configuration; needs `hj`, `hstart`, `hst`, and takes the policy `pol` (by default
    the policy that never merges; pass `(pol := p)` for another policy `p`). -/
theorem cfg_exploreWith_fresh {g : Core.DetCFG} {maxSteps : Nat}
    {start : Entry (BlockConfig scfg) σ} {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = [])
    (hstart : BlockCfgBelow scfg start.st.next start.cfg)
    (hst : StateBelow scfg.pre start.st.next start.st) (pol : MergePolicy := .never) :
    start.st.next ≤ (exploreWith (cfgShape scfg g) maxSteps start cl pol proc).next ∧
      ExploredBelow scfg.pre (exploreWith (cfgShape scfg g) maxSteps start cl pol proc).next
        (exploreWith (cfgShape scfg g) maxSteps start cl pol proc) :=
  exploreWith_fresh (P := fun k n => BlockCfgBelow scfg n k) hj
    (fun _ _ _ h hk => BlockCfgBelow.mono h hk)
    (fun fuel seed k st hk hpc o ho =>
      let h := cfg_step_seed_fresh g fuel seed k st hk hpc.1 hpc.2.1 hpc.2.2 o ho
      ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun _ => cfgShape_joinFresh scfg g) (fun _ _ hk => (BlockCfgBelow.env hk).1) hstart hst

/-- **Under any merge policy, a procedure's run mentions only symbols below its final
    counter.** Every ended path's store and path condition, every recorded obligation and every
    obligation in the tree of `exploreProcWith` under the merge policy `pol` (by default the
    policy that never merges) mention only symbols with the run's prefix below its final counter
    (`ExploredBelow`). Given:
    * `hF` (`FactoryWF`): the factory is well formed;
    * `hfree` (`ProcNamesFree`): if the caller sets `procNamesFree` (`free`), no name of `p`
      starts with the symbol prefix.

    `pol` comes last so that calls without it mean the policy that never merges; pass
    `(pol := p)` for another policy `p`. -/
theorem exploreProcWith_fresh {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String)
    (hF : FactoryWF F) (free : Bool := false)
    (hfree : ProcNamesFree free p := by simp [ProcNamesFree]) (pol : MergePolicy := .never) :
    ExploredBelow (procSymPrefix p extraNames tag free)
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := pol)
        (procNamesFree := free)).next
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag (pol := pol)
        (procNamesFree := free)) := by
  unfold exploreProcWith
  dsimp only
  split
  · rename_i body _ hb
    exact exploredBelow_result (Result.addUnreached_nodes _ _)
      (structured_exploreWith_fresh rfl
        (procStart_structured_below cfg F p extraNames tag hb hF free hfree)
        ⟨(fun _ h => by cases h), (fun _ h => by cases h), MemoSound.empty _⟩ pol).2
  · rename_i g _ hb
    exact exploredBelow_result (Result.addUnreached_nodes _ _)
      (cfg_exploreWith_fresh rfl
        (procStart_cfg_below cfg F p extraNames tag hb hF free hfree)
        ⟨(fun _ h => by cases h), (fun _ h => by cases h), MemoSound.empty _⟩ pol).2
  · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩

end

end Core.SymExec
