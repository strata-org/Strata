/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorerMerging

/-! # Coverage of the path explorer under any merge policy

The coverage argument of `PathExplorerCoverage`, for every merge policy. The proof follows one
path. It tracks a property `Q` of every path still to run and a property `Wt` of the followed
path, at the explorer's counter and a ghost of the run (`RunProps`); `Wt` also takes the
obligations the followed path's steps recorded, oldest first. Merges keep both.

`exploreWith_covers_anyPolicy`: if every step keeps `Q` on its outcomes and `Wt` on one of them, or
`B` holds (`StepClosedG`), then some ended path finished or is infeasible with `Q` and `Wt`, or
`B` held at some configuration with `Q` and `Wt`. The obligations `Wt` holds with are those
along a way through the run's tree to the ended path's node (`Way`); for `B`, they start those
of a way to some node. Each obligation on a way is one of the run's (`Way.mem_obligations`). A
`Wt` that ignores its list says nothing about the run's obligations, and the `B` case ties the
configuration to the run only through `Q` and `Wt`.

Every theorem here holds for every merge policy (`never`, `always`, `pathsAbove n`), except
`exploreWith_covers` and, for a complete run, `exploreWith_covers_complete`, which are about the
policy that never merges; `exploreWith_covers_anyPolicy` is their form for every policy.

Coverage with obligations under any merge policy: `exploreWith_covers_obls_anyPolicy` (and
`exploreWith_covers_obls_anyPolicy_complete` for a complete run), for a property that steps keep
with their obligations (`StepClosedObls`) and merges keep from either branch; the obligations
are those along a way through the run's tree. It is the form of `exploreWith_covers_obls` for every
merge policy, with a way through the tree (`Way`) for the way to a node (`chainObls`). -/

namespace Core.SymExec
open Imperative Lambda

public section

variable {scfg : ExploreCfg} {C σ G : Type} {Γ : Ghost G} {pol : MergePolicy}

/-- Every step keeps `Q` on all its outcomes that continue, and `Wt` on one outcome, unless `B`
    holds. Take a configuration that has not ended and has `Q` at the explorer's counter `n` and
    ghost `g`, and take any step budget; the step starts from the counter `n` (`stepInput`).
    Then for some ghost `g'` that agrees with `g` below `n` (`Γ.E`):
    * every outcome that continues has `Q`, at its own counter and `g'`;
    * if the configuration also has `Wt` with obligations `os`, then `B` holds there with `os`,
      or some outcome stops, or some outcome continues with `Wt`, at its own counter and `g'`,
      with `os` followed by the obligations the step recorded, oldest first. -/
def StepClosedG (sh : ProcBodyShape scfg C) (X : RunProps sh σ pol Γ)
    (B : Nat → G → C → PathState → List Obl → Prop) : Prop :=
  ∀ n g c st, X.Q n g c st → sh.ended c = none → ∀ fuel, ∃ g', Γ.E n g g' ∧
    (∀ x ∈ sh.step fuel c scfg (stepInput sh c st n),
      ∀ c', x.1 = .ok c' → X.Q x.2.next g' c' { x.2 with segment := [] }) ∧
    (∀ os, X.Wt n g c st os → B n g c st os ∨ ∃ x ∈ sh.step fuel c scfg (stepInput sh c st n),
      (∃ c', x.1 = .ok c' ∧
        X.Wt x.2.next g' c' { x.2 with segment := [] } (os ++ x.2.segment.reverse)) ∨
        ∃ r, x.1 = .stop r)

/-- `B` held at a path with `Q` and `Wt`, with obligations that start those of a way through the
    tree `nodes`. -/
private def BlockedG {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ)
    (B : Nat → G → C → PathState → List Obl → Prop) (nodes : Array Node) : Prop :=
  ∃ n g c st os, X.Q n g c st ∧ X.Wt n g c st os ∧ B n g c st os ∧
    ∃ i os' stk, os <+: os' ∧ Way nodes i os' stk

/-- `BlockedG` carries over to a tree that extends it (`TreeExtends`). -/
private theorem BlockedG.extend {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {B : Nat → G → C → PathState → List Obl → Prop} {na nb : Array Node} (ht : TreeExtends na nb)
    (h : BlockedG X B na) : BlockedG X B nb :=
  let ⟨n, g, c, st, os, hq, hw, hb, i, os', stk, hp, hway⟩ := h
  ⟨n, g, c, st, os, hq, hw, hb, i, os', stk, hp, hway.extend ht⟩

/-- The coverage invariant: some path still to run has `Wt` (`HasWt`), or an ended path ended
    at a configuration with `Q` and `Wt` (`EndedW`), or `B` held at a path with `Q` and `Wt`
    (`BlockedG`), with the obligations of a way through the tree. -/
private def WitnessG (sh : ProcBodyShape scfg C) (X : RunProps sh σ pol Γ)
    (B : Nat → G → C → PathState → List Obl → Prop) (s : DState C σ) (g : G) : Prop :=
  HasWt X.Wt s.next g s ∨ EndedW sh X s.ended s.nodes ∨ BlockedG X B s.nodes

/-- Ending the path `e`, being placed, keeps `Q` for the paths still to run and extends the tree;
    if `e` has `Wt` with the obligations of a way to its node, the result records it as an ended
    path, which is `EndsWith` when `hst` says so. -/
private theorem endPath_cover {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ)
    (hcol : R.collect = true)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (g : G) (hs : s.WF)
    (hJ : JW s [e.item] []) (hsib : SibW R.sh X.NeedsSib s fun _ _ => True)
    (hA : AllQ X.Q s.next g s)
    (hst : ∀ os, X.Wt s.next g e.cfg e.st os →
      EndsWith R.sh (X.Holds os) (Ended.ofEntry R.sh e status)) :
    ∃ g', (endPath R s e status).WF ∧ (∀ en ∈ s.ended, en ∈ (endPath R s e status).ended) ∧
      TreeExtends s.nodes (endPath R s e status).nodes ∧
      AllQ X.Q (endPath R s e status).next g' (endPath R s e status) ∧
      (HasWt X.Wt s.next g s → HasWt X.Wt (endPath R s e status).next g' (endPath R s e status)) ∧
      (WtAt X.Wt s.next g s.nodes e →
        EndedW R.sh X (endPath R s e status).ended (endPath R s e status).nodes) := by
  obtain ⟨g', h, hin, hs'⟩ := endPath_run X s e status g [] [] hs hJ hsib hA
  exact ⟨g', h.wf, h.keep, h.tree, h.live, h.wit, fun ⟨os, stk, hw, hway, _⟩ =>
    ⟨_, hin hcol, os, hst os hw, fun hne => ⟨hs' hne, stk, hway.extend h.tree⟩⟩⟩

/-- The node of a path still to run is not the node of the path being placed. -/
private theorem JW.node_ne {s : DState C σ} {e x : Entry C σ} (hJ : JW s [e.item] [])
    (hx : x ∈ s.live) : x.node ≠ e.node := by
  have hnd := hJ.nodesNodup
  simp only [DState.items, List.map_append, List.map_map, List.map_cons, List.map_nil] at hnd
  intro he
  have := (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩) e.node
    (List.mem_singleton_self _)
  exact this he

/-- Advancing the path `e`, being placed, which has `Q`, keeps `Q` for the paths still to run,
    the paths with `Wt`, the ended paths with `Wt` (`EndedW`) and `B` (`BlockedG`); if `e` has
    `Wt` with the obligations of a way to its node, the result has a path with `Wt`, or an ended
    path `EndedW`, or `B` held at `e` (`BlockedG`). -/
private theorem stepPath_cover {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ)
    (hcol : R.collect = true) {B : Nat → G → C → PathState → List Obl → Prop}
    (hcl : StepClosedG R.sh X B) (s : DState C σ) (e : Entry C σ) (g : G) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hJ : JW s [e.item] [])
    (hsib : SibW R.sh X.NeedsSib s fun S O =>
      SibEntry S O e.joins e.cfg ∧ ∀ j ∈ e.joins.head?, S.Within j.site e.cfg)
    (hA : AllQ X.Q s.next g s) (hq : X.Q s.next g e.cfg e.st) :
    ∃ g', (stepPath R s e).WF ∧ (∀ en ∈ s.ended, en ∈ (stepPath R s e).ended) ∧
      AllQ X.Q (stepPath R s e).next g' (stepPath R s e) ∧
      (HasWt X.Wt s.next g s → HasWt X.Wt (stepPath R s e).next g' (stepPath R s e)) ∧
      (EndedW R.sh X s.ended s.nodes →
        EndedW R.sh X (stepPath R s e).ended (stepPath R s e).nodes) ∧
      (BlockedG X B s.nodes → BlockedG X B (stepPath R s e).nodes) ∧
      (WtAt X.Wt s.next g s.nodes e →
        HasWt X.Wt (stepPath R s e).next g' (stepPath R s e) ∨
          EndedW R.sh X (stepPath R s e).ended (stepPath R s e).nodes ∨
          BlockedG X B (stepPath R s e).nodes) := by
  have hend : ∀ status, (R.sh.ended e.cfg = some status ∨ ∃ r, status = .stopped r) →
      ∃ g', (endPath R s e status).WF ∧ (∀ en ∈ s.ended, en ∈ (endPath R s e status).ended) ∧
        AllQ X.Q (endPath R s e status).next g' (endPath R s e status) ∧
        (HasWt X.Wt s.next g s →
          HasWt X.Wt (endPath R s e status).next g' (endPath R s e status)) ∧
        (EndedW R.sh X s.ended s.nodes →
          EndedW R.sh X (endPath R s e status).ended (endPath R s e status).nodes) ∧
        (BlockedG X B s.nodes → BlockedG X B (endPath R s e status).nodes) ∧
        (WtAt X.Wt s.next g s.nodes e →
          HasWt X.Wt (endPath R s e status).next g' (endPath R s e status) ∨
            EndedW R.sh X (endPath R s e status).ended (endPath R s e status).nodes ∨
            BlockedG X B (endPath R s e status).nodes) := by
    intro status hstatus
    obtain ⟨g', h1, h3, hsm, h4, h5, h6⟩ := endPath_cover X hcol s e status g hs hJ
      (hsib.imp fun _ _ h1 _ => ⟨h1, trivial⟩) hA
      (fun os hw => by
        rcases hstatus with hst | ⟨r, rfl⟩
        · exact ⟨fun hf => ⟨e.cfg, ⟨s.next, g, hq, hw⟩, rfl, hf ▸ hst⟩,
            fun l hl => ⟨e.cfg, ⟨s.next, g, hq, hw⟩, .inl (hl ▸ hst)⟩⟩
        · exact endsWith_stopped _ _ rfl)
    exact ⟨g', h1, h3, h4, h5, fun h => h.mono h3 hsm, fun h => h.extend hsm,
      fun hw => .inr (.inl (h6 hw))⟩
  unfold stepPath
  split
  · rename_i status hst
    exact hend status (.inl hst)
  · rename_i hnone
    split
    · exact hend _ (.inr ⟨_, rfl⟩)
    · rename_i b _
      dsimp only
      obtain ⟨g1, hE1, hout, hwt⟩ := hcl s.next g e.cfg e.st hq hnone (b + 1)
      have hsb := sibW_openJoin (recordStep R s e
        (R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next))) e (b + 1)
        (stepInput R.sh e.cfg e.st s.next) hs he
        (hsib.imp fun _ _ h1 h2 => ⟨h1.mono (fun _ hx => hx) (fun _ hx => hx), h2⟩)
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs at hout hwt hsb ⊢
      split
      · exact hend _ (.inr ⟨_, rfl⟩)
      rename_i hne
      have hne' : outs ≠ [] := fun h' => hne (by rw [h']; rfl)
      have hJr : JW (recordStep R s e outs) [e.item] [] := hJ
      have hjw := jw_step R.sh (s := recordStep R s e outs) outs hne' hJr
      have hself := fun (os : List Obl) (stk : List Nat)
          (hw : Way (recordStep R s e outs).nodes e.node os stk)
          (hj : (e.joins.map (·.node)).Sublist stk) =>
        step_way_self R.sh (s := recordStep R s e outs) outs hJr hw hj
      have hother := fun (i : Nat) (os : List Obl) (stk : List Nat)
          (hw : Way (recordStep R s e outs).nodes i os stk) (hi : i ≠ e.node) =>
        step_way_other R.sh (s := recordStep R s e outs) outs hJr hw hi
      have hpre := fun (i : Nat) (os : List Obl) (stk : List Nat)
          (hw : Way (recordStep R s e outs).nodes i os stk) =>
        step_way_prefix R.sh (s := recordStep R s e outs) outs hJr hw
      obtain ⟨hlt, hrun, -⟩ := hJ.running e.item (List.mem_append_right _ List.mem_cons_self)
      have hpj := placeInTree_joins (recordStep R s e outs).nodes e outs hlt
      have hN : s.next ≤ (recordStep R s e outs).next ∧
          ∀ x ∈ outs, x.2.next ≤ (recordStep R s e outs).next := by
        unfold recordStep
        exact foldl_max_le _ (fun n x => ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩) outs _
      have hw2 : (recordStep R s e outs).WF := hs
      have hn2 : (recordStep R s e outs).nodes = s.nodes := rfl
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, he3, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      have hf3 := openJoin_frame R.sh (recordStep R s e outs) e outs
      generalize (recordStep R s e outs).next = N at hN hf3
      rw [hn2] at hn3 hpj
      revert hsb hjw hself hother hpre
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 he3 hk3 hf3 hn3
      intro hsb hjw hself hother hpre
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 he3 hk3 hf3 hn3 hjw hself hother hpre hsb ⊢
      have he3' : s3.ended = s.ended := he3
      have hk3' : s3.live = s.live := hk3
      have hx3' : s3.next = N := hf3.2
      have hn3' : s3.nodes = s.nodes := hn3
      rw [hn3'] at hjw hself hother hpre ⊢
      have hpt := placeInTree_outs s.nodes e outs
      have htg' := placeInTree_targets s.nodes e outs
      revert hjw hself hother hpre
      generalize placeInTree s.nodes e outs = pt at hpt htg' hpj
      intro hjw hself hother hpre
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at hpt htg' hpj hjw hself hother hpre ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      have hA4 : AllQ X.Q ({ s3 with nodes } : DState C σ).next g1 { s3 with nodes } := by
        intro x hx
        have hx' : x ∈ s.live := hk3' ▸ hx
        show X.Q s3.next g1 x.cfg x.st
        rw [hx3']
        exact X.qmono hN.1 hE1 (hA x hx')
      obtain ⟨g2, h, hwt2⟩ := foldr_run X e b outs mkJoin s.nextRegion s3.waiting.size hj3
        targets { s3 with nodes } g1 [] [] hw4 rfl hjw
        (hsb.imp fun _ _ h1 h2 => ⟨h1.mono (fun _ hx => hx) (fun _ hx => hx),
          fun t ht c' hc => h2 _ (hpt t ht) c' hc _⟩) hA4
        (fun t ht c' hc => by
          have hto := hpt t ht
          show X.Q s3.next g1 c' { t.2.1 with segment := [] }
          rw [hx3']
          exact X.qmono (hN.2 _ hto) (Γ.refl _ _) (hout _ hto c' hc))
      refine ⟨g2, h.wf, fun en hen => h.keep en (he3' ▸ hen), h.live, fun ⟨x, hx, hwx⟩ => ?_,
        fun hen => ?_, fun hb => ?_, fun hw => ?_⟩
      · refine h.wit ⟨x, hk3' ▸ hx, ?_⟩
        obtain ⟨os, stk, hwo, hway, hsub⟩ := hwx
        refine ⟨os, stk, ?_, (hother _ _ _ hway (JW.node_ne hJ hx)), hsub⟩
        show X.Wt s3.next g1 x.cfg x.st os
        rw [hx3']
        exact X.wmono hN.1 hE1 (hA x hx) hwo
      · obtain ⟨en, hen, os, hew, hst⟩ := hen
        refine EndedW.mono (fun en' h' => h.keep en' (he3' ▸ h')) h.tree
          ⟨en, hen, os, hew, fun hne => ?_⟩
        obtain ⟨h1, stk, hway⟩ := hst hne
        have hne' : en.node ≠ e.node := by
          intro he'; rw [he', hrun] at h1; exact hne h1.symm
        obtain ⟨n, hn, -⟩ := node_of_status h1 hne
        have hlt' : en.node < s.nodes.size := (Array.getElem?_eq_some_iff.1 hn).1
        exact ⟨((hpj.2.2.1 en.node hlt' hne').1).trans h1, stk, hother _ _ _ hway hne'⟩
      · obtain ⟨n, g', c, st, os, hq', hw', hb', i, os', stk, hp, hway⟩ := hb
        obtain ⟨os'', hp', hway'⟩ := hpre _ _ _ hway
        exact BlockedG.extend h.tree ⟨n, g', c, st, os, hq', hw', hb', i, os'', stk, hp.trans hp',
          hway'⟩
      · obtain ⟨os, stk, hwo, hway, hsub⟩ := hw
        rcases hwt os hwo with hb | ⟨x, hx, hfol⟩
        · obtain ⟨os'', hp', hway'⟩ := hpre _ _ _ hway
          exact .inr (.inr (BlockedG.extend h.tree ⟨_, _, _, _, os, hq, hwo, hb, e.node, os'', stk,
            hp', hway'⟩))
        · obtain ⟨i, side, hi⟩ := htg' x hx
          obtain ⟨stk', hway', hsub'⟩ := hself _ _ hway hsub (x.1, x.2, i, side) hi
          have hfol' : TargetFollowed X ({ s3 with nodes } : DState C σ).next g1
              (os ++ x.2.segment.reverse) (x.1, x.2, i, side) := by
            show TargetFollowed X s3.next g1 _ (x.1, x.2, i, side)
            rw [hx3']
            rcases hfol with ⟨c', hc, hwc⟩ | hr
            · exact .inl ⟨c', hc, X.wmono (hN.2 _ hx) (Γ.refl _ _)
                (hout _ hx c' hc) hwc⟩
            · exact .inr hr
          rcases hwt2 _ hi _ stk' hfol' hway' hsub' with h1 | h1
          · exact .inl h1
          · exact .inr (.inl (h1 hcol))

/-- Recording the paths still to run when the run stops early keeps the coverage invariant as an
    ended path, for a default status that is neither `finished` nor `infeasible`. -/
private theorem markUnfinished_cover {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {B : Nat → G → C → PathState → List Obl → Prop} {s : DState C σ} {g : G}
    {status : NodeStatus} (hd : status ≠ .finished) (hdi : ∀ l, status ≠ .infeasible l)
    (hJ : JW s [] []) (hA : AllQ X.Q s.next g s) (h : WitnessG sh X B s g) :
    EndedW sh X (markUnfinished sh s status).ended (markUnfinished sh s status).nodes ∨
      BlockedG X B (markUnfinished sh s status).nodes := by
  obtain ⟨h1, h2⟩ := markUnfinished_ended sh s status
  obtain ⟨hsm, hst⟩ := markUnfinished_treeExtends sh hJ status true
  rcases h with ⟨y, hy, os, stk, hw, hway, -⟩ | he | hb
  · exact .inl ⟨_, h2 y hy, os,
      ⟨fun hf => ⟨y.cfg, ⟨s.next, g, hA y hy, hw⟩, rfl, getD_of_ne hd hf⟩,
        fun l hl => ⟨y.cfg, ⟨s.next, g, hA y hy, hw⟩, .inl (getD_of_ne (hdi l) hl)⟩⟩,
      fun hne => ⟨hst y hy hne, stk, hway.extend hsm⟩⟩
  · exact .inl (he.mono h1 hsm)
  · exact .inr (hb.extend hsm)

/-- Each path still to run is, with its joins or with none, a path still to run after putting
    every waiting path back on the worklist. -/
private theorem releaseWaiting_entries (s : DState C σ) :
    ∀ y ∈ s.live, ∃ x ∈ (releaseWaiting s).live, x = y ∨ x = { y with joins := [] } := by
  have hfold : ∀ (l : List (Entry C σ)) (t : DState C σ),
      (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).work =
          l.reverse.map (fun p => { p with joins := [] }) ++ t.work ∧
        (l.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t).waiting =
          t.waiting := by
    intro l
    induction l with
    | nil => intro t; simp
    | cons p l ih =>
      intro t
      rw [List.foldl_cons]
      obtain ⟨a, b⟩ := ih { t with work := { p with joins := [] } :: t.work }
      exact ⟨by rw [a]; simp, b⟩
  obtain ⟨h1, h2⟩ := hfold s.waiting.toList.flatten
    { s with waiting := s.waiting.map (fun _ => []), waitingCount := 0 }
  intro y hy
  have hl : ∀ x, x ∈ (releaseWaiting s).live ↔
      x ∈ s.waiting.toList.flatten.reverse.map (fun p => { p with joins := [] }) ∨
        x ∈ s.work := by
    intro x
    have hnil : ((s.waiting.map (fun _ => ([] : List (Entry C σ)))).toList).flatten = [] := by
      simp only [Array.toList_map]
      induction s.waiting.toList <;> simp_all
    simp only [releaseWaiting, DState.live]
    rw [h1, h2]
    simp only [hnil, List.append_nil, List.mem_append]
  simp only [DState.live, List.mem_append] at hy
  rcases hy with hy | hy
  · exact ⟨y, (hl y).2 (.inr hy), .inl rfl⟩
  · exact ⟨_, (hl _).2 (.inl (List.mem_map.2 ⟨y, List.mem_reverse.2 hy, rfl⟩)), .inr rfl⟩

/-- Putting every waiting path back on the worklist keeps `Q` and the coverage invariant. -/
private theorem releaseWaiting_cover {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {B : Nat → G → C → PathState → List Obl → Prop} {s : DState C σ} {g : G} (hs : s.WF)
    (hA : AllQ X.Q s.next g s) (hw : WitnessG sh X B s g) :
    (releaseWaiting s).WF ∧ AllQ X.Q (releaseWaiting s).next g (releaseWaiting s) ∧
      WitnessG sh X B (releaseWaiting s) g := by
  obtain ⟨hn, he, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
  have hx := (releaseWaiting_frame s).2
  have hmem : ∀ x ∈ (releaseWaiting s).live, ∃ y ∈ s.live, y.cfg = x.cfg ∧ y.st = x.st := by
    intro x hx'
    have hk : x.key ∈ s.liveKeys := hl.mem_iff.1 (List.mem_map_of_mem hx')
    obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hk
    simp only [Entry.key, Prod.mk.injEq] at hyk
    exact ⟨y, hy, hyk.1, hyk.2.1⟩
  refine ⟨(releaseWaiting_ok s hs).2, fun x hx' => ?_, ?_⟩
  · obtain ⟨y, hy, h1, h2⟩ := hmem x hx'
    rw [hx, ← h1, ← h2]; exact hA y hy
  · rcases hw with ⟨y, hy, hwy⟩ | ⟨en, hen, hp⟩ | hb
    · obtain ⟨x, hx', hxy⟩ := releaseWaiting_entries s y hy
      refine .inl ⟨x, hx', ?_⟩
      rw [hx, hn]
      rcases hxy with rfl | rfl
      · exact hwy
      · exact hwy.congr rfl rfl rfl (List.nil_sublist _)
    · exact .inr (.inl ⟨en, he ▸ hen, hn ▸ hp⟩)
    · exact .inr (.inr (hn ▸ hb))

/-- The explorer's loop keeps the coverage invariant to its end: some ended path is `EndedW`,
    or `B` held at a path with `Q` and `Wt` (`BlockedG`), in the final tree. -/
private theorem go_cover {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ) (hcol : R.collect = true)
    {B : Nat → G → C → PathState → List Obl → Prop} (hcl : StepClosedG R.sh X B)
    (finish : DState C σ → Explored σ) (hfin : ∀ s, (finish s).ended = s.ended)
    (hfn : ∀ s, (finish s).result.nodes = s.nodes) :
    ∀ (fuel : Nat) (s : DState C σ) (g : G), s.WF → JW s [] [] →
      SibW R.sh X.NeedsSib s (fun _ _ => True) → AllQ X.Q s.next g s → WitnessG R.sh X B s g →
      EndedW R.sh X (exploreWith.go R.sh R finish fuel s).ended
          (exploreWith.go R.sh R finish fuel s).result.nodes ∨
        BlockedG X B (exploreWith.go R.sh R finish fuel s).result.nodes := by
  intro fuel
  induction fuel with
  | zero =>
    intro s g _ hJ _ hA hw
    simp only [exploreWith.go, hfin, hfn, hcol]
    exact markUnfinished_cover (by simp) (by simp) hJ hA hw
  | succ fuel ih =>
    intro s g hs hJ hsib hA hw
    simp only [exploreWith.go, hcol]
    split
    · rw [hfin, hfn]; exact markUnfinished_cover (by simp) (by simp) hJ hA hw
    · split
      · rename_i hwork
        split
        · rename_i hnone
          rw [hfin, hfn]
          rcases hw with ⟨y, hy, _⟩ | h | h
          · simp only [DState.live, hwork, List.nil_append, noneWaiting,
              List.isEmpty_iff] at hy hnone
            simp [hnone] at hy
          · exact .inl h
          · exact .inr h
        · obtain ⟨h1, h2, h3⟩ := releaseWaiting_cover hs hA hw
          exact ih _ g h1 (jw_releaseWaiting hJ) hsib.releaseWaiting h2 h3
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hmem : ∀ x ∈ s.live, x = e ∨ x ∈ s0.live := by
          intro x hx
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have hin : ∀ x ∈ s0.live, x ∈ s.live := by
          intro x hx
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        have hel : e ∈ s.live := by simp [DState.live, hwork]
        have hJ0 : JW s0 [e.item] [] := jw_pop hwork hJ
        have hsib0 := hsib.pop hwork
        obtain ⟨g', h1, h2, h3, h4, h5, h6, h7⟩ := stepPath_cover X hcol hcl s0 e g hs0 he hJ0
          hsib0 (fun x hx => hA x (hin x hx)) (hA e hel)
        apply ih _ g' h1 (stepPath_jw s0 e [] [] hJ0) (SibW.stepPath hs0 he hsib0) h3
        rcases hw with ⟨y, hy, hwy⟩ | hen | hb
        · rcases hmem y hy with rfl | hy
          · rcases h7 hwy with h | h | h
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr h)
          · exact .inl (h4 ⟨y, hy, hwy⟩)
        · exact .inr (.inl (h5 hen))
        · exact .inr (.inr (h6 hb))

/-- **Under any merge policy, a path with the run's properties ends finished or infeasible, or
    `B` holds at a configuration with them.** The run's properties `X` (`RunProps`) are `Q`, of
    every path, and `Wt`, of the path the proof follows, with the obligations its steps
    recorded. If each step keeps `Q` on its outcomes and `Wt` on one of them unless `B` holds
    (`StepClosedG`), and, if the policy ever merges, each merge keeps `Q` and gives the merged
    path `Wt` when either branch had it (`X.merge`), then for some list `os` that `Wt` holds
    with, one of:
    * an ended path finished at a configuration `c` with `Q` and `Wt` with `os` (`Holds`), its
      environment is `c`'s, and `os` are the obligations along a way through the run's tree to
      its node (`Way`);
    * an ended path is infeasible at a configuration with `Q` and `Wt` with `os`
      (`InfeasibleWith`), and `os` are the obligations along a way to its node;
    * `B` held with `os` at some configuration with `Q` and `Wt` with `os`, and `os` starts the
      obligations along a way to some node.
    Every obligation on a way is one of the run's (`Way.mem_obligations`). Given:
    * `hj`: the start has no open joins;
    * `hsib` (`SiblingKeeps`), if the policy ever merges: the start configuration has the
      invariant of a sibling law;
    * `hcl` (`StepClosedG`): every step keeps `Q` on its outcomes and `Wt`, with the step's
      obligations appended, on an outcome that continues, or has an outcome that stops, unless
      `B` holds;
    * `hq`, `hw`: the start has `Q`, and `Wt` with no obligations, at its counter and `g0`;
    * `hfin`: every ended path finished or is infeasible.

    `os` is the list `Wt` receives; it says something about the run's obligations only as far
    as `Wt` uses it. The `B` case ties its configuration to the run only through `Q` and
    `Wt`. -/
theorem exploreWith_covers_anyPolicy {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (X : RunProps sh σ pol Γ) {B : Nat → G → C → PathState → List Obl → Prop}
    (hcl : StepClosedG sh X B)
    (hj : start.joins = []) (hsib : MergePolicy.Merges pol → SiblingKeeps sh start.cfg) (g0 : G)
    (hq : X.Q start.st.next g0 start.cfg start.st)
    (hw : X.Wt start.st.next g0 start.cfg start.st [])
    (hfin : ∀ en ∈ (exploreWith sh maxSteps start cl pol proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l) :
    ∃ os,
      (∃ en ∈ (exploreWith sh maxSteps start cl pol proc).ended, ∃ c stk,
          X.Holds os c en.st ∧ en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished ∧
          Way (exploreWith sh maxSteps start cl pol proc).result.nodes en.node os stk) ∨
        (∃ en ∈ (exploreWith sh maxSteps start cl pol proc).ended, ∃ l stk,
          en.status = .infeasible l ∧ InfeasibleWith sh (X.Holds os) en l ∧
          Way (exploreWith sh maxSteps start cl pol proc).result.nodes en.node os stk) ∨
        ∃ n g c st, X.Q n g c st ∧ X.Wt n g c st os ∧ B n g c st os ∧
          ∃ i os' stk, os <+: os' ∧
            Way (exploreWith sh maxSteps start cl pol proc).result.nodes i os' stk := by
  let s0 : DState C σ :=
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
  have hl : ∀ x ∈ s0.live, x = { start with node := 0 } := by
    intro x hx
    simpa [s0, DState.live] using hx
  have hroot : Way #[({ parent := none, cond := none } : Node)] 0 [] [] :=
    Way.root (n := { parent := none, cond := none }) rfl
  have h := go_cover (R := { sh, cl, pol, proc }) X rfl hcl
    (fun s => { result := done s, ended := s.ended, obls := s.obls, next := s.next })
    (fun _ => rfl) (fun _ => rfl) maxSteps s0 g0
    ⟨rfl, fun x hx j hjx => by simp [hl x hx, hj] at hjx⟩ (jw_start start hj)
    (SibW.start start hj fun h => hsib h.1) (fun x hx => by rw [hl x hx]; exact hq)
    (.inl ⟨{ start with node := 0 }, by simp [s0, DState.live], [], [], hw, hroot, by simp [hj]⟩)
  rcases h with ⟨en, hen, os, hp, hway⟩ | ⟨n, g, c, st, os, hq', hw', hb, i, os', stk, hpre, hw''⟩
  · refine ⟨os, ?_⟩
    rcases hfin en hen with hf | ⟨l, hl'⟩
    · obtain ⟨-, stk, hway'⟩ := hway (by rw [hf]; intro h; cases h)
      obtain ⟨c, h1, h2, h3⟩ := hp.1 hf
      exact .inl ⟨en, hen, c, stk, h1, h2, h3, hway'⟩
    · obtain ⟨-, stk, hway'⟩ := hway (by rw [hl']; intro h; cases h)
      exact .inr (.inl ⟨en, hen, l, stk, hl', hp.2 l hl', hway'⟩)
  · exact ⟨os, .inr (.inr ⟨n, g, c, st, hq', hw', hb, i, os', stk, hpre, hw''⟩)⟩

/-! ## The policy that never merges -/

/-- The run's properties for a property `P` of the followed path, under the policy that never
    merges: every path's counter is at most the explorer's, and the followed path has `P`,
    whatever its obligations. -/
private def neverProps {sh : ProcBodyShape scfg C} (P : C → PathState → Prop) :
    RunProps sh σ .never unitGhost where
  Q n _ _ st := st.next ≤ n
  Wt _ _ c st _ := P c st
  qmono h _ q := Nat.le_trans q h
  wmono _ _ _ w := w
  merge h := absurd h MergePolicy.never_merges

/-- **Under `per-path`, a property that steps keep holds where some path ends, or `B` holds.**
    One of:
    * an ended path finished at a configuration `c` with `P`, and its environment is `c`'s;
    * an ended path is infeasible at a configuration with `P` (`InfeasibleWith`);
    * `B` held at a configuration with `P`.
    Given:
    * `hj`: the start has no open joins;
    * `hcl` (`StepClosed`): every step, at any seed at or above the path's counter, keeps `P` on
      some outcome or has an outcome that stops, unless `B` holds;
    * `hstart`: the start has `P`;
    * `hfin`: every ended path finished or is infeasible.

    The `B` case relates to the run only through `P`; `exploreWith_covers_obls_model` places it
    in the run's tree. Under any merge policy, `exploreWith_covers_obls_anyPolicy` and the
    symbol-table forms (`structured_covers_symTable`, `cfg_covers_symTable`) place it there. -/
theorem exploreWith_covers {sh : ProcBodyShape scfg C} {maxSteps : Nat} {start : Entry C σ}
    {cl : ExplorerClient σ} {proc : String}
    (hj : start.joins = []) {P B : C → PathState → Prop} (hcl : StepClosed sh P B)
    (hstart : P start.cfg start.st)
    (hfin : ∀ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l) :
    (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
        ∃ c, P c en.st ∧ en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended,
        ∃ l, en.status = .infeasible l ∧ InfeasibleWith sh P en l) ∨
      ∃ c st, P c st ∧ B c st := by
  have hcl' : StepClosedG sh (neverProps (sh := sh) (σ := σ) P) (fun _ _ c st _ => B c st) := by
    intro n _ c st hq hend fuel
    refine ⟨(), trivial, fun _ _ _ _ => Nat.le_refl _, fun _ hp => ?_⟩
    rcases hcl c st hp hend fuel n hq with hb | ⟨x, hx, ho⟩
    · exact .inl hb
    · exact .inr ⟨x, hx, ho⟩
  obtain ⟨_, h⟩ := exploreWith_covers_anyPolicy (maxSteps := maxSteps) (cl := cl) (proc := proc)
    (neverProps P) hcl' hj (fun h => absurd h MergePolicy.never_merges) () (Nat.le_refl _)
    hstart hfin
  rcases h with ⟨en, hen, c, _, ⟨_, _, _, hp⟩, he, hf, _⟩ |
      ⟨en, hen, l, _, hl, ⟨c, ⟨_, _, _, hp⟩, hi⟩, _⟩ | ⟨_, _, c, st, _, hp, hb, _⟩
  · exact .inl ⟨en, hen, c, hp, he, hf⟩
  · exact .inr (.inl ⟨en, hen, l, hl, c, hp, hi⟩)
  · exact .inr (.inr ⟨c, st, hp, hb⟩)

/-- **A complete `per-path` run has a path that ends with `P`, or `B` holds.** The conclusion
    of `exploreWith_covers`. Given:
    * `hsh` (`EndsAllowed`): the body's ended configurations are `finished` or leave part of the
      procedure unanalyzed;
    * `hj`: the start has no open joins;
    * `hcl` (`StepClosed`), `hstart`: as for `exploreWith_covers`;
    * `hc`: the run is complete (`Result.completeness`).

    The `B` case relates to the run only through `P`; `exploreWith_covers_obls_model` places it
    in the run's tree. Under any merge policy, `exploreWith_covers_obls_anyPolicy` and the
    symbol-table forms (`structured_covers_symTable`, `cfg_covers_symTable`) place it there. -/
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

/-! ## Obligations, under any merge policy -/

/-- The run's properties for a property `P` of the followed path and its obligations and a
    property `K` of every path that steps keep: every path's counter is at most the explorer's
    and the path has `K`; the followed path has `P` with its obligations. A merge keeps them
    when `hm` says so. -/
private def oblsProps {sh : ProcBodyShape scfg C} {P : C → PathState → List Obl → Prop}
    {K : C → PathState → Prop}
    (hm : MergePolicy.Merges pol → ∀ (j : Join) (n : Nat) (a b m : Entry C σ) (d u n' : Nat),
      MergeJoins j a b → JoinAgree sh a b → AtJoinBoth sh j a b →
      mergeBranches sh j n a b = some (m, d, u, n') → a.st.next ≤ n → b.st.next ≤ n →
      K a.cfg a.st → K b.cfg b.st →
      K m.cfg m.st ∧ ∀ os, P a.cfg a.st os ∨ P b.cfg b.st os → P m.cfg m.st os) :
    RunProps sh σ pol unitGhost where
  Q n _ c st := st.next ≤ n ∧ K c st
  Wt _ _ c st os := P c st os
  qmono h _ q := ⟨Nat.le_trans q.1 h, q.2⟩
  wmono _ _ _ w := w
  merge hp j n _ a b m d u n' hj hag h ha hb := by
    obtain ⟨hnn, hmn⟩ := mergeBranches_next h
    obtain ⟨hk, hP⟩ := hm hp j n a b m d u n' hj (hag rfl).1 (hag rfl).2 h ha.1 hb.1 ha.2 hb.2
    exact ⟨(), hnn, trivial, ⟨Nat.le_of_eq hmn, hk⟩, hP⟩

/-- **Coverage with obligations, under any merge policy.** For some obligations `os`, one of:
    * an ended path finished at a configuration `c` with `P` for `os`, its environment is
      `c`'s, and `os` are the obligations along a way through the run's tree to its node (`Way`);
    * an ended path is infeasible at a configuration with `P` for `os` (`InfeasibleWith`), and
      `os` are the obligations along a way to its node;
    * `B` held at some configuration, path state and obligations `os` with `P`, and `os` starts
      the obligations along a way to some node.
    Every obligation on a way is an obligation of a node of the tree (`Way.mem_node`). Given:
    * `hj`: the start has no open joins;
    * `hK` (`StepKeeps`): steps keep `K`;
    * `hcl` (`StepClosedObls`): every step at a fresh seed keeps `P` on some outcome or has an
      outcome that stops, unless `B` holds;
    * `hm`, if the policy ever merges: merging two paths below the counter with `K`, the
      then-branch's `a` and the else-branch's `b` with one record of the fork's join on top of
      one list of outer joins (`MergeJoins`) that agree outside the join (`JoinAgree`) and are
      both at the join's site (`AtJoinBoth`), gives
      a path with `K`, and with `P` for any obligations either branch had `P` for;
    * `hsib` (`SiblingKeeps`), if the policy ever merges: the start configuration has the
      invariant of a sibling law;
    * `hstart`: the start has `P` for no obligations, and `K`;
    * `hfin`: every ended path finished or is infeasible.

    The obligations say something about the run only as far as `P` uses them, and the `B` case
    ties its configuration to the run only through `P`.

    `hm` relates the two branches only through `K`, the counter, `JoinAgree` and `AtJoinBoth`.
    A merge rule for a property that holds under a model of the path's definitions needs facts
    relating the two branches' definitions, which a table of the run's symbols gives (one table
    holding both branches, and `ForkBase`). For such a property, under any merge policy, the
    symbol-table forms `structured_covers_symTable` and `cfg_covers_symTable` take that rule
    (`MergeSemS`). -/
theorem exploreWith_covers_obls_anyPolicy {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} (hj : start.joins = [])
    {P B : C → PathState → List Obl → Prop} {K : C → PathState → Prop}
    (hK : StepKeeps sh K) (hcl : StepClosedObls sh P B)
    (hm : MergePolicy.Merges pol → ∀ (j : Join) (n : Nat) (a b m : Entry C σ) (d u n' : Nat),
      MergeJoins j a b → JoinAgree sh a b → AtJoinBoth sh j a b →
      mergeBranches sh j n a b = some (m, d, u, n') → a.st.next ≤ n → b.st.next ≤ n →
      K a.cfg a.st → K b.cfg b.st →
      K m.cfg m.st ∧ ∀ os, P a.cfg a.st os ∨ P b.cfg b.st os → P m.cfg m.st os)
    (hsib : MergePolicy.Merges pol → SiblingKeeps sh start.cfg)
    (hstart : P start.cfg start.st [] ∧ K start.cfg start.st)
    (hfin : ∀ en ∈ (exploreWith sh maxSteps start cl pol proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l) :
    (∃ en ∈ (exploreWith sh maxSteps start cl pol proc).ended, ∃ c os stk,
        P c en.st os ∧ en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished ∧
        Way (exploreWith sh maxSteps start cl pol proc).result.nodes en.node os stk) ∨
      (∃ en ∈ (exploreWith sh maxSteps start cl pol proc).ended, ∃ l os stk,
        en.status = .infeasible l ∧ InfeasibleWith sh (fun c st => P c st os) en l ∧
        Way (exploreWith sh maxSteps start cl pol proc).result.nodes en.node os stk) ∨
      ∃ c st os, P c st os ∧ B c st os ∧ ∃ i os' stk, os <+: os' ∧
        Way (exploreWith sh maxSteps start cl pol proc).result.nodes i os' stk := by
  have hcl' : StepClosedG sh (oblsProps (σ := σ) hm) (fun _ _ c st os => B c st os) := by
    intro n _ c st q hend fuel
    refine ⟨(), trivial, fun x hx c' hc' => ⟨Nat.le_refl _, hK c st q.2 fuel n q.1 x hx c' hc'⟩,
      fun os w => hcl c st os w hend fuel n q.1⟩
  obtain ⟨os, h⟩ := exploreWith_covers_anyPolicy (maxSteps := maxSteps) (cl := cl) (proc := proc)
    (oblsProps hm) hcl' hj hsib () ⟨Nat.le_refl _, hstart.2⟩ hstart.1 hfin
  rcases h with ⟨en, hen, c, stk, ⟨_, _, _, hp⟩, he, hf, hway⟩ |
      ⟨en, hen, l, stk, hl, ⟨c, ⟨_, _, _, hp⟩, hi⟩, hway⟩ |
      ⟨_, _, c, st, _, hp, hb, i, os', stk, hpre, hway⟩
  · exact .inl ⟨en, hen, c, os, stk, hp, he, hf, hway⟩
  · exact .inr (.inl ⟨en, hen, l, os, stk, hl, ⟨c, hp, hi⟩, hway⟩)
  · exact .inr (.inr ⟨c, st, os, hp, hb, i, os', stk, hpre, hway⟩)

/-- **Coverage with obligations of a complete run, under any merge policy.**
    `exploreWith_covers_obls_anyPolicy` for a run that is complete (`hc`), on a body whose ended
    configurations are allowed ones (`hsh`, `EndsAllowed`). -/
theorem exploreWith_covers_obls_anyPolicy_complete {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (hsh : EndsAllowed sh) (hj : start.joins = [])
    {P B : C → PathState → List Obl → Prop} {K : C → PathState → Prop}
    (hK : StepKeeps sh K) (hcl : StepClosedObls sh P B)
    (hm : MergePolicy.Merges pol → ∀ (j : Join) (n : Nat) (a b m : Entry C σ) (d u n' : Nat),
      MergeJoins j a b → JoinAgree sh a b → AtJoinBoth sh j a b →
      mergeBranches sh j n a b = some (m, d, u, n') → a.st.next ≤ n → b.st.next ≤ n →
      K a.cfg a.st → K b.cfg b.st →
      K m.cfg m.st ∧ ∀ os, P a.cfg a.st os ∨ P b.cfg b.st os → P m.cfg m.st os)
    (hsib : MergePolicy.Merges pol → SiblingKeeps sh start.cfg)
    (hstart : P start.cfg start.st [] ∧ K start.cfg start.st)
    (hc : (exploreWith sh maxSteps start cl pol proc).result.completeness = .complete) :
    (∃ en ∈ (exploreWith sh maxSteps start cl pol proc).ended, ∃ c os stk,
        P c en.st os ∧ en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished ∧
        Way (exploreWith sh maxSteps start cl pol proc).result.nodes en.node os stk) ∨
      (∃ en ∈ (exploreWith sh maxSteps start cl pol proc).ended, ∃ l os stk,
        en.status = .infeasible l ∧ InfeasibleWith sh (fun c st => P c st os) en l ∧
        Way (exploreWith sh maxSteps start cl pol proc).result.nodes en.node os stk) ∨
      ∃ c st os, P c st os ∧ B c st os ∧ ∃ i os' stk, os <+: os' ∧
        Way (exploreWith sh maxSteps start cl pol proc).result.nodes i os' stk :=
  exploreWith_covers_obls_anyPolicy hj hK hcl hm hsib hstart (exploreWith_ended_finished hsh hj hc)

end

end Core.SymExec
