/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerJoins
public import Strata.Languages.Core.PathExplorerSiblings
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorerSiblings
import all Strata.Languages.Core.SymExecProps
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG

/-! # The path explorer under any merge policy

What every function of the explorer's loop keeps when paths may merge at joins (`RunProps`): a
property `Q` of every path still to run and a property `Wt` of the path the proof follows, at
the explorer's symbol counter and a ghost of the run (`Ghost`: data the proof keeps alongside
the run). Merging two paths with `Q` gives a path with `Q`, and with `Wt` if either branch had
it, at the counter after the merge and an extended ghost. The followed path has `Wt` with the
obligations of a way through the tree to its node (`WtAt`, `Way`); the loop keeps the joins
facts (`JoinsOK`), and the way carries over each step and merge.

Key results:
* freshness (`PathExplorerFresh`) under every merge policy: `exploreWith_fresh`, and
  `structured_exploreWith_fresh`, `cfg_exploreWith_fresh`, `exploreProcWith_fresh` for
  structured and CFG bodies and procedures, which take the policy as an argument (by default the
  policy that never merges); `exploreWith_fresh_never` needs no premise on merges;
* a merge keeps a path's data below the counter (`mergeEnvs_below`, `mergeBranches_fresh`) when
  the kind of body allows it (`JoinFresh`), as structured and CFG bodies do
  (`structuredShape_joinFresh`, `cfgShape_joinFresh`);
* a step that forks keeps the definitions and gives all its outcomes one record of choices
  (`StepForkShared`), as structured and CFG steps do (`structuredShape_stepForkShared`,
  `cfgShape_stepForkShared`);
* the definitions a join creates are at fresh indices, each with a value below its index
  (`nameJoinValues_defs`), in front of the merged definitions (`mergeBranches_defs`). -/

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

/-! ## A ghost, and properties merges keep -/

/-- How a ghost of the run (data the proof keeps alongside it, indexed like the explorer's
    counter) may change: `E n g g'` says `g'` agrees with `g` below index `n`, and may differ
    from `n` on. Every ghost agrees with itself, and agreeing below `n`, then below a larger
    `n'`, is agreeing below `n`. -/
structure Ghost (G : Type) where
  E : Nat → G → G → Prop
  refl : ∀ n g, E n g g
  trans : ∀ {n n' : Nat} {g g' g'' : G}, n ≤ n' → E n g g' → E n' g' g'' → E n g g''

/-- Properties of a run of the shape `sh` that the explorer's loop keeps, with a ghost `Γ`:
    * `Q`, which every path still to run has, at the explorer's counter and the ghost;
    * `Wt`, which the path the proof follows has, with the obligations that path's steps
      recorded, oldest first.
    Both carry over to a larger counter and a ghost that agrees with the given one below the
    smaller counter (`qmono`, `wmono`). If `pol` merges at some join (`merge`): merging two
    paths with `Q` at the counter `n` and ghost `g`, the then-branch's `a` and the else-branch's
    `b` (`MergeJoins`), gives, for some ghost that agrees with `g` below `n`, a path with `Q` at
    the counter after the merge, which is at least `n`, and with `Wt` with any list either branch
    had `Wt` with. If `usesAgree` (by default), the merge may also use that `a` and `b` agree
    outside the join (`JoinAgree`) and are both at `j`'s site (`AtJoinBoth`), which the
    explorer's loop proves from a sibling law (`SiblingKeeps`). -/
structure RunProps (sh : ProcBodyShape scfg C) (σ : Type) (pol : MergePolicy) {G : Type}
    (Γ : Ghost G) where
  Q : Nat → G → C → PathState → Prop
  Wt : Nat → G → C → PathState → List Obl → Prop
  qmono : ∀ {n n' : Nat} {g g' : G} {c : C} {st : PathState}, n ≤ n' → Γ.E n g g' →
    Q n g c st → Q n' g' c st
  wmono : ∀ {n n' : Nat} {g g' : G} {c : C} {st : PathState} {os : List Obl}, n ≤ n' →
    Γ.E n g g' → Q n g c st → Wt n g c st os → Wt n' g' c st os
  /-- Whether `merge` receives that the two branches agree outside the join and are both at its
      site. When `false`, the run's loop keeps no sibling law for this field. -/
  usesAgree : Bool := true
  merge : MergePolicy.Merges pol →
    ∀ (j : Join) (n : Nat) (g : G) (a b m : Entry C σ) (d u n' : Nat), MergeJoins j a b →
    (usesAgree = true → JoinAgree sh a b ∧ AtJoinBoth sh j a b) →
    mergeBranches sh j n a b = some (m, d, u, n') →
    Q n g a.cfg a.st → Q n g b.cfg b.st →
    ∃ g', n ≤ n' ∧ Γ.E n g g' ∧ Q n' g' m.cfg m.st ∧
      (∀ os, Wt n g a.cfg a.st os ∨ Wt n g b.cfg b.st os → Wt n' g' m.cfg m.st os)

variable {G : Type} {Γ : Ghost G} {pol : MergePolicy}

/-- When the loop keeps a sibling law for `X`: the policy ever merges, and `X`'s merges use that
    the paths agree outside the join. -/
private abbrev RunProps.NeedsSib {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ) : Prop :=
  MergePolicy.Merges pol ∧ X.usesAgree = true

/-- Every path still to run has `Q` at `n` and `g`. -/
private def AllQ (Q : Nat → G → C → PathState → Prop) (n : Nat) (g : G) (s : DState C σ) :
    Prop :=
  ∀ x ∈ s.live, Q n g x.cfg x.st

/-- The path `x` has `Wt` at `n` and `g` with the obligations along some way through `nodes`
    to its node (`Way`), and the nodes of its joins are, in order, among the forks that way has
    entered and not left. -/
private def WtAt (Wt : Nat → G → C → PathState → List Obl → Prop) (n : Nat) (g : G)
    (nodes : Array Node) (x : Entry C σ) : Prop :=
  ∃ os stk, Wt n g x.cfg x.st os ∧ Way nodes x.node os stk ∧ (x.joins.map (·.node)).Sublist stk

/-- Some path still to run has `Wt` at `n` and `g` with the obligations of a way to its node
    (`WtAt`). -/
private def HasWt (Wt : Nat → G → C → PathState → List Obl → Prop) (n : Nat) (g : G)
    (s : DState C σ) : Prop :=
  ∃ x ∈ s.live, WtAt Wt n g s.nodes x

/-- `WtAt` carries over to a larger counter, an extended ghost and a tree that extends it
    (`TreeExtends`), for a path with `Q`. -/
private theorem WtAt.mono {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ} {n n' : Nat}
    {g g' : G} {a b : Array Node} {x : Entry C σ} (hn : n ≤ n') (hE : Γ.E n g g')
    (hq : X.Q n g x.cfg x.st) (ht : TreeExtends a b) (h : WtAt X.Wt n g a x) :
    WtAt X.Wt n' g' b x :=
  let ⟨os, stk, hw, hway, hj⟩ := h
  ⟨os, stk, X.wmono hn hE hq hw, hway.extend ht, hj⟩

/-- `WtAt` carries over to a tree that extends it (`TreeExtends`). -/
private theorem WtAt.extend {Wt : Nat → G → C → PathState → List Obl → Prop} {n : Nat} {g : G}
    {a b : Array Node} {x : Entry C σ} (ht : TreeExtends a b) (h : WtAt Wt n g a x) :
    WtAt Wt n g b x :=
  let ⟨os, stk, hw, hway, hj⟩ := h
  ⟨os, stk, hw, hway.extend ht, hj⟩

/-- `HasWt` carries over to a state with the same paths still to run and a tree that extends it
    (`TreeExtends`). -/
private theorem HasWt.extend {Wt : Nat → G → C → PathState → List Obl → Prop} {n : Nat} {g : G}
    {s t : DState C σ} (hl : ∀ x ∈ s.live, x ∈ t.live) (ht : TreeExtends s.nodes t.nodes)
    (h : HasWt Wt n g s) : HasWt Wt n g t :=
  let ⟨x, hx, hw⟩ := h
  ⟨x, hl x hx, hw.extend ht⟩

/-- `WtAt` holds of a path with the same configuration, path state and node, whose joins are
    some of the path's. -/
private theorem WtAt.congr {Wt : Nat → G → C → PathState → List Obl → Prop} {n : Nat} {g : G}
    {nodes : Array Node} {x y : Entry C σ} (h : WtAt Wt n g nodes x) (hc : y.cfg = x.cfg)
    (hs : y.st = x.st) (hn : y.node = x.node)
    (hj : (y.joins.map (·.node)).Sublist (x.joins.map (·.node))) : WtAt Wt n g nodes y := by
  obtain ⟨os, stk, hw, hway, hjs⟩ := h
  exact ⟨os, stk, hc ▸ hs ▸ hw, hn ▸ hway, hj.trans hjs⟩

/-- What a placement keeps from `s` (ghost `g`) to `t` (ghost `g'`): `g'` extends `g` from
    `s`'s counter on, the fork tables stay consistent and keep their size, the counter does not
    go down, the ended paths and the recorded obligations stay, `t`'s tree keeps the obligations
    of `s`'s and extends it (`TreeExtends`), every path still to run in `t` has `Q`, and a path
    with `Wt` in `s` gives one in `t`. -/
private structure InvStep {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ)
    (s t : DState C σ) (g g' : G) : Prop where
  ext : Γ.E s.next g g'
  wf : t.WF
  size : t.waiting.size = s.waiting.size
  next : s.next ≤ t.next
  ended : t.ended = s.ended
  obls : t.obls = s.obls
  nodes : OblsKept s.nodes t.nodes
  tree : TreeExtends s.nodes t.nodes
  live : AllQ X.Q t.next g' t
  wit : HasWt X.Wt s.next g s → HasWt X.Wt t.next g' t

/-- `InvStep` from a state to itself. -/
private theorem InvStep.refl {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ)
    {s : DState C σ} {g : G} (hs : s.WF) (hA : AllQ X.Q s.next g s) : InvStep X s s g g :=
  ⟨Γ.refl _ _, hs, rfl, Nat.le_refl _, rfl, rfl, .refl _, .refl _, hA, id⟩

/-- `InvStep` composes. -/
private theorem InvStep.trans {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {s t u : DState C σ} {g g' g'' : G} (h₁ : InvStep X s t g g') (h₂ : InvStep X t u g' g'') :
    InvStep X s u g g'' :=
  ⟨Γ.trans h₁.next h₁.ext h₂.ext, h₂.wf, h₂.size.trans h₁.size, Nat.le_trans h₁.next h₂.next,
    h₂.ended.trans h₁.ended, h₂.obls.trans h₁.obls, h₁.nodes.trans h₂.nodes,
    h₁.tree.trans h₂.tree, h₂.live, fun h => h₂.wit (h₁.wit h)⟩

/-- What placing a path keeps: from a state whose paths still to run have `Q`, with the path
    being placed (its joins and node `it e`, `JW`), which, if `X` needs it (`NeedsSib`), keeps a
    sibling law with the state (`SibW`), placing a path that has `Q` is an `InvStep` for some
    extended ghost, and the placed path, if it had `Wt` with the obligations of a way to its node
    (`WtAt`), gives a path with `Wt` in the result. -/
private def PlaceInv {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ)
    (gf : DState C σ → Entry C σ → DState C σ) (it : Entry C σ → List Join × Nat) : Prop :=
  ∀ s e g L Gs, s.WF → (∀ j ∈ e.joins, j.fork < s.waiting.size) → JW s (it e :: L) Gs →
    SibW sh X.NeedsSib s (fun S O => SibEntry S O e.joins e.cfg) →
    AllQ X.Q s.next g s → X.Q s.next g e.cfg e.st →
    ∃ g', InvStep X s (gf s e) g g' ∧
      (WtAt X.Wt s.next g s.nodes e → HasWt X.Wt (gf s e).next g' (gf s e))

/-- A placement that keeps `SibAt` for a path that keeps the law (`SibEntry`). -/
private def PlaceSib (sh : ProcBodyShape scfg C) (gf : DState C σ → Entry C σ → DState C σ) :
    Prop :=
  ∀ (S : SiblingLaw sh) (O : Nat → C) t e, SibAt S O t → SibEntry S O e.joins e.cfg →
    SibAt S O (gf t e)

/-- Folding a placement that keeps `Q` over paths that have `Q` is an `InvStep`, and a path of
    the fold with `Wt` gives a path with `Wt` in the result. -/
private theorem foldl_placeInv {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {gf : DState C σ → Entry C σ → DState C σ} {it : Entry C σ → List Join × Nat}
    (hg : PlaceInv X gf it) (hgj : PlaceJ gf it) (hgs : PlaceSib sh gf) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ) (g : G) (L : List (List Join × Nat))
      (Gs : List (List Join)), s.WF →
    (∀ p ∈ ps, ∀ j ∈ p.joins, j.fork < s.waiting.size) → JW s (ps.map it ++ L) Gs →
    SibW sh X.NeedsSib s (fun S O => ∀ p ∈ ps, SibEntry S O p.joins p.cfg) →
    AllQ X.Q s.next g s → (∀ p ∈ ps, X.Q s.next g p.cfg p.st) →
    ∃ g', InvStep X s (ps.foldl gf s) g g' ∧
      ((∃ p ∈ ps, WtAt X.Wt s.next g s.nodes p) →
        HasWt X.Wt (ps.foldl gf s).next g' (ps.foldl gf s))
  | [], s, g, _, _, hs, _, _, _, hA, _ => ⟨g, .refl X hs hA, fun ⟨_, hp, _⟩ => by cases hp⟩
  | p :: ps, s, g, L, Gs, hs, hj, hJ, hW, hA, hps => by
    obtain ⟨g1, h1, hw1⟩ := hg s p g _ Gs hs (hj p (by simp)) hJ
      (hW.imp fun _ _ h1 h2 => ⟨h1, h2 p (by simp)⟩) hA (hps p (by simp))
    obtain ⟨g2, h2, hw2⟩ := foldl_placeInv hg hgj hgs ps (gf s p) g1 L Gs h1.wf
      (fun q hq j hjq => h1.size ▸ hj q (by simp [hq]) j hjq) (hgj s p _ Gs hJ).1
      (hW.imp fun S O h1 h2 =>
        ⟨hgs S O s p h1 (h2 p (by simp)), fun q hq => h2 q (by simp [hq])⟩) h1.live
      (fun q hq => X.qmono h1.next h1.ext (hps q (by simp [hq])))
    refine ⟨g2, h1.trans h2, fun ⟨q, hq, hw⟩ => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h2.wit (hw1 hw)
    · exact hw2 ⟨q, hq, hw.mono h1.next h1.ext (hps q (by simp [hq])) h1.tree⟩

/-- A placement of each path with its innermost join dropped keeps `Q` if the placement does. -/
private theorem placeInv_drop {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {gf : DState C σ → Entry C σ → DState C σ} (hg : PlaceInv X gf Entry.item) :
    PlaceInv X (fun s p => gf s { p with joins := p.joins.drop 1 }) Entry.dropItem :=
  fun s e g L Gs hs he hJ hW hA hq =>
    let ⟨g', h, hw⟩ := hg s { e with joins := e.joins.drop 1 } g L Gs hs
      (fun j hj => he j (List.mem_of_mem_drop hj)) hJ
      (hW.imp fun _ _ h1 h2 => ⟨h1, h2.sublist (List.drop_sublist _ _)⟩) hA hq
    ⟨g', h, fun hwe => hw (hwe.congr rfl rfl rfl
      (by rw [List.map_drop]; exact List.drop_sublist _ _))⟩

/-- Adding a path that has `Q` to the worklist keeps `Q`, and the path is there. -/
private theorem invStep_push {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {s : DState C σ} {e : Entry C σ} {g : G}
    (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hA : AllQ X.Q s.next g s)
    (hq : X.Q s.next g e.cfg e.st) :
    InvStep X s { s with work := e :: s.work } g g ∧
      (WtAt X.Wt s.next g s.nodes e → HasWt X.Wt s.next g { s with work := e :: s.work }) := by
  have hmem : ∀ x ∈ ({ s with work := e :: s.work } : DState C σ).live, x = e ∨ x ∈ s.live := by
    intro x hx
    simp only [DState.live, List.mem_append, List.mem_cons] at hx
    rcases hx with (rfl | hx) | hx
    · exact .inl rfl
    · exact .inr (by simp [DState.live, hx])
    · exact .inr (by simp [DState.live, hx])
  refine ⟨⟨Γ.refl _ _, wf_push_work hs he, rfl, Nat.le_refl _, rfl, rfl, .refl _, .refl _,
    fun x hx => ?_, fun ⟨x, hx, hw⟩ => ⟨x, ?_, hw⟩⟩, fun hw => ⟨e, by simp [DState.live], hw⟩⟩
  · rcases hmem x hx with rfl | hx
    · exact hq
    · exact hA x hx
  · simp only [DState.live, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inr hx)
    · exact .inr hx

/-- The paths still to run after taking fork `f`'s waiting paths out are paths of `s`. -/
private theorem live_clearFork (s : DState C σ) (f k : Nat) :
    ∀ x ∈ (clearFork s f k).live, x ∈ s.live := fun x hx => by
  have h := (live_map_clearFork id s f k).mem_iff (a := x)
  simp only [List.map_id] at h
  exact h.2 (List.mem_append_left _ hx)

/-- Placing a path `E` from a state `T` that keeps the facts `InvStep` asks for from `s`, with a
    placement that keeps `Q`, is an `InvStep` from `s`, when a path of `s` with `Wt` gives one in
    `T` or `E` has `Wt`. -/
private theorem invStep_of_place {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {gf : DState C σ → Entry C σ → DState C σ} {it : Entry C σ → List Join × Nat}
    (hg : PlaceInv X gf it) {s T : DState C σ} {E : Entry C σ} {g g1 : G}
    {L : List (List Join × Nat)} {Gs : List (List Join)} (hE : Γ.E s.next g g1) (hw : T.WF)
    (hj : ∀ j ∈ E.joins, j.fork < T.waiting.size) (hJ : JW T (it E :: L) Gs)
    (hS : SibW sh X.NeedsSib T fun S O => SibEntry S O E.joins E.cfg) (hA : AllQ X.Q T.next g1 T)
    (hq : X.Q T.next g1 E.cfg E.st)
    (hz : T.waiting.size = s.waiting.size) (hn : s.next ≤ T.next) (he : T.ended = s.ended)
    (ho : T.obls = s.obls) (hk : OblsKept s.nodes T.nodes) (hsm : TreeExtends s.nodes T.nodes)
    (hW : HasWt X.Wt s.next g s → HasWt X.Wt T.next g1 T ∨ WtAt X.Wt T.next g1 T.nodes E) :
    ∃ g', InvStep X s (gf T E) g g' := by
  obtain ⟨g2, h, hwE⟩ := hg T E g1 L Gs hw hj hJ hS hA hq
  refine ⟨g2, ⟨Γ.trans hn hE h.ext, h.wf, h.size.trans hz, Nat.le_trans hn h.next,
    h.ended.trans he, h.obls.trans ho, hk.trans h.nodes, hsm.trans h.tree, h.live,
    fun hs => ?_⟩⟩
  rcases hW hs with h1 | h1
  · exact h.wit h1
  · exact hwE h1

/-- Taking fork `f`'s waiting paths out, with any count of refused merges, and placing each with
    its innermost join dropped, by a placement that keeps `Q` and the joins facts, is an
    `InvStep`. -/
private theorem release_inv {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {gf : DState C σ → Entry C σ → DState C σ} (hg : PlaceInv X gf Entry.dropItem)
    (hgj : PlaceJ gf Entry.dropItem) (hgs : PlaceSib sh gf) (s : DState C σ) (f r : Nat) (g : G)
    (L : List (List Join × Nat)) (Gs : List (List Join)) (hs : s.WF) (hJ : JW s L Gs)
    (hW : SibW sh X.NeedsSib s fun _ _ => True) (hA : AllQ X.Q s.next g s)
    (hlen : (s.waiting[f]?.getD []).length = s.inBranches[f]?.getD 0) :
    ∃ g', InvStep X s ((s.waiting[f]?.getD []).foldl gf
      { s with waiting := s.waiting.set! f [],
               waitingCount := s.waitingCount - (s.waiting[f]?.getD []).length,
               inBranches := s.inBranches.set! f 0, mergesRefused := r }) g g' := by
  obtain ⟨hkeep, hw1, hz1, he1⟩ := clear_facts s f
    (s.waitingCount - (s.waiting[f]?.getD []).length) hs
  have hAt : AllQ X.Q s.next g (clearFork s f
      (s.waitingCount - (s.waiting[f]?.getD []).length)) :=
    fun x hx => hA x (live_clearFork s f _ x hx)
  obtain ⟨g', h, hwp⟩ := foldl_placeInv hg hgj hgs (s.waiting[f]?.getD [])
    { s with waiting := s.waiting.set! f [],
             waitingCount := s.waitingCount - (s.waiting[f]?.getD []).length,
             inBranches := s.inBranches.set! f 0, mergesRefused := r } g L Gs hw1
    (fun p hp j hj => hz1 ▸ hs.2 p (mem_live_of_waiting hp) j hj)
    (jw_release (s.waitingCount - (s.waiting[f]?.getD []).length) hJ hlen)
    (hW.imp fun _ _ h1 _ => ⟨h1.mono (fun _ hx => hx) (fun _ hx => mem_flatten_set hx),
      fun p hp => h1.live p (mem_live_of_waiting hp)⟩) hAt
    (fun p hp => hA p (mem_live_of_waiting hp))
  refine ⟨g', ⟨h.ext, h.wf, h.size.trans hz1, h.next, h.ended.trans he1, h.obls, h.nodes,
    h.tree, h.live, fun ⟨x, hx, hwx⟩ => ?_⟩⟩
  rcases hkeep x hx with hx' | hx'
  · exact h.wit ⟨x, hx', hwx⟩
  · exact hwp ⟨x, hx', hwx⟩

/-- Placing a path that has `Q` keeps `Q` (`PlaceInv`), and letting a fork's paths continue is an
    `InvStep`, when merges keep `Q` and `Wt`. -/
private theorem loopKeeps_inv {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ) :
    LoopKeeps R (fun s e t => ∀ g L Gs, s.WF → (∀ j ∈ e.joins, j.fork < s.waiting.size) →
        JW s (e.item :: L) Gs → SibW R.sh X.NeedsSib s (fun S O => SibEntry S O e.joins e.cfg) →
        AllQ X.Q s.next g s → X.Q s.next g e.cfg e.st →
        ∃ g', InvStep X s t g g' ∧ (WtAt X.Wt s.next g s.nodes e → HasWt X.Wt t.next g' t))
      (fun s t => ∀ g L Gs, s.WF → JW s L Gs → SibW R.sh X.NeedsSib s (fun _ _ => True) →
        AllQ X.Q s.next g s → ∃ g', InvStep X s t g g') where
  push _ _ _ g _ _ hs he _ _ hA hq := ⟨g, invStep_push hs he hA hq⟩
  pushNoJoins _ e g _ _ hs _ _ _ hA hq :=
    let ⟨h1, h2⟩ := invStep_push (e := { e with joins := [] }) hs (fun _ h => by simp at h) hA hq
    ⟨g, h1, fun ⟨os, stk, hw, hy, _⟩ => h2 ⟨os, stk, hw, hy, List.nil_sublist _⟩⟩
  wait s e j js t hj hat hJn g L Gs hs he hJ hW hA hq := by
    have hjf : j.fork < s.waiting.size := he j (by simp [hj])
    obtain ⟨_, _, hw1, hz1⟩ := wait_facts s e j.fork (s.waitingCount + 1) hs hjf he
    have hmem : ∀ x, x ∈ ({ s with waiting := s.waiting.modify j.fork (· ++ [e]),
                                   waitingCount := s.waitingCount + 1 } : DState C σ).live ↔
        x ∈ s.live ∨ x = e := by
      intro x
      simp only [DState.live, List.mem_append, Array.toList_modify]
      rw [List.mem_flatten_modify_append (by simpa using hjf)]
      exact or_assoc.symm
    have h1 : InvStep X s
        { s with waiting := s.waiting.modify j.fork (· ++ [e]),
                 waitingCount := s.waitingCount + 1 } g g :=
      ⟨Γ.refl _ _, hw1, hz1, Nat.le_refl _, rfl, rfl, .refl _, .refl _,
        fun x hx => ((hmem x).1 hx).elim (hA x) (fun h => h ▸ hq),
        fun ⟨x, hx, hwx⟩ => ⟨x, (hmem x).2 (.inl hx), hwx⟩⟩
    obtain ⟨g2, h2⟩ := hJn g L Gs hw1 (jw_wait hJ hjf hj rfl)
      (hW.imp fun _ _ h1 h2 => ⟨h1.wait_add j.fork _ h2 (by simp [hj]) hat, trivial⟩) h1.live
    exact ⟨g2, h1.trans h2, fun hwe => h2.wit ⟨e, (hmem e).2 (.inr rfl), hwe⟩⟩
  pass s e j js n u hj _ _ hJn hP g L Gs hs he hJ hW hA hq := by
    have hjs : ∀ j' ∈ js, j'.fork < s.waiting.size := fun j' h => he j' (by simp [hj, h])
    let s1 : DState C σ := { s with inBranches := s.inBranches.modify j.fork (· - 1) }
    have hw1 : s1.WF := ⟨by simp [s1, hs.1], hs.2⟩
    have h1 : InvStep X s s1 g g :=
      ⟨Γ.refl _ _, hw1, rfl, Nat.le_refl _, rfl, rfl, .refl _, .refl _, hA, id⟩
    have hJ1 : JW s1 ({ e with joins := js }.item :: L) Gs := jw_pass hj hJ
    obtain ⟨g2, h2⟩ := hJn g _ Gs hw1 hJ1
      (hW.imp fun _ _ h1 _ => ⟨h1.mono (fun _ hx => hx) (fun _ hx => hx), trivial⟩) hA
    have h12 := h1.trans h2
    obtain ⟨g3, h3, hw3⟩ := hP g2 L Gs h12.wf (fun j' h => h12.size ▸ hjs j' h)
      (joinBranchesF_jw (n + 1) s1 j.fork _ Gs hJ1).1
      (hW.imp fun _ _ h1 h2 => ⟨joinBranchesF_sib (n + 1) s1 j.fork
          (h1.mono (fun _ hx => hx) (fun _ hx => hx)),
        h2.sublist (by rw [hj]; exact List.sublist_cons_self _ _)⟩)
      h12.live (X.qmono h12.next h12.ext hq)
    refine ⟨g3, h12.trans h3, fun hwe => hw3 ?_⟩
    refine (hwe.mono h12.next h12.ext hq h12.tree).congr rfl rfl rfl ?_
    rw [hj]
    exact List.sublist_cons_self _ _
  stay _ g _ _ hs _ _ hA := ⟨g, .refl X hs hA⟩
  release s f n r hlen hP g L Gs hs hJ hW hA :=
    release_inv (gf := fun t p => placeF R n t { p with joins := p.joins.drop 1 })
      (placeInv_drop fun t e g L Gs => hP t e g L Gs)
      (fun t e L Gs h => placeF_jw n t { e with joins := e.joins.drop 1 } L Gs h)
      (fun _ _ t e h1 h2 => placeF_sib n t _ h1 (h2.sublist (List.drop_sublist _ _)))
      s f r g L Gs hs hJ hW hA hlen
  merge s f n jp a b m d u n' hlen hab2 hjp' hsd hpol hmb hP g L Gs hs hJ hW hA := by
    obtain ⟨hkeep, hw1, hz1, he1⟩ := clear_facts s f
      (s.waitingCount - (s.waiting[f]?.getD []).length) hs
    have hps : ∀ x ∈ s.waiting[f]?.getD [], x = a ∨ x = b := by
      intro x hx
      rcases hab2 with h | h <;> rw [h] at hx <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl <;> simp
    have ha : a ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
    have hb : b ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
    have hal : a ∈ s.live := mem_live_of_waiting ha
    have hbl : b ∈ s.live := mem_live_of_waiting hb
    have hag : X.usesAgree = true → JoinAgree R.sh a b ∧ AtJoinBoth R.sh jp a b := fun hu => by
      obtain ⟨_, _, h1, -⟩ := hW ⟨hpol, hu⟩
      have hmj := jw_mergeJoins hJ hab2 hjp' hsd
      exact ⟨h1.joinAgree ha hb hmj, h1.atJoinBoth ha hb hmj⟩
    obtain ⟨g1, hnn, hE, hQ, hWm⟩ := X.merge hpol jp s.next g a b m d u n'
      (jw_mergeJoins hJ hab2 hjp' hsd) hag hmb (hA a hal) (hA b hbl)
    have hja := mergeBranches_joins hmb
    let nd : Node :=
      { parent := none, cond := none, startPc := m.st.pc, startDefs := m.st.defs }
    have hsm := merge_treeExtends hJ hab2 hjp' nd
    refine invStep_of_place (L := L) (Gs := Gs) (hP · ·) hE
      ⟨?_, fun x hx j hj => ?_⟩ (fun j hj => ?_) ?_ (hW.imp fun _ _ h1 _ => h1.merge ha hmb)
      (fun x hx => ?_) hQ hz1 hnn rfl rfl
      ?_ hsm (fun ⟨x, hx, hwx⟩ => ?_)
    · simp only [joinedState, size_foldl_modify]; exact hw1.1
    · exact hw1.2 x hx j hj
    · rw [joinedEntry, hja] at hj; exact hz1 ▸ hs.2 a hal j (List.mem_of_mem_drop hj)
    · show JW _ ((m.joins, s.nodes.size) :: L) Gs
      rw [hja]
      exact jw_merge (k := 0) hJ hlen hab2 hjp' _ rfl rfl _ rfl rfl rfl
        (by simp only [joinedState, hja])
    · exact X.qmono hnn hE (hA x (live_clearFork s f
        (s.waitingCount - (s.waiting[f]?.getD []).length) x hx))
    · simp only [joinedState]
      unfold setJoined
      refine ((((oblsKept_push _ _ rfl).trans (oblsKept_modify _ _ _ ?_)).trans
        (oblsKept_modify _ _ _ ?_)).trans (oblsKept_modify _ _ _ ?_)) <;> intro _ <;> rfl
    · rcases hkeep x hx with hx' | hx'
      · exact .inl ⟨x, hx', hwx.mono hnn hE (hA x hx) hsm⟩
      · obtain ⟨os, stk, hwo, hway, hsub⟩ := hwx
        have hx2 := hps x hx'
        obtain ⟨stk', hway', hsub'⟩ := merge_way hJ hab2 hjp' nd hx2 hway hsub
        have hwm : X.Wt s.next g a.cfg a.st os ∨ X.Wt s.next g b.cfg b.st os := by
          rcases hx2 with rfl | rfl
          · exact .inl hwo
          · exact .inr hwo
        refine .inr ⟨os, stk', hWm os hwm, ?_, ?_⟩
        · simpa [nd, joinedState, joinedEntry] using hway'
        · show (m.joins.map (·.node)).Sublist stk'
          rw [hja]; exact hsub'

/-- Letting the paths waiting at fork `f` continue, merged or not, keeps `Q` when merges keep
    it. -/
private theorem joinBranchesF_inv {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ)
    (n : Nat) (s : DState C σ) (f : Nat) (g : G) (L : List (List Join × Nat))
    (Gs : List (List Join)) (hs : s.WF) (hJ : JW s L Gs)
    (hW : SibW R.sh X.NeedsSib s fun _ _ => True) (hA : AllQ X.Q s.next g s) :
    ∃ g', InvStep X s (joinBranchesF R n s f) g g' :=
  joinBranchesF_keeps (loopKeeps_inv X) n s f g L Gs hs hJ hW hA

/-- Placing a path keeps `Q` when merges keep it. -/
private theorem placeF_inv {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ) (n : Nat) :
    PlaceInv X (placeF R n) Entry.item :=
  fun s e g L Gs => placeF_keeps (loopKeeps_inv X) n s e g L Gs

/-- Decrementing a fork's count and letting its waiting paths continue, for each join of a list
    in turn, keeps `Q` when merges keep it. -/
private theorem foldl_join_inv {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ) (m : Nat) :
    ∀ (js : List Join) (s : DState C σ) (g : G) (L : List (List Join × Nat))
      (Gs : List (List Join)), s.WF → JW s L (js :: Gs) →
      SibW R.sh X.NeedsSib s (fun _ _ => True) → AllQ X.Q s.next g s →
    ∃ g', InvStep X s (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s) g g'
  | [], s, g, _, _, hs, _, _, hA => ⟨g, .refl X hs hA⟩
  | j :: js, s, g, L, Gs, hs, hJ, hW, hA => by
    simp only [List.foldl_cons]
    have hw0 := wf_modify_inBranches hs j.fork (· - 1)
    obtain ⟨g1, h1⟩ := joinBranchesF_inv X m
      { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork g L (js :: Gs) hw0
      hJ.drop_head (hW.imp fun _ _ h1 _ => ⟨h1.mono (fun _ hx => hx) (fun _ hx => hx), trivial⟩)
      hA
    obtain ⟨g2, h2⟩ := foldl_join_inv X m js _ g1 L Gs h1.wf
      (joinBranchesF_jw m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork L (js :: Gs)
        hJ.drop_head).1
      (hW.imp fun _ _ h1 _ => ⟨joinBranchesF_sib m _ j.fork
        (h1.mono (fun _ hx => hx) (fun _ hx => hx)), trivial⟩) h1.live
    have h12 := h1.trans h2
    exact ⟨g2, ⟨h12.ext, h12.wf, h12.size, h12.next, h12.ended, h12.obls, h12.nodes, h12.tree,
      h12.live, h12.wit⟩⟩

/-! ## A step -/

/-- What a part of a step keeps, from `s` (ghost `g`) to `t` (ghost `g'`), for the properties
    `X`: `g'` extends `g` from `s`'s counter on, the fork tables stay consistent and keep their
    size, the counter does not go down, every ended path of `t` is one of `s` or has `E`, every
    recorded obligation of `t` is one of `s` or has `O`, `t`'s tree keeps the obligations of
    `s`'s and extends it (`TreeExtends`), every path still to run in `t` has `Q`, and a path with
    `Wt` in `s` gives one in `t`. -/
private structure RunStep {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ)
    (E : Ended σ → Prop) (O : ClientObl σ → Prop) (s t : DState C σ) (g g' : G) : Prop where
  ext : Γ.E s.next g g'
  wf : t.WF
  size : t.waiting.size = s.waiting.size
  next : s.next ≤ t.next
  ended : ∀ en ∈ t.ended, en ∈ s.ended ∨ E en
  keep : ∀ en ∈ s.ended, en ∈ t.ended
  obls : ∀ co ∈ t.obls, co ∈ s.obls ∨ O co
  nodes : OblsKept s.nodes t.nodes
  tree : TreeExtends s.nodes t.nodes
  live : AllQ X.Q t.next g' t
  wit : HasWt X.Wt s.next g s → HasWt X.Wt t.next g' t

/-- An `InvStep` is a `RunStep`. -/
private theorem InvStep.run {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {E : Ended σ → Prop} {O : ClientObl σ → Prop} {s t : DState C σ} {g g' : G}
    (h : InvStep X s t g g') : RunStep X E O s t g g' :=
  ⟨h.ext, h.wf, h.size, h.next, fun _ hen => .inl (h.ended ▸ hen),
    fun _ hen => h.ended ▸ hen, fun _ hco => .inl (h.obls ▸ hco), h.nodes, h.tree, h.live,
    h.wit⟩

/-- `RunStep` composes. -/
private theorem RunStep.trans {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {E : Ended σ → Prop} {O : ClientObl σ → Prop} {s t u : DState C σ} {g g' g'' : G}
    (h₁ : RunStep X E O s t g g') (h₂ : RunStep X E O t u g' g'') : RunStep X E O s u g g'' where
  ext := Γ.trans h₁.next h₁.ext h₂.ext
  wf := h₂.wf
  size := h₂.size.trans h₁.size
  next := Nat.le_trans h₁.next h₂.next
  ended en h := (h₂.ended en h).elim (h₁.ended en) .inr
  keep en h := h₂.keep en (h₁.keep en h)
  obls co h := (h₂.obls co h).elim (h₁.obls co) .inr
  nodes := h₁.nodes.trans h₂.nodes
  tree := h₁.tree.trans h₂.tree
  live := h₂.live
  wit h := h₂.wit (h₁.wit h)

/-- `RunStep` for weaker properties of the new ended paths and obligations. -/
private theorem RunStep.weaken {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {E E' : Ended σ → Prop} {O O' : ClientObl σ → Prop} {s t : DState C σ} {g g' : G}
    (h : RunStep X E O s t g g') (hE : ∀ en, E en → E' en) (hO : ∀ co, O co → O' co) :
    RunStep X E' O' s t g g' where
  ext := h.ext
  wf := h.wf
  size := h.size
  next := h.next
  ended en h' := (h.ended en h').imp id (hE en)
  keep := h.keep
  obls co h' := (h.obls co h').imp id (hO co)
  nodes := h.nodes
  tree := h.tree
  live := h.live
  wit := h.wit

/-- Ending the path `e`, being placed, is a `RunStep` whose new ended path is `e`'s record, if
    the run records ended paths; `e`'s node gets the status `status`, unless that is
    `running`. -/
private theorem endPath_run {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (g : G) (L : List (List Join × Nat))
    (Gs : List (List Join)) (hs : s.WF) (hJ : JW s (e.item :: L) Gs)
    (hW : SibW R.sh X.NeedsSib s fun _ _ => True) (hA : AllQ X.Q s.next g s) :
    ∃ g', RunStep X (fun en => en = Ended.ofEntry R.sh e status) (fun _ => False) s
      (endPath R s e status) g g' ∧
      (R.collect = true → Ended.ofEntry R.sh e status ∈ (endPath R s e status).ended) ∧
      (status ≠ .running → nodeStatus (endPath R s e status).nodes e.node = status) := by
  unfold endPath
  dsimp only
  obtain ⟨g', h⟩ := foldl_join_inv X (e.joins.length + 1) e.joins
    { s with nodes := setStatus s.nodes e.node status,
             finished := s.finished + (match status with | .finished => 1 | _ => 0),
             ended := if R.collect then s.ended.push (Ended.ofEntry R.sh e status) else s.ended }
    g L Gs ⟨hs.1, hs.2⟩ (jw_end status _ _ hJ)
    (hW.imp fun _ _ h1 _ => ⟨h1.mono (fun _ hx => hx) (fun _ hx => hx), trivial⟩) hA
  obtain ⟨hlt, hr, -⟩ := hJ.running e.item (List.mem_append_right _ List.mem_cons_self)
  have h0 : OblsKept s.nodes (setStatus s.nodes e.node status) := by
    unfold setStatus; exact oblsKept_modify _ _ _ fun _ => rfl
  have h0s := treeExtends_setStatus s.nodes e.node status hr
  refine ⟨g', ⟨h.ext, h.wf, h.size, h.next, fun en hen => ?_, fun en hen => ?_,
    fun co hco => .inl (h.obls ▸ hco), h0.trans h.nodes, h0s.trans h.tree, h.live,
    fun hw => h.wit (HasWt.extend (s := s) (fun _ hx => hx) h0s hw)⟩, fun hc => ?_,
    fun hst => ?_⟩
  · replace hen := (congrArg (fun A => en ∈ A) h.ended).mp hen
    dsimp only at hen
    split at hen
    · rcases Array.mem_push.1 hen with h' | h'
      · exact .inl h'
      · exact .inr h'
    · exact .inl hen
  · refine (congrArg (fun A => en ∈ A) h.ended).mpr ?_
    dsimp only
    split
    · exact Array.mem_push_of_mem _ hen
    · exact hen
  · refine (congrArg (fun A => _ ∈ A) h.ended).mpr ?_
    dsimp only
    simp only [hc, ↓reduceIte]
    exact Array.mem_push_self
  · have h1 : nodeStatus (setStatus s.nodes e.node status) e.node = status := by
      rw [nodeStatus_setStatus _ _ _ _ hlt]; simp
    exact (h.tree.status (by rw [h1]; exact hst)).trans h1

/-- A configuration and a path state have `Q`, and `Wt` with the obligations `os`, at some
    counter and ghost. -/
def RunProps.Holds {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ) (os : List Obl) (c : C)
    (st : PathState) : Prop :=
  ∃ n g, X.Q n g c st ∧ X.Wt n g c st os

/-- Some ended path of `ended` ended at a configuration with `Q` and `Wt` (`EndsWith`) with
    obligations that, if its status is not `running`, are those of a way through the tree
    `nodes` to its node, which has its status. -/
private def EndedW (sh : ProcBodyShape scfg C) (X : RunProps sh σ pol Γ)
    (ended : Array (Ended σ)) (nodes : Array Node) : Prop :=
  ∃ en ∈ ended, ∃ os, EndsWith sh (X.Holds os) en ∧
    (en.status ≠ .running → nodeStatus nodes en.node = en.status ∧ ∃ stk, Way nodes en.node os stk)

/-- `EndedW` carries over to more ended paths and a tree that extends it (`TreeExtends`). -/
private theorem EndedW.mono {sh : ProcBodyShape scfg C} {X : RunProps sh σ pol Γ}
    {a b : Array (Ended σ)} {na nb : Array Node} (hk : ∀ en ∈ a, en ∈ b) (ht : TreeExtends na nb)
    (h : EndedW sh X a na) : EndedW sh X b nb := by
  obtain ⟨en, hen, os, he, hw⟩ := h
  refine ⟨en, hk en hen, os, he, fun hst => ?_⟩
  obtain ⟨h1, stk, hway⟩ := hw hst
  exact ⟨(ht.status (by rw [h1]; exact hst)).trans h1, stk, hway.extend ht⟩

/-- The state `u'`, at ghost `g'`, has a path still to run with `Wt` (`HasWt`), or (when the
    run records ended paths) an ended path that ended at a configuration with `Q` and `Wt`
    (`EndedW`). -/
private def OutWt (R : Run scfg C σ) (X : RunProps R.sh σ R.pol Γ) (g' : G) (u' : DState C σ) :
    Prop :=
  HasWt X.Wt u'.next g' u' ∨ (R.collect = true → EndedW R.sh X u'.ended u'.nodes)

/-- `OutWt` carries over a `RunStep`. -/
private theorem OutWt.run {R : Run scfg C σ} {X : RunProps R.sh σ R.pol Γ} {E : Ended σ → Prop}
    {O : ClientObl σ → Prop} {u u' : DState C σ} {g g' : G} (h : OutWt R X g u)
    (hr : RunStep X E O u u' g g') : OutWt R X g' u' := by
  rcases h with h | h
  · exact .inl (hr.wit h)
  · exact .inr fun hc => (h hc).mono hr.keep hr.tree

/-- Placing an outcome `o` of `e`'s step, with path state `st`, at node `i` with joins `joins`,
    being placed, is a `RunStep` whose new ended path is a `NewEnded` one, when a continuing
    outcome has `Q`; if `o` continues with `Wt`, or stops, with the obligations of a way to `i`
    at whose fork nodes the nodes of `joins` are, the result is `OutWt`. -/
private theorem placeOutcome_run {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ)
    (s : DState C σ) (e : Entry C σ) (b : Nat) (joins : List Join) (o : Out C)
    (st : PathState) (i : Nat) (client : σ) (regions : List OpenRegion) (g : G)
    (L : List (List Join × Nat)) (Gs : List (List Join)) (hs : s.WF)
    (hj : ∀ j ∈ joins, j.fork < s.waiting.size) (hJ : JW s ((joins, i) :: L) Gs)
    (hW : SibW R.sh X.NeedsSib s fun S O => ∀ c', o = .ok c' → SibEntry S O joins c')
    (hA : AllQ X.Q s.next g s)
    (hq : ∀ c', o = .ok c' → X.Q s.next g c' { st with segment := [] }) :
    ∃ g', RunStep X (NewEnded R e o st) (fun _ => False) s
      (placeOutcome R s e b joins o st i client regions) g g' ∧
      (∀ os stk, ((∃ c', o = .ok c' ∧ X.Wt s.next g c' { st with segment := [] } os) ∨
          (∃ r, o = .stop r)) → Way s.nodes i os stk → (joins.map (·.node)).Sublist stk →
        OutWt R X g' (placeOutcome R s e b joins o st i client regions)) := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · rename_i status hinf
      obtain ⟨g', h, hin, hst⟩ := endPath_run X s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } status g L Gs hs hJ (hW.imp fun _ _ h1 _ => ⟨h1, trivial⟩) hA
      refine ⟨g', h.weaken (fun en hen => ?_) (fun _ h => h),
        fun os stk hw hway _ => .inr fun hcol => ?_⟩
      · subst hen; exact ⟨rfl, .inr ⟨c', rfl, rfl⟩⟩
      · rcases hw with ⟨c'', hc, hwc⟩ | ⟨r, hr⟩
        · cases hc
          obtain ⟨l, hl⟩ := infeasibleStatus_infeasible hinf
          refine ⟨_, hin hcol, os, ⟨fun hf => ?_,
            fun l' hl' => ⟨c', ⟨s.next, g, hq c' rfl, hwc⟩, .inr ⟨e.st.pc, ?_⟩⟩⟩,
            fun hne => ⟨hst hne, stk, hway.extend h.tree⟩⟩
          · have : status = .finished := hf
            rw [this] at hl; cases hl
          · have : status = .infeasible l' := hl'
            rw [← this]; exact hinf
        · cases hr
    · obtain ⟨g', h, hw⟩ := placeF_inv X _ s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } g L Gs hs hj hJ (hW.imp fun _ _ h1 h2 => ⟨h1, h2 c' rfl⟩) hA (hq c' rfl)
      refine ⟨g', h.run, fun os stk hwo hway hsub => .inl (hw ?_)⟩
      rcases hwo with ⟨c'', hc, hwc⟩ | ⟨r, hr⟩
      · cases hc; exact ⟨os, stk, hwc, hway, hsub⟩
      · cases hr
  | stop r =>
    obtain ⟨g', h, hin, hst⟩ := endPath_run X s
      { e with st := { st with segment := [] }, node := i, joins, client, regions } (.stopped r)
      g L Gs hs hJ (hW.imp fun _ _ h1 _ => ⟨h1, trivial⟩) hA
    refine ⟨g', h.weaken (fun en hen => ?_) (fun _ h => h),
      fun os stk _ hway _ => .inr fun hcol =>
        ⟨_, hin hcol, os, endsWith_stopped _ _ rfl,
          fun hne => ⟨hst hne, stk, hway.extend h.tree⟩⟩⟩
    subst hen
    exact ⟨rfl, .inl rfl⟩

/-- The outcome of a target the proof follows: it continues with `Wt` with the obligations
    `os`, or it stops. -/
private abbrev TargetFollowed {sh : ProcBodyShape scfg C} (X : RunProps sh σ pol Γ) (n : Nat)
    (g : G) (os : List Obl) (t : Out C × PathState × Nat × Bool) : Prop :=
  (∃ c', t.1 = .ok c' ∧ X.Wt n g c' { t.2.1 with segment := [] } os) ∨ ∃ r, t.1 = .stop r

/-- Placing a target of `e`'s step, being placed with its joins and node, is a `RunStep` whose
    new ended path is a `NewEnded` one of the target and whose new obligations are the target's,
    when the target, if it continues, has `Q`; a followed target, with the obligations of a way
    to its node at whose fork nodes the nodes of its joins are, leaves the result `OutWt`. -/
private theorem placeTarget_run {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) (t : Out C × PathState × Nat × Bool)
    (u : DState C σ) (g : G) (L : List (List Join × Nat)) (Gs : List (List Join)) (hw : u.WF)
    (hz : u.waiting.size = N) (hJ : JW u ((mkJoin t.2.2.2, t.2.2.1) :: L) Gs)
    (hW : SibW R.sh X.NeedsSib u fun S O => ∀ c', t.1 = .ok c' → SibEntry S O (mkJoin t.2.2.2) c')
    (hA : AllQ X.Q u.next g u)
    (hq : ∀ c', t.1 = .ok c' → X.Q u.next g c' { t.2.1 with segment := [] }) :
    ∃ g', RunStep X (NewEnded R e t.1 t.2.1) (fun co => co.obl ∈ t.2.1.segment) u
      (placeTarget R e b outs mkJoin rid t u) g g' ∧
      (∀ os stk, TargetFollowed X u.next g os t → Way u.nodes t.2.2.1 os stk →
        ((mkJoin t.2.2.2).map (·.node)).Sublist stk →
        OutWt R X g' (placeTarget R e b outs mkJoin rid t u)) := by
  obtain ⟨o, st, i, side⟩ := t
  have key : ∀ X' client regions,
      (∀ co ∈ X', co ∈ u.obls ∨ co.obl ∈ st.segment) →
      ∃ g', RunStep X (NewEnded R e o st) (fun co => co.obl ∈ st.segment) u
        (placeOutcome R { u with obls := X' } e b (mkJoin side) o st i client regions) g g' ∧
        (∀ os stk, TargetFollowed X u.next g os (o, st, i, side) → Way u.nodes i os stk →
          ((mkJoin side).map (·.node)).Sublist stk → OutWt R X g'
            (placeOutcome R { u with obls := X' } e b (mkJoin side) o st i client regions)) := by
    intro X' client regions hX
    obtain ⟨g', h, hwt⟩ := placeOutcome_run X { u with obls := X' } e b (mkJoin side) o st i
      client regions g L Gs hw (fun j h => hz ▸ hj side j h) hJ
      (hW.imp fun _ _ h1 h2 => ⟨h1.mono (fun _ hx => hx) (fun _ hx => hx), h2⟩) hA hq
    exact ⟨g', ⟨h.ext, h.wf, h.size, h.next, h.ended, h.keep,
      fun co hco => (h.obls co hco).elim (hX co) False.elim, h.nodes, h.tree, h.live, h.wit⟩,
      hwt⟩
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

/-- Placing the targets of `e`'s step, being placed with their joins and nodes, is a `RunStep`
    whose new ended paths are `NewEnded` ones of the targets and whose new obligations are the
    targets', when every continuing target has `Q`; a followed target, with the obligations of a
    way to its node at whose fork nodes the nodes of its joins are, leaves the result
    `OutWt`. -/
private theorem foldr_run {R : Run scfg C σ} (X : RunProps R.sh σ R.pol Γ)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid N : Nat)
    (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ) (g : G)
      (L : List (List Join × Nat)) (Gs : List (List Join)), u.WF →
    u.waiting.size = N → JW u (T.map (fun t => (mkJoin t.2.2.2, t.2.2.1)) ++ L) Gs →
    SibW R.sh X.NeedsSib u
      (fun S O => ∀ t ∈ T, ∀ c', t.1 = .ok c' → SibEntry S O (mkJoin t.2.2.2) c') →
    AllQ X.Q u.next g u →
    (∀ t ∈ T, ∀ c', t.1 = .ok c' → X.Q u.next g c' { t.2.1 with segment := [] }) →
    ∃ g', RunStep X (fun en => ∃ t ∈ T, NewEnded R e t.1 t.2.1 en)
      (fun co => ∃ t ∈ T, co.obl ∈ t.2.1.segment) u
      (T.foldr (placeTarget R e b outs mkJoin rid) u) g g' ∧
      ∀ t ∈ T, ∀ os stk, TargetFollowed X u.next g os t → Way u.nodes t.2.2.1 os stk →
        ((mkJoin t.2.2.2).map (·.node)).Sublist stk →
        OutWt R X g' (T.foldr (placeTarget R e b outs mkJoin rid) u)
  | [], u, g, _, _, hw, _, _, _, hA, _ =>
    ⟨g, ⟨Γ.refl _ _, hw, rfl, Nat.le_refl _, fun en h => .inl h,
      fun _ h => h, fun co h => .inl h, .refl _, .refl _, hA, id⟩, fun _ ht => by cases ht⟩
  | t :: T, u, g, L, Gs, hw, hz, hJ, hW, hA, hq => by
    have hJ' : JW u (T.map (fun t => (mkJoin t.2.2.2, t.2.2.1)) ++
        (mkJoin t.2.2.2, t.2.2.1) :: L) Gs :=
      hJ.perm (List.Perm.append_left _
        (by simp only [List.map_cons, List.cons_append]; exact List.perm_middle.symm)) (.refl _)
    obtain ⟨g1, h1, hw1⟩ := foldr_run X e b outs mkJoin rid N hj T u g _ Gs hw hz hJ'
      (hW.imp fun _ _ h1 h2 => ⟨h1, fun t' ht' => h2 t' (List.mem_cons_of_mem _ ht')⟩) hA
      (fun t' ht' => hq t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨g2, h2, hw2⟩ := placeTarget_run X e b outs mkJoin rid N hj t _ g1 L Gs h1.wf
      (h1.size.trans hz) (foldr_jw e b outs mkJoin rid T u _ Gs hJ').1
      (hW.imp fun _ _ h1 h2 => ⟨foldr_sib e b outs mkJoin rid T u h1
        (fun t' ht' => h2 t' (List.mem_cons_of_mem _ ht')), h2 t List.mem_cons_self⟩) h1.live
      (fun c' hc => X.qmono h1.next h1.ext (hq t (List.mem_cons_self ..) c' hc))
    simp only [List.foldr_cons]
    refine ⟨g2, (h1.weaken (fun en ⟨t', ht', h⟩ => ⟨t', List.mem_cons_of_mem _ ht', h⟩)
      (fun co ⟨t', ht', h⟩ => ⟨t', List.mem_cons_of_mem _ ht', h⟩)).trans
      (h2.weaken (fun en h => ⟨t, List.mem_cons_self .., h⟩)
        (fun co h => ⟨t, List.mem_cons_self .., h⟩)), fun t' ht' os stk hwt hway hsub => ?_⟩
    rcases List.mem_cons.1 ht' with rfl | ht'
    · refine hw2 os stk ?_ (hway.extend h1.tree) hsub
      rcases hwt with ⟨c', hc, hwc⟩ | hr
      · exact .inl ⟨c', hc, X.wmono h1.next h1.ext (hq _ (List.mem_cons_self ..) c' hc) hwc⟩
      · exact .inr hr
    · exact (hw1 t' ht' os stk hwt hway hsub).run h2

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

/-- The definitions naming a join's merged values adds, from the counter `k0`, when each merged
    value is below `k0`: new ones in front, with strictly decreasing indices from below the final
    count down to at least `k0`, each named by a symbol of its index and with a value below its
    index (`DefsCreated`). -/
private theorem nameJoinStep_fold_created {scfg : ExploreCfg}
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp) (ds : List (CoreIdent × Expression.Expr)) :
    letI := symLang scfg
    ∀ (σ0 : IStore Expression) (d0 : List Def) (k0 u0 : Nat)
      (n0 : List (Expression.Expr × Expression.Expr)),
    (∀ p ∈ ds, SymsBelow scfg.pre k0 p.2) →
    let r := ds.foldl (nameJoinStep (scfg := scfg) ta tb) (σ0, d0, k0, u0, n0)
    ∃ new : List Def, r.2.1 = new ++ d0 ∧ DefsCreated scfg.pre k0 new r.2.2.1 := by
  letI := symLang scfg
  induction ds with
  | nil => intro σ0 d0 k0 u0 n0 _; exact ⟨[], rfl, Nat.le_refl _⟩
  | cons p ds ih =>
    intro σ0 d0 k0 u0 n0 hv
    obtain ⟨x, v⟩ := p
    simp only [List.foldl_cons]
    have hv' : ∀ p ∈ ds, SymsBelow scfg.pre k0 p.2 := fun p hp => hv p (List.mem_cons_of_mem _ hp)
    generalize hr0 : nameJoinStep (scfg := scfg) ta tb (σ0, d0, k0, u0, n0) (x, v) = r0
    have hc := nameJoinStep_cases (scfg := scfg) ta tb σ0 d0 k0 u0 n0 x v
    simp only [hr0] at hc
    rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨v', s, -, -, hr⟩ | ⟨ty, hr⟩
    · have hr : r0 = (σ0, d0, k0, r0.2.2.2.1, n0) := by
        obtain ⟨a, b, c, d, e⟩ := r0
        simp only at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]
      rw [hr]
      exact ih σ0 d0 k0 _ n0 hv'
    · rw [hr]
      exact ih (σ0.update x s) d0 k0 u0 n0 hv'
    · rw [hr]
      obtain ⟨new, e1, e2⟩ := ih (σ0.update x (mkSym scfg.pre k0 ty x.name))
        ({ sym := mkSym scfg.pre k0 ty x.name, value := v, idx := k0 } :: d0) (k0 + 1) u0
        ((v, mkSym scfg.pre k0 ty x.name) :: n0)
        (fun p hp => (hv' p hp).mono (Nat.le_succ _))
      refine ⟨new ++ [{ sym := mkSym scfg.pre k0 ty x.name, value := v, idx := k0 }],
        by simp [e1], ?_⟩
      have h1 : DefsCreated scfg.pre k0
          [{ sym := mkSym scfg.pre k0 ty x.name, value := v, idx := k0 }] (k0 + 1) :=
        ⟨Nat.lt_succ_self _, ⟨ty, x.name, rfl⟩, hv (x, v) List.mem_cons_self, Nat.le_refl _⟩
      exact h1.append e2

/-- Naming a join's merged values (`nameJoinValues`, counting from `next`), when each merged value
    is below `next`, adds definitions in front of the path's, with strictly decreasing indices
    from below the counter after the naming down to at least `next`, each named by a symbol of
    its index and with a value below its index (`DefsCreated`), and records no choice. -/
theorem nameJoinValues_defs (next : Nat) (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (ds : List (CoreIdent × Expression.Expr)) (env : @IEnv Expression (symLang scfg))
    (st : PathState) (hds : ∀ p ∈ ds, SymsBelow scfg.pre next p.2) :
    (nameJoinValues next ta tb ds env st).2.1.choices = st.choices ∧
      ∃ nd, (nameJoinValues next ta tb ds env st).2.1.defs = nd ++ st.defs ∧
        DefsCreated scfg.pre next nd (nameJoinValues next ta tb ds env st).2.2.2 := by
  letI := symLang scfg
  refine ⟨rfl, ?_⟩
  exact nameJoinStep_fold_created (scfg := scfg) ta tb ds env.store st.defs next 0 [] hds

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

/-- A merge of two fresh branches (at the explorer's counter `n`) has the branches' merged
    definitions with new definitions in front, created from `n` up to below the counter after
    the merge. -/
theorem mergeBranches_defs {sh : ProcBodyShape scfg C} {P : C → Nat → Prop}
    (hJ : JoinFresh sh P)
    {j : Join} {n : Nat} {a b m : Entry C σ} {d u n' : Nat}
    (h : mergeBranches sh j n a b = some (m, d, u, n'))
    (ha : P a.cfg n ∧ StateBelow scfg.pre n a.st) (hb : P b.cfg n ∧ StateBelow scfg.pre n b.st) :
    ∃ nd, m.st.defs = nd ++ mergeDefs j a.st.defs b.st.defs ∧ DefsCreated scfg.pre n nd n' := by
  obtain ⟨ea, eb, em, st, ds, hea, heb, hm, -, -, hst, -, hn'⟩ := mergeBranches_eq h
  obtain ⟨-, -, h3⟩ := mergeEnvs_below hm (hJ.2.1 _ _ _ (hJ.1 _ _ _ ha.1 hea))
    (hJ.2.1 _ _ _ (hJ.1 _ _ _ hb.1 heb)) ha.2 hb.2
  obtain ⟨-, -, -, hstd, -⟩ := mergeEnvs_some hm
  obtain ⟨-, nd, hnd, hc⟩ := nameJoinValues_defs n a.st.types b.st.types ds em st
    (fun p hp => (h3 p hp).2)
  refine ⟨nd, ?_, hn' ▸ hc⟩
  rw [hst, hnd, hstd]

/-- The ghost that carries nothing. -/
private def unitGhost : Ghost Unit := ⟨fun _ _ _ => True, fun _ _ => trivial, fun _ _ _ => trivial⟩

/-- The property of a path freshness keeps: its configuration has `P` at the counter, and its
    path state is below it. -/
private abbrev FreshQ (P : C → Nat → Prop) : Nat → Unit → C → PathState → Prop :=
  fun n _ c st => P c n ∧ StateBelow scfg.pre n st

/-- What freshness keeps: every path's configuration has `P` at the counter and its path state
    is below it; no path is followed. -/
private def freshProps {sh : ProcBodyShape scfg C} {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hJ : MergePolicy.Merges pol → JoinFresh sh P) :
    RunProps sh σ pol unitGhost where
  Q := FreshQ P
  Wt _ _ _ _ _ := False
  qmono h _ q := ⟨hPm _ _ _ h q.1, q.2.mono h⟩
  wmono _ _ _ w := w
  usesAgree := false
  merge hp _ _ _ _ _ _ _ _ _ _ _ h ha hb :=
    let r := mergeBranches_fresh hPm (hJ hp) h ha hb
    ⟨(), r.1, trivial, r.2, fun _ w => w.elim (fun h => h) (fun h => h)⟩

/-! ## Freshness of the explorer under any merge policy -/

/-- Every path still to run has a configuration with `P` and a path state below the counter
    (`InvAt`'s condition) exactly when every one has `FreshQ` (`AllQ`). -/
private theorem invAt_live {P : C → Nat → Prop} {n : Nat} {s : DState C σ} :
    (∀ k ∈ s.liveKeys, P k.1 n ∧ StateBelow scfg.pre n k.2.1) ↔
      AllQ (FreshQ (scfg := scfg) P) n () s := by
  unfold DState.liveKeys AllQ
  constructor
  · intro h x hx; exact h x.key (List.mem_map_of_mem hx)
  · intro h k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact h x hx

/-- A `RunStep` of `FreshQ` from a state `InvAt` its counter, whose new ended paths and
    obligations are below the new counter, ends `InvAt` the new counter. -/
private theorem invAt_of_run {sh : ProcBodyShape scfg C} {P : C → Nat → Prop}
    {hPm : ∀ k n m, n ≤ m → P k n → P k m} {hJ : MergePolicy.Merges pol → JoinFresh sh P}
    {s t : DState C σ}
    {E : Ended σ → Prop} {O : ClientObl σ → Prop} (hI : InvAt (scfg := scfg) P s.next s)
    (h : RunStep (freshProps (σ := σ) (pol := pol) hPm hJ) E O s t () ())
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
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hJ : MergePolicy.Merges R.pol → JoinFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (hs : s.WF)
    (hW : JW s [e.item] [])
    (hI : InvAt (scfg := scfg) P s.next s) (hE : P e.cfg s.next ∧ StateBelow scfg.pre s.next e.st) :
    (endPath R s e status).WF ∧ s.next ≤ (endPath R s e status).next ∧
      InvAt (scfg := scfg) P (endPath R s e status).next (endPath R s e status) := by
  obtain ⟨_, h, -⟩ := endPath_run (freshProps hPm hJ) s e status () [] [] hs hW
    (SibW.of_not fun h => Bool.false_ne_true h.2) (invAt_live.1 hI.1)
  refine ⟨h.wf, h.next, invAt_of_run hI h (fun en hen => ?_) (fun _ h => h.elim)⟩
  subst hen
  exact ⟨(henv _ _ hE.1).mono h.next, hE.2.1.mono h.next⟩

/-- Under any merge policy, advancing a path that has `P` and a path state below the counter
    keeps `InvAt` at the new counter, when steps keep `P` (`StepFresh`), `P` gives a store below
    the counter, and merging keeps freshness if the policy ever merges (`JoinFresh`). -/
private theorem stepPath_fresh {R : Run scfg C σ} {P : C → Nat → Prop}
    (hPm : ∀ k n m, n ≤ m → P k n → P k m) (hstep : StepFresh R.sh P)
    (hJ : MergePolicy.Merges R.pol → JoinFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get)
    (s : DState C σ) (e : Entry C σ) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (hW : JW s [e.item] [])
    (hI : InvAt (scfg := scfg) P s.next s) (hE : P e.cfg s.next ∧ StateBelow scfg.pre s.next e.st) :
    (stepPath R s e).WF ∧ s.next ≤ (stepPath R s e).next ∧
      InvAt (scfg := scfg) P (stepPath R s e).next (stepPath R s e) := by
  unfold stepPath
  split
  · exact endPath_fresh hPm hJ henv s e _ hs hW hI hE
  · split
    · exact endPath_fresh hPm hJ henv s e _ hs hW hI hE
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact endPath_fresh hPm hJ henv s e _ hs hW hI hE
      rename_i hne
      have hne' : outs ≠ [] := fun h' => hne (by rw [h']; rfl)
      have hjw := jw_step R.sh (s := recordStep R s e outs) outs hne' hW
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
      revert hjw
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 he3 hk3 hf3
      intro hjw
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 he3 hk3 hf3 hjw ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have he3' : s3.ended = s.ended := he3
      have hk3' : s3.live = s.live := hk3
      have ho3' : s3.obls = s.obls := hf3.1
      have hx3' : s3.next = N := hf3.2
      have hI' := hI.mono hPm hN.1
      have hseg : ∀ x ∈ outs, ∀ o ∈ x.2.segment, OblBelow scfg.pre N o := fun x hx o ho =>
        ((hout x hx).2.1.2 o ho).mono (hN.2 x hx)
      have hpt := placeInTree_fresh (pre := scfg.pre) s3.nodes e outs (hn3' ▸ hI'.2.2.2) hseg
      revert hjw
      generalize placeInTree s3.nodes e outs = pt at hpt
      intro hjw
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at hpt hjw ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      have hI4 : InvAt (scfg := scfg) P ({ s3 with nodes } : DState C σ).next
          { s3 with nodes } := by
        show InvAt (scfg := scfg) P s3.next _
        rw [hx3']
        refine ⟨fun k hk => hI'.1 k ?_, fun en hen => hI'.2.1 en (he3' ▸ hen),
          fun co hco => hI'.2.2.1 co (ho3' ▸ hco), hpt.1⟩
        have hk' : k ∈ s3.liveKeys := hk
        unfold DState.liveKeys at hk' ⊢
        rwa [hk3'] at hk'
      obtain ⟨_, h, -⟩ := foldr_run (freshProps hPm hJ) e b outs mkJoin
        s.nextRegion s3.waiting.size hj3 targets { s3 with nodes } () [] [] hw4 rfl hjw
        (SibW.of_not fun h => Bool.false_ne_true h.2)
        (invAt_live.1 hI4.1)
        (fun t ht c' hc => by
          have hto := hpt.2 t ht
          obtain ⟨_, h2, h3⟩ := hout _ hto
          show FreshQ P s3.next () c' { t.2.1 with segment := [] }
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
    (hJ : MergePolicy.Merges R.pol → JoinFresh R.sh P)
    (henv : ∀ k n, P k n → StoreBelow scfg.pre n (IEnv.ofSym (R.sh.env k)).store.get) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → JW s [] [] → InvAt (scfg := scfg) P s.next s →
      s.next ≤ (exploreWith.go R.sh R finishF fuel s).next ∧
      ExploredBelow scfg.pre (exploreWith.go R.sh R finishF fuel s).next
        (exploreWith.go R.sh R finishF fuel s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ _ hI
    simp only [exploreWith.go, hcol]
    obtain ⟨h1, h2⟩ := markUnfinished_fresh R.sh henv s .outOfWork hI
    refine ⟨Nat.le_of_eq h2.symm, ?_⟩
    rw [← h2] at h1
    exact exploredBelow_finish h1
  | succ fuel ih =>
    intro s hs hW hI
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
          obtain ⟨h1, h2⟩ := ih _ (releaseWaiting_ok s hs).2 (jw_releaseWaiting hW) hI'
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
        have hW0 : JW s0 [e.item] [] := jw_pop hwork hW
        obtain ⟨g0, g1, g2⟩ := stepPath_fresh hPm hstep hJ henv s0 e hs0 he hW0 hI0 hE
        obtain ⟨h1, h2⟩ := ih _ g0 (stepPath_jw s0 e [] [] hW0) g2
        exact ⟨Nat.le_trans g1 h1, h2⟩

/-- **Under any merge policy, a run's stores and conditions mention only symbols below its
    final counter.** The final counter is at least the start's. Below it are every ended path's
    store and path condition, and the path condition and condition of every recorded obligation
    and of every obligation in the tree (`ExploredBelow`). The definitions (`defs`) of paths and
    obligations are not bounded, nor is `Result.unreached`. Given:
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
    (hjoin : MergePolicy.Merges pol → JoinFresh sh P)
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
    (jw_start start hj)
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

/-- **Under `per-path`, a run's stores and conditions mention only symbols below its final
    counter** (`ExploredBelow`, which does not bound definitions).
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

/-- **Under any merge policy, a run on a structured body has its stores and conditions below
    its final counter.** The final counter is at least the start's, and the run is
    `ExploredBelow` it (stores, path conditions and obligations' conditions; not definitions),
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
    (structuredShape_stepFresh scfg)
    (fun _ => structuredShape_joinFresh scfg) (fun _ _ hk => (CfgBelow.getEnv hk).1) hstart hst

/-- **Under any merge policy, a run on a CFG body has its stores and conditions below its
    final counter.** As `structured_exploreWith_fresh`, with `hstart` (`BlockCfgBelow`) for a CFG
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
    (cfgShape_stepFresh scfg g)
    (fun _ => cfgShape_joinFresh scfg g) (fun _ _ hk => (BlockCfgBelow.env hk).1) hstart hst

/-- **Under any merge policy, a procedure's run has its stores and conditions below its final
    counter.** In `exploreProcWith` under the merge policy `pol` (by default the policy that
    never merges), every ended path's store and path condition, and the path condition and
    condition of every recorded obligation and of every obligation in the tree, mention only
    symbols with the run's prefix below its final counter (`ExploredBelow`). Definitions are not
    bounded. Given:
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

/-! ## Steps that fork add no definitions -/

section DefsOne

/-- One outcome, or the definitions kept on every outcome and one record of choices on all
    outcomes. -/
private def OneOrKD {α : Type} (x : ForkM α) : Prop :=
  ∀ cfg st, (x cfg st).length = 1 ∨
    ((∀ o ∈ x cfg st, o.2.defs = st.defs) ∧ ∀ o ∈ x cfg st, ∀ o' ∈ x cfg st,
      o.2.choices = o'.2.choices)

/-- Every outcome of `x` followed by computations that keep the path state has the path state
    of an outcome of `x`. -/
private theorem bind_keep_state {α β : Type} {x : ForkM α} {f : α → ForkM β}
    (hf : ∀ a, Keep (f a)) (cfg : ExploreCfg) (st : PathState) :
    ∀ o ∈ (x >>= f) cfg st, ∃ p ∈ x cfg st, o.2 = p.2 := by
  intro o ho
  obtain ⟨⟨o1, s⟩, h1, ho⟩ := List.mem_flatMap.1 ho
  cases o1 with
  | ok a =>
    obtain ⟨o', he, hs⟩ := hf a cfg s
    have : o = o' := by
      have ho' : o ∈ f a cfg s := ho
      rw [he] at ho'; exact List.mem_singleton.1 ho'
    subst this
    exact ⟨_, h1, hs⟩
  | stop r =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; exact ⟨_, h1, rfl⟩

/-- A computation with one outcome is `OneOrKD`. -/
private theorem oneOrKD_of_one {α : Type} {x : ForkM α} (h : One x) : OneOrKD x :=
  fun cfg st => .inl (h cfg st)

/-- One outcome that keeps the definitions, followed by a computation that is `OneOrKD` (one
    outcome, or the definitions kept and one record of choices on every outcome), is
    `OneOrKD`. -/
private theorem oneOrKD_bind_one {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : One x)
    (hx' : ∀ cfg st, ∀ o ∈ x cfg st, o.2.defs = st.defs)
    (hf : ∀ a, OneOrKD (f a)) : OneOrKD (x >>= f) := by
  intro cfg st
  have h := hx cfg st
  have hk := hx' cfg st
  show ((x cfg st).flatMap _).length = 1 ∨
    ((∀ o ∈ (x cfg st).flatMap _, _) ∧ ∀ o ∈ (x cfg st).flatMap _, ∀ o' ∈ (x cfg st).flatMap _, _)
  match hxe : x cfg st, h with
  | [(o, st')], _ =>
    rw [hxe] at hk
    have hst' : st'.defs = st.defs := hk _ (List.mem_singleton_self _)
    cases o with
    | ok a =>
      rcases hf a cfg st' with h1 | ⟨h1, h2⟩
      · exact .inl (by simpa using h1)
      · refine .inr ⟨fun o ho => ?_, fun o ho o' ho' => ?_⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ho
          exact (h1 o ho).trans hst'
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ho ho'
          exact h2 o ho o' ho'
    | stop r => exact .inl rfl

/-- A computation that is `OneOrKD` (one outcome, or the definitions kept and one record of
    choices on every outcome), followed by one that keeps the path state, is `OneOrKD`. -/
private theorem oneOrKD_bind_keep {α β : Type} {x : ForkM α} {f : α → ForkM β}
    (hx : OneOrKD x) (hf : ∀ a, Keep (f a)) : OneOrKD (x >>= f) := by
  intro cfg st
  rcases hx cfg st with h | h
  · refine .inl ?_
    show ((x cfg st).flatMap _).length = 1
    match hxe : x cfg st, h with
    | [(o, s)], _ =>
      cases o with
      | ok a => obtain ⟨o', he, -⟩ := hf a cfg s; simp [he]
      | stop r => rfl
  · obtain ⟨hd, hc⟩ := h
    refine .inr ⟨fun o ho => ?_, fun o ho o' ho' => ?_⟩
    · obtain ⟨p, hp, he⟩ := bind_keep_state hf cfg st o ho
      rw [he]; exact hd p hp
    · obtain ⟨p, hp, he⟩ := bind_keep_state hf cfg st o ho
      obtain ⟨p', hp', he'⟩ := bind_keep_state hf cfg st o' ho'
      rw [he, he']; exact hc p hp p' hp'

/-- Every outcome of `branch` keeps the definitions and the record of choices. -/
private theorem branch_keeps (c : ExploreCfg) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (g : Expression.Expr) (cfg : ExploreCfg) (st : PathState) :
    ∀ o ∈ @InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g cfg st,
      o.2.defs = st.defs ∧ o.2.choices = st.choices := by
  intro o ho
  have ho' : o ∈ forkBranch c F σ g cfg st := ho
  rw [forkBranch_eq] at ho'
  simp only at ho'
  split at ho'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; subst ho'; exact ⟨rfl, rfl⟩
  · split at ho'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; subst ho'; exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
      rcases ho' with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- `branch` keeps the definitions and the record of choices on every outcome. -/
private theorem oneOrKD_branch (c : ExploreCfg) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (g : Expression.Expr) :
    OneOrKD (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g) :=
  fun cfg st => .inr ⟨fun o ho => (branch_keeps c F σ g cfg st o ho).1,
    fun o ho o' ho' => (branch_keeps c F σ g cfg st o ho).2.trans
      (branch_keeps c F σ g cfg st o' ho').2.symm⟩

/-- `choose` keeps the definitions. -/
private theorem choose_defs (c : ExploreCfg) (name : String) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    ∀ cfg st, ∀ o ∈ @InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ
      ty cfg st, o.2.defs = st.defs := by
  intro cfg st o ho
  have he : @InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty cfg
      st =
      match ty.toMonoType? with
      | some mty => [(.ok (mkSym cfg.pre st.next mty name),
          { st with next := st.next + 1,
                    choices := .sym (mkSym cfg.pre st.next mty name) :: st.choices })]
      | none => [(.stop .illTypedValue, st)] := rfl
  rw [he] at ho
  split at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;> subst ho <;> rfl

/-- Guard resolution has one outcome, or keeps the definitions and has one record of choices on
    every outcome (`OneOrKD`). -/
private theorem oneOrKD_resolveGuard (c : ExploreCfg) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression) :
    OneOrKD (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g) := by
  cases g with
  | det e =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    repeat' (first
      | exact oneOrKD_of_one (one_of_keep (keep_pure _))
      | exact oneOrKD_of_one (one_of_keep (keep_throw _))
      | exact oneOrKD_branch c _ _ _
      | contradiction
      | split)
  | nondet =>
    unfold resolveGuard
    refine oneOrKD_bind_one (one_choose c _ _ _ _) (choose_defs c _ _ _ _) fun v => ?_
    repeat' (first
      | exact oneOrKD_of_one (one_of_keep (keep_pure _))
      | exact oneOrKD_of_one (one_of_keep (keep_throw _))
      | split)

/-- A structured step has one outcome, or keeps the definitions and has one record of choices on
    every outcome (`OneOrKD`). -/
private theorem oneOrKD_stepInterp (c : ExploreCfg) (fuel : Nat)
    (k : @IConfig Expression (symLang c) Command) :
    OneOrKD (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
      (symStepCmd c) fuel k) := by
  have kp : ∀ {α : Type} (a : α), OneOrKD (pure a : ForkM α) :=
    fun a => oneOrKD_of_one (one_of_keep (keep_pure a))
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd => exact oneOrKD_of_one (one_symStepCmd c fuel env cmd)
    | block => exact kp _
    | ite g t e md =>
      exact oneOrKD_bind_keep (oneOrKD_resolveGuard c fuel env g) fun _ => keep_pure _
    | loop g m i b md =>
      exact oneOrKD_bind_keep (oneOrKD_resolveGuard c fuel env g) fun _ => keep_pure _
    | exit => exact kp _
  | stmts ss env =>
    match ss with
    | [] => exact kp _
    | [_] => exact kp _
    | _ :: _ :: _ => exact kp _
  | terminal => exact kp _
  | exiting => exact kp _
  | seq inner rest ih =>
    cases inner with
    | terminal => exact kp _
    | exiting => exact kp _
    | _ => exact oneOrKD_bind_keep ih fun _ => keep_pure _
  | seqs inner k ih =>
    cases inner with
    | terminal => cases k <;> exact kp _
    | exiting => cases k <;> exact kp _
    | _ => exact oneOrKD_bind_keep ih fun i => by cases i <;> exact keep_pure _
  | block label frame inner ih =>
    cases inner with
    | terminal => exact kp _
    | exiting l env =>
      show OneOrKD (if label = some l then pure _ else pure _)
      by_cases h : label = some l <;> simp only [h, ↓reduceIte] <;> exact kp _
    | _ => exact oneOrKD_bind_keep ih fun _ => keep_pure _

/-- A CFG step has one outcome, or keeps the definitions and has one record of choices on every
    outcome (`OneOrKD`). -/
private theorem oneOrKD_stepInterpCFG (c : ExploreCfg) (fuel : Nat)
    (k : @ICFGConfig String Command Expression (symLang c)) :
    OneOrKD (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c)
      _ _ _ (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) := by
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    repeat' (first
      | exact oneOrKD_of_one (one_of_keep (keep_pure _))
      | exact oneOrKD_of_one (one_of_keep (keep_throw _))
      | split)
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      exact oneOrKD_of_one (one_bind (one_bind (one_symStepCmd c fuel _ cmd)
        fun _ => one_of_keep (keep_pure _)) fun _ => one_of_keep (keep_pure _))
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        repeat' (first
          | exact oneOrKD_of_one (one_of_keep (keep_pure _))
          | exact oneOrKD_of_one (one_of_keep (keep_throw _))
          | exact oneOrKD_bind_keep (oneOrKD_branch c _ _ _) fun _ => keep_pure _
          | split)
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine oneOrKD_bind_one (one_choose c _ _ _ _) (choose_defs c _ _ _ _) fun _ => ?_
        repeat' (first
          | exact oneOrKD_of_one (one_of_keep (keep_pure _))
          | exact oneOrKD_of_one (one_of_keep (keep_throw _))
          | exact oneOrKD_bind_keep (oneOrKD_branch c _ _ _) fun _ => keep_pure _
          | split)
      | finish md => exact oneOrKD_of_one (one_of_keep (keep_pure _))
  | terminal ρ => exact oneOrKD_of_one (one_of_keep (keep_pure _))

end DefsOne

/-- Every step of the shape has one outcome, or keeps the definitions on every outcome and
    gives all its outcomes one record of choices: a step that forks draws its symbols before it
    branches. -/
def StepForkShared (sh : ProcBodyShape scfg C) : Prop :=
  ∀ fuel c st, (sh.step fuel c scfg st).length = 1 ∨
    ((∀ o ∈ sh.step fuel c scfg st, o.2.defs = st.defs) ∧
      ∀ o ∈ sh.step fuel c scfg st, ∀ o' ∈ sh.step fuel c scfg st, o.2.choices = o'.2.choices)

/-- A structured body's steps have one outcome, or keep the definitions and give all their
    outcomes one record of choices. -/
theorem structuredShape_stepForkShared (scfg : ExploreCfg) :
    StepForkShared (structuredShape scfg) :=
  fun fuel c st => oneOrKD_stepInterp scfg fuel c scfg st

/-- A CFG body's steps have one outcome, or keep the definitions and give all their outcomes one
    record of choices. -/
theorem cfgShape_stepForkShared (scfg : ExploreCfg) (g : Core.DetCFG) :
    StepForkShared (cfgShape scfg g) :=
  fun fuel c st => oneOrKD_stepInterpCFG scfg fuel c scfg st

end

end Core.SymExec
