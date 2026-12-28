/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Tree
public import Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerJoins

/-! # An invariant of the path explorer's loop

A property of the explorer's states that every step of its loop keeps is a `LoopInv`: an
invariant `I g s` of a state `s` with a ghost `g`, a relation `K g s g' t` from a state to a
later one (with the later ghost), and what a path still to run keeps (`Pe`). `K` is reflexive
and transitive, gives `I` of its target, and carries `Pe` forward; a state with the same tree up
to status, the same counter and dead-branch obligations, and some of the paths still to run, is
`K` from the first with the same ghost (`LoopInv.transfer`).

Given that placing a path and letting a fork's paths continue are `K` (`LoopInv.Keeps`, from the
cases of `LoopKeeps`), ending a path (`LoopInv.endPath`) and placing a step's targets
(`LoopInv.foldr`) are `K`. Given what a step keeps, the explorer's loop keeps `I` to its end, and
a property `Out` of the run's result holds there (`LoopInv.go`). Two invariants, one with a
ghost and one without, combine into one (`LoopInv.and`).

`LoopInv` is for invariants of the whole state, its node array included (the tree's shape,
scoping and typing), each with its own relation `K` from a state to a later one. `RunProps`
(`PathExplorerMerging`) is the induction over the same loop for properties of single paths: `Q`
of every path still to run and `Wt` of the path the proof follows, at the explorer's counter,
which give freshness and coverage (`SymCovered`); from a state to a later one it keeps one fixed
relation, that the later tree extends the earlier one and keeps its obligations.
-/

namespace Core.SymExec

open Imperative Lambda

section

variable {scfg : ExploreCfg} {C σ G : Type}

/-- An invariant of the explorer's loop with ghosts of type `G`: the invariant `I g s` of the
    state `s` with the ghost `g`; the relation `K g s g' t` from `s` with `g` to a later state `t`
    with `g'`; and `Pe g s i c st js`, what a path at node `i`, configuration `c`, path state `st`
    and joins `js` keeps in `s` with `g`. `K` is reflexive and transitive, gives `I` of its
    target and carries `Pe` forward; a state with `s`'s tree up to status, `s`'s counter and
    dead-branch obligations, and some of `s`'s paths still to run, is `K` from `s` with the same
    ghost. -/
private structure LoopInv (C σ G : Type) where
  I : G → DState C σ → Prop
  K : G → DState C σ → G → DState C σ → Prop
  Pe : G → DState C σ → Nat → C → PathState → List Join → Prop
  refl : ∀ {g s}, I g s → K g s g s
  trans : ∀ {g s g' t g'' u}, K g s g' t → K g' t g'' u → K g s g'' u
  inv : ∀ {g s g' t}, K g s g' t → I g' t
  pe_mono : ∀ {g s g' t i c st js}, K g s g' t → Pe g s i c st js → Pe g' t i c st js
  transfer : ∀ {g s t}, I g s → Strip t.nodes s.nodes → t.next = s.next → t.dead = s.dead →
    (∀ x ∈ t.live, x ∈ s.live) → K g s g t

/-- Two invariants together: `X`, with its ghost, and `Y`, with none; each part of the pair is
    the conjunction of the two. -/
private def LoopInv.and (X : LoopInv C σ G) (Y : LoopInv C σ Unit) : LoopInv C σ G where
  I g s := X.I g s ∧ Y.I () s
  K g s g' t := X.K g s g' t ∧ Y.K () s () t
  Pe g s i c st js := X.Pe g s i c st js ∧ Y.Pe () s i c st js
  refl h := ⟨X.refl h.1, Y.refl h.2⟩
  trans h₁ h₂ := ⟨X.trans h₁.1 h₂.1, Y.trans h₁.2 h₂.2⟩
  inv h := ⟨X.inv h.1, Y.inv h.2⟩
  pe_mono h hp := ⟨X.pe_mono h.1 hp.1, Y.pe_mono h.2 hp.2⟩
  transfer h hn hx hd hl := ⟨X.transfer h.1 hn hx hd hl, Y.transfer h.2 hn hx hd hl⟩

/-- Placing a path being placed (`JW`) that keeps `Pe`, and letting a fork's paths continue,
    from a state with `I`, are `K`, for every fuel. -/
private abbrev LoopInv.Keeps (X : LoopInv C σ G) (R : Run scfg C σ) : Prop :=
  (∀ n s (e : Entry C σ) L Gs g, JW s (e.item :: L) Gs → X.I g s →
      X.Pe g s e.node e.cfg e.st e.joins → ∃ g', X.K g s g' (placeF R n s e)) ∧
    ∀ n s f L Gs g, JW s L Gs → X.I g s → ∃ g', X.K g s g' (joinBranchesF R n s f)

/-- Counting down the forks of an ended path's joins, one by one, letting their waiting paths
    continue, is `K`. -/
private theorem LoopInv.foldl_join (X : LoopInv C σ G) {R : Run scfg C σ} (hk : X.Keeps R)
    (m : Nat) :
    ∀ (js : List Join) (s : DState C σ) (L : List (List Join × Nat)) (Gs : List (List Join))
      (g : G), JW s L (js :: Gs) → X.I g s →
      ∃ g', X.K g s g' (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s)
  | [], _, _, _, _, _, hI => ⟨_, X.refl hI⟩
  | j :: js, s, L, Gs, g, hJ, hI => by
    rw [List.foldl_cons]
    have h0 := X.transfer (t := { s with inBranches := s.inBranches.modify j.fork (· - 1) }) hI
      (Strip.refl _) rfl rfl (fun _ h => h)
    obtain ⟨g1, h1⟩ := hk.2 m _ j.fork L (js :: Gs) g hJ.drop_head (X.inv h0)
    have hJ1 := (joinBranchesF_jw (R := R) m
      { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork L (js :: Gs)
      hJ.drop_head).1
    obtain ⟨g2, h2⟩ := LoopInv.foldl_join X hk m js _ L Gs g1 hJ1 (X.inv h1)
    exact ⟨g2, X.trans h0 (X.trans h1 h2)⟩

/-- Ending a path being placed is `K`. -/
private theorem LoopInv.endPath (X : LoopInv C σ G) {R : Run scfg C σ} (hk : X.Keeps R)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (L : List (List Join × Nat))
    (Gs : List (List Join)) (g : G) (hJ : JW s (e.item :: L) Gs) (hI : X.I g s) :
    ∃ g', X.K g s g' (endPath R s e status) := by
  unfold SymExec.endPath
  dsimp only
  suffices h : ∀ t : DState C σ, Strip t.nodes s.nodes → t.next = s.next → t.dead = s.dead →
      t.live = s.live → JW t L (e.joins :: Gs) →
      ∃ g', X.K g s g' (e.joins.foldl (fun s j => joinBranchesF R (e.joins.length + 1)
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) t) from
    h _ (strip_setStatus _ _ _) rfl rfl rfl (jw_end status _ _ hJ)
  intro t hn hx hd hl hJt
  have h0 := X.transfer hI hn hx hd (fun x hm => hl ▸ hm)
  obtain ⟨g1, h1⟩ := X.foldl_join hk _ e.joins t L Gs g hJt (X.inv h0)
  exact ⟨g1, X.trans h0 h1⟩

/-- Placing an outcome at node `i` with joins `joins`, being placed, that keeps `Pe` if it
    continues, is `K`. -/
private theorem LoopInv.placeOutcome (X : LoopInv C σ G) {R : Run scfg C σ} (hk : X.Keeps R)
    (s : DState C σ) (e : Entry C σ) (b : Nat) (joins : List Join) (o : Out C) (st : PathState)
    (i : Nat) (client : σ) (regions : List OpenRegion) (L : List (List Join × Nat))
    (Gs : List (List Join)) (g : G) (hJ : JW s ((joins, i) :: L) Gs) (hI : X.I g s)
    (hp : ∀ c', o = .ok c' → X.Pe g s i c' { st with segment := [] } joins) :
    ∃ g', X.K g s g' (placeOutcome R s e b joins o st i client regions) := by
  unfold SymExec.placeOutcome
  split
  · rename_i c'
    split
    · exact X.endPath hk _ _ _ L Gs g hJ hI
    · exact hk.1 _ _ _ L Gs g hJ hI (hp c' rfl)
  · exact X.endPath hk _ _ _ L Gs g hJ hI

/-- Placing a target of a step, being placed, that keeps `Pe` if it continues, is `K`. -/
private theorem LoopInv.placeTarget (X : LoopInv C σ G) {R : Run scfg C σ} (hk : X.Keeps R)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) (L : List (List Join × Nat))
    (Gs : List (List Join)) (g : G) (hJ : JW u ((mkJoin t.2.2.2, t.2.2.1) :: L) Gs)
    (hI : X.I g u)
    (hp : ∀ c', t.1 = .ok c' → X.Pe g u t.2.2.1 c' { t.2.1 with segment := [] } (mkJoin t.2.2.2)) :
    ∃ g', X.K g u g' (placeTarget R e b outs mkJoin rid t u) := by
  obtain ⟨o, st, i, side⟩ := t
  have key : ∀ v : DState C σ, v.nodes = u.nodes → v.next = u.next → v.dead = u.dead →
      v.live = u.live → JW v ((mkJoin side, i) :: L) Gs → ∀ client regions,
      ∃ g', X.K g u g' (SymExec.placeOutcome R v e b (mkJoin side) o st i client regions) := by
    intro v h1 h2 h3 h4 hJv client regions
    have h0 := X.transfer hI (by rw [h1]; exact Strip.refl _) h2 h3 (fun x hm => h4 ▸ hm)
    obtain ⟨g1, h5⟩ := X.placeOutcome hk v e b _ o st i client regions L Gs g hJv (X.inv h0)
      (fun c' hc => X.pe_mono h0 (hp c' hc))
    exact ⟨g1, X.trans h0 h5⟩
  unfold SymExec.placeTarget
  dsimp only
  split
  all_goals split <;> exact key _ (by rfl) (by rfl) (by rfl) (by rfl) (by exact hJ) _ _

/-- Placing a step's targets, being placed, each keeping `Pe` if it continues, is `K`. -/
private theorem LoopInv.foldr (X : LoopInv C σ G) {R : Run scfg C σ} (hk : X.Keeps R)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ)
      (L : List (List Join × Nat)) (Gs : List (List Join)) (g : G),
      JW u (T.map (fun t => (mkJoin t.2.2.2, t.2.2.1)) ++ L) Gs → X.I g u →
      (∀ t ∈ T, ∀ c', t.1 = .ok c' →
        X.Pe g u t.2.2.1 c' { t.2.1 with segment := [] } (mkJoin t.2.2.2)) →
      ∃ g', X.K g u g' (T.foldr (SymExec.placeTarget R e b outs mkJoin rid) u)
  | [], _, _, _, _, _, hI, _ => ⟨_, X.refl hI⟩
  | t :: T, u, L, Gs, g, hJ, hI, hT => by
    rw [List.foldr_cons]
    have hJ' : JW u (T.map (fun t => (mkJoin t.2.2.2, t.2.2.1)) ++
        ((mkJoin t.2.2.2, t.2.2.1) :: L)) Gs :=
      hJ.perm (List.Perm.append_left _
        (by simp only [List.map_cons, List.cons_append]; exact List.perm_middle.symm)) (.refl _)
    obtain ⟨g1, h1⟩ := LoopInv.foldr X hk e b outs mkJoin rid T u _ Gs g hJ' hI
      (fun t' ht' => hT t' (List.mem_cons_of_mem _ ht'))
    have hJ1 := (foldr_jw (R := R) e b outs mkJoin rid T u _ Gs hJ').1
    obtain ⟨g2, h2⟩ := X.placeTarget hk e b outs mkJoin rid t _ L Gs g1 hJ1 (X.inv h1)
      (fun c' hc => X.pe_mono h1 (hT t List.mem_cons_self c' hc))
    exact ⟨g2, X.trans h1 h2⟩

/-- **The explorer's loop keeps the invariant to its end**, for a run that collects its ended
    paths (`R.collect`), where `Out` holds of the start and the run's result, given: every path
    still to run keeps `Pe`; advancing a path being placed that keeps `Pe` gives `I` for some
    ghost, and `Out` of the result from there gives it from the start; putting the waiting paths
    back on the worklist keeps `I`, likewise; `Out` holds of a state and its result when the run
    stops there; and `K` carries `Out` back. -/
private theorem LoopInv.go (X : LoopInv C σ G) {R : Run scfg C σ} (hcol : R.collect = true)
    {Out : DState C σ → Result → Prop}
    (hlive : ∀ g s, X.I g s → ∀ x ∈ s.live, X.Pe g s x.node x.cfg x.st x.joins)
    (hstep : ∀ g s e, JW s [e.item] [] → X.I g s → X.Pe g s e.node e.cfg e.st e.joins →
      ∃ g', X.I g' (stepPath R s e) ∧ ∀ r, Out (stepPath R s e) r → Out s r)
    (hrel : ∀ g s, X.I g s →
      X.I g (releaseWaiting s) ∧ ∀ r, Out (releaseWaiting s) r → Out s r)
    (hfin : ∀ g s status, X.I g s → Out s (done (markUnfinished R.sh s status true)))
    (hdone : ∀ g s, X.I g s → Out s (done s))
    (hout : ∀ g s g' t r, X.K g s g' t → Out t r → Out s r) :
    ∀ (fuel : Nat) (s : DState C σ) (g : G), JW s [] [] → X.I g s →
      Out s (exploreWith.go R.sh R finT fuel s).result := by
  intro fuel
  induction fuel with
  | zero =>
    intro s g _ hI
    simp only [exploreWith.go, hcol]
    exact hfin g s _ hI
  | succ fuel ih =>
    intro s g hJ hI
    simp only [exploreWith.go, hcol]
    split
    · exact hfin g s _ hI
    · split
      · split
        · exact hdone g s hI
        · obtain ⟨h1, h2⟩ := hrel g s hI
          exact h2 _ (ih _ g (jw_releaseWaiting hJ) h1)
      · rename_i e rest hwork
        have h0 := X.transfer (t := { s with work := rest }) hI (Strip.refl _) rfl rfl
          (fun x hx => by
            simp only [DState.live, hwork, List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with h | h
            · exact .inl (.inr h)
            · exact .inr h)
        have hJ0 := jw_pop hwork hJ
        obtain ⟨g1, h1, h2⟩ := hstep g _ e hJ0 (X.inv h0)
          (X.pe_mono h0 (hlive g s hI e (by simp [DState.live, hwork])))
        exact hout g s g _ _ h0 (h2 _ (ih _ g1 (stepPath_jw _ e [] [] hJ0) h1))

end

end Core.SymExec
