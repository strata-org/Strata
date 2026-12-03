/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorer

/-! # Recording ended paths and obligations does not change the path tree

`exploreWith` with `collect := false` records no ended paths or obligations
(`exploreWith_no_collect`), and its path tree and next symbol index are those of the same run
with `collect := true` (`exploreWith_collect_result`, `exploreWith_collect_next`), for any
merge policy: the run writes `DState.ended` and `DState.obls` but never reads them. So the tree
`explore` returns is the one the theorems about `exploreWith` describe
(`explore_eq_exploreWith`), and the same holds for a procedure's run
(`exploreProcWith_collect_result`, `exploreProcWith_collect_next`, and
`exploreProc_eq_exploreProcWith` for `exploreProc`).

The proof follows the two runs step by step: from states that differ only in those two
records, each step of the run that does not record them gives the other run's state with the
first run's records (`Erases`).
-/

namespace Core.SymExec

public section

variable {scfg : ExploreCfg} {C σ : Type}

/-- `g'` from any state `t` gives what `g` gives from `t` with any other records, with `t`'s
    records. -/
private def Erases (g' g : DState C σ → DState C σ) : Prop :=
  ∀ t a b s, s = { t with ended := a, obls := b } →
    g' t = { g s with ended := t.ended, obls := t.obls }

/-- What `g` gives is what `g'` gives with `g`'s records. -/
private theorem Erases.back {g' g : DState C σ → DState C σ} (hg : Erases g' g)
    {t s : DState C σ} {a b} (h : s = { t with ended := a, obls := b }) :
    g s = { g' t with ended := (g s).ended, obls := (g s).obls } := by
  rw [hg t a b s h]

/-- `g'` keeps the records. -/
private theorem Erases.keeps {g' g : DState C σ → DState C σ} (hg : Erases g' g)
    (t : DState C σ) : (g' t).ended = t.ended ∧ (g' t).obls = t.obls := by
  rw [hg t t.ended t.obls t rfl]
  exact ⟨rfl, rfl⟩

/-- `Erases` holds for the composite of two steps it holds for. -/
private theorem Erases.comp {g1' g1 g2' g2 : DState C σ → DState C σ} (h1 : Erases g1' g1)
    (h2 : Erases g2' g2) : Erases (fun t => g2' (g1' t)) (fun s => g2 (g1 s)) := by
  intro t a b s h
  dsimp only
  rw [h2 _ _ _ _ (h1.back h), h1 t a b s h]

/-- `Erases` holds for a left fold of steps it holds for. -/
private theorem erases_foldl {α : Type} {g' g : DState C σ → α → DState C σ}
    (hg : ∀ x, Erases (g' · x) (g · x)) :
    ∀ l : List α, Erases (l.foldl g' ·) (l.foldl g ·)
  | [], t, a, b, s, h => by subst h; rfl
  | x :: l, t, a, b, s, h => by
    simp only [List.foldl_cons]
    have h1 := hg x t a b s h
    have h2 := erases_foldl hg l (g' t x) _ _ (g s x) ((hg x).back h)
    dsimp only at h1 h2 ⊢
    rw [h2, h1]

/-- `Erases` holds for a right fold of steps it holds for. -/
private theorem erases_foldr {α : Type} {g' g : α → DState C σ → DState C σ}
    (hg : ∀ x, Erases (g' x) (g x)) :
    ∀ l : List α, Erases (l.foldr g' ·) (l.foldr g ·)
  | [], t, a, b, s, h => by subst h; rfl
  | x :: l, t, a, b, s, h => by
    have h1 := erases_foldr hg l t a b s h
    simp only [List.foldr_cons]
    dsimp only at h1
    rw [hg x _ _ _ _ (Erases.back (erases_foldr hg l) h), h1]

/-- `Erases` holds for placing a path and for letting the paths at a join go on. -/
private theorem placeF_erases (R : Run scfg C σ) (n : Nat) :
    (∀ e, Erases (placeF { R with collect := false } n · e) (placeF R n · e)) ∧
    (∀ f, Erases (joinBranchesF { R with collect := false } n · f) (joinBranchesF R n · f)) := by
  induction n with
  | zero =>
    refine ⟨fun e t a b s h => ?_, fun f t a b s h => ?_⟩
    · subst h
      dsimp only
      unfold placeF
      split
      · rfl
      · rfl
      · contradiction
    · subst h
      dsimp only
      unfold joinBranchesF
      dsimp only
      split
      · rfl
      · exact erases_foldl (fun p t a b s h => by subst h; rfl) _ _ _ _ _ rfl
  | succ n ih =>
    have hrel : ∀ (ps : List (Entry C σ)), Erases
        (fun s => ps.foldl (fun s p => placeF { R with collect := false } n s
          { p with joins := p.joins.drop 1 }) s)
        (fun s => ps.foldl (fun s p => placeF R n s { p with joins := p.joins.drop 1 }) s) :=
      fun ps => erases_foldl (fun p => ih.1 _) ps
    have hJ : ∀ f, Erases (joinBranchesF { R with collect := false } (n + 1) · f)
        (joinBranchesF R (n + 1) · f) := by
      intro f t a b s h
      subst h
      dsimp only
      unfold joinBranchesF
      dsimp only
      split
      · rfl
      · repeat' split
        all_goals first
          | exact hrel _ _ _ _ _ rfl
          | exact ih.1 _ _ _ _ _ rfl
    refine ⟨fun e t a b s h => ?_, hJ⟩
    subst h
    dsimp only
    unfold placeF
    split
    · rfl
    · rfl
    · rename_i hn
      cases hn
      dsimp only
      split
      · exact hJ _ _ _ _ _ rfl
      · split
        · exact Erases.comp (hJ _) (ih.1 _) _ _ _ _ rfl
        · rfl

/-- `Erases` holds for leaving each join of a list (`endPath`). -/
private theorem joins_erases (R : Run scfg C σ) (m : Nat) (js : List Join) :
    Erases
      (fun s => js.foldl (fun s j => joinBranchesF { R with collect := false } m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s)
      (fun s => js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s) :=
  erases_foldl (fun j => Erases.comp (fun t a b s h => by subst h; rfl)
    ((placeF_erases R m).2 j.fork)) js

/-- `Erases` holds for ending a path. -/
private theorem endPath_erases (R : Run scfg C σ) (e : Entry C σ) (status : NodeStatus) :
    Erases (endPath { R with collect := false } · e status) (endPath R · e status) := by
  intro t a b s h
  subst h
  exact joins_erases R _ e.joins _ _ _ _ rfl

/-- `Erases` holds for placing one outcome of a step. -/
private theorem placeOutcome_erases (R : Run scfg C σ) (e : Entry C σ) (b : Nat)
    (joins : List Join) (o : Out C) (st : PathState) (i : Nat) (client : σ)
    (regions : List OpenRegion) :
    Erases (placeOutcome { R with collect := false } · e b joins o st i client regions)
      (placeOutcome R · e b joins o st i client regions) := by
  intro t a b' s h
  subst h
  dsimp only
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · exact endPath_erases R _ _ _ _ _ _ rfl
    · exact (placeF_erases R _).1 _ _ _ _ _ rfl
  | stop r => exact endPath_erases R _ _ _ _ _ _ rfl

/-- `Erases` holds for placing one target of a step. -/
private theorem placeTarget_erases (R : Run scfg C σ) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat)
    (x : Out C × PathState × Nat × Bool) :
    Erases (placeTarget { R with collect := false } e b outs mkJoin rid x)
      (placeTarget R e b outs mkJoin rid x) := by
  intro t a b' s h
  subst h
  obtain ⟨o, st, i, side⟩ := x
  unfold placeTarget
  dsimp only
  cases R.collect <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
    exact placeOutcome_erases R _ _ _ _ _ _ _ _ _ _ _ _ rfl

/-- Opening a join gives the same joins, and a state that differs only in the records. -/
private theorem openJoin_erases (sh : ProcBodyShape scfg C) (e : Entry C σ) (outs : Outcomes C)
    (t : DState C σ) (a b) (s : DState C σ) (h : s = { t with ended := a, obls := b }) :
    openJoin sh t e outs =
      ({ (openJoin sh s e outs).1 with ended := t.ended, obls := t.obls },
        (openJoin sh s e outs).2) := by
  subst h
  unfold openJoin
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- `Erases` holds for advancing one path. -/
private theorem stepPath_erases (R : Run scfg C σ) (e : Entry C σ) :
    Erases (stepPath { R with collect := false } · e) (stepPath R · e) := by
  intro t a o s h
  subst h
  dsimp only
  unfold stepPath
  dsimp only
  split
  · exact endPath_erases R _ _ _ _ _ _ rfl
  · split
    · exact endPath_erases R _ _ _ _ _ _ rfl
    · rename_i b _
      generalize R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st t.next) = outs
      split
      · exact endPath_erases R _ _ _ _ _ _ rfl
      rw [openJoin_erases R.sh e outs (recordStep { R with collect := false } t e outs) a o
        (recordStep R { t with ended := a, obls := o } e outs) rfl]
      dsimp only
      exact erases_foldr (fun x => placeTarget_erases R e b outs _ _ x) _ _ _ _ _ rfl

/-- `Erases` holds for giving the pending paths their final status. -/
private theorem markUnfinished_erases (sh : ProcBodyShape scfg C) (status : NodeStatus)
    (c : Bool) :
    Erases (σ := σ) (markUnfinished sh · status false) (markUnfinished sh · status c) := by
  intro t a b s h
  subst h
  unfold markUnfinished
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact erases_foldl (fun x t a b s h => by subst h; rfl) _ _ _ _ _ rfl

/-- `Erases` holds for putting the waiting paths back on the worklist. -/
private theorem releaseWaiting_erases :
    Erases (releaseWaiting (C := C) (σ := σ)) releaseWaiting := by
  intro t a b s h
  subst h
  unfold releaseWaiting
  exact erases_foldl (fun x t a b s h => by subst h; rfl) _ _ _ _ _ rfl

/-- The explorer's loop with `collect := false` from `t` gives the result and next symbol index
    of the loop with `R` from `t` with any records, and keeps `t`'s records, if `finish` does
    that. -/
private theorem go_erases (R : Run scfg C σ) (finish : DState C σ → Explored σ)
    (hfin : ∀ (t : DState C σ) a b s, s = { t with ended := a, obls := b } →
      (finish t).result = (finish s).result ∧ (finish t).next = (finish s).next ∧
        (finish t).ended = t.ended ∧ (finish t).obls = t.obls) :
    ∀ (fuel : Nat) (t : DState C σ) a b s, s = { t with ended := a, obls := b } →
      let x := exploreWith.go R.sh { R with collect := false } finish fuel t
      let y := exploreWith.go R.sh R finish fuel s
      x.result = y.result ∧ x.next = y.next ∧ x.ended = t.ended ∧ x.obls = t.obls := by
  intro fuel
  induction fuel with
  | zero =>
    intro t a b s h
    simp only [exploreWith.go]
    have hm := markUnfinished_erases (σ := σ) R.sh .outOfWork R.collect
    obtain ⟨h1, h2, h3, h4⟩ := hfin _ _ _ _ (hm.back h)
    obtain ⟨k1, k2⟩ := hm.keeps t
    exact ⟨h1, h2, h3.trans k1, h4.trans k2⟩
  | succ fuel ih =>
    intro t a b s h
    subst h
    have hov : overPathLimit (scfg := scfg) ({ t with ended := a, obls := b } : DState C σ) =
        overPathLimit t := rfl
    have hnw : noneWaiting ({ t with ended := a, obls := b } : DState C σ) = noneWaiting t := rfl
    simp only [exploreWith.go, hov, hnw]
    split
    · have hm := markUnfinished_erases (σ := σ) R.sh .overPathLimit R.collect
      obtain ⟨h1, h2, h3, h4⟩ := hfin _ _ _ _ (hm.back rfl)
      obtain ⟨k1, k2⟩ := hm.keeps t
      exact ⟨h1, h2, h3.trans k1, h4.trans k2⟩
    · split
      · split
        · exact hfin _ _ _ _ rfl
        · obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ (releaseWaiting_erases.back rfl)
          obtain ⟨k1, k2⟩ := releaseWaiting_erases.keeps t
          exact ⟨h1, h2, h3.trans k1, h4.trans k2⟩
      · rename_i e rest _
        obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ ((stepPath_erases R e).back rfl)
        obtain ⟨k1, k2⟩ := (stepPath_erases R e).keeps { t with work := rest }
        exact ⟨h1, h2, h3.trans k1, h4.trans k2⟩

/-- `exploreWith`'s two runs, with `collect := false` and with `collect := true`, agree on the
    result and the next symbol index, and the first records no ended path or obligation. -/
private theorem exploreWith_erases (sh : ProcBodyShape scfg C) (maxSteps : Nat)
    (start : Entry C σ) (cl : ExplorerClient σ) (pol : MergePolicy) (proc : String) :
    let x := exploreWith sh maxSteps start cl pol proc (collect := false)
    let y := exploreWith sh maxSteps start cl pol proc
    x.result = y.result ∧ x.next = y.next ∧ x.ended = #[] ∧ x.obls = #[] :=
  go_erases { sh, cl, pol, proc } _ (fun _ _ _ _ h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩)
    maxSteps _ #[] #[] _ rfl

/-- A run's result does not depend on whether it records ended paths and obligations. -/
theorem exploreWith_collect_result (sh : ProcBodyShape scfg C) (maxSteps : Nat)
    (start : Entry C σ) (cl : ExplorerClient σ) (pol : MergePolicy) (proc : String) :
    (exploreWith sh maxSteps start cl pol proc (collect := false)).result =
      (exploreWith sh maxSteps start cl pol proc).result :=
  (exploreWith_erases sh maxSteps start cl pol proc).1

/-- The next unused symbol index of a run does not depend on whether it records ended paths and
    obligations. -/
theorem exploreWith_collect_next (sh : ProcBodyShape scfg C) (maxSteps : Nat)
    (start : Entry C σ) (cl : ExplorerClient σ) (pol : MergePolicy) (proc : String) :
    (exploreWith sh maxSteps start cl pol proc (collect := false)).next =
      (exploreWith sh maxSteps start cl pol proc).next :=
  (exploreWith_erases sh maxSteps start cl pol proc).2.1

/-- A run with `collect := false` records no ended paths and no obligations. -/
theorem exploreWith_no_collect (sh : ProcBodyShape scfg C) (maxSteps : Nat)
    (start : Entry C σ) (cl : ExplorerClient σ) (pol : MergePolicy) (proc : String) :
    (exploreWith sh maxSteps start cl pol proc (collect := false)).ended = #[] ∧
      (exploreWith sh maxSteps start cl pol proc (collect := false)).obls = #[] :=
  (exploreWith_erases sh maxSteps start cl pol proc).2.2

/-- `explore`'s path tree is that of `exploreWith` with the unit client and the records on. -/
theorem explore_eq_exploreWith (sh : ProcBodyShape scfg C) (maxSteps : Nat)
    (start : Entry C Unit) (pol : MergePolicy) (proc : String) :
    explore sh maxSteps start pol proc = (exploreWith sh maxSteps start .unit pol proc).result :=
  exploreWith_collect_result sh maxSteps start .unit pol proc

/-- A procedure's run has the same result whether or not it records ended paths and
    obligations. -/
theorem exploreProcWith_collect_result {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) (pol : MergePolicy) :
    (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag pol
        (collect := false)).result =
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag pol).result := by
  unfold exploreProcWith
  split <;> simp only [exploreWith_collect_result]

/-- A procedure's run has the same next symbol index whether or not it records ended paths and
    obligations. -/
theorem exploreProcWith_collect_next {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) (pol : MergePolicy) :
    (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag pol
        (collect := false)).next =
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag pol).next := by
  unfold exploreProcWith
  split <;> simp only [exploreWith_collect_next]

/-- `exploreProc`'s result is that of `exploreProcWith` with the unit client and the records on. -/
theorem exploreProc_eq_exploreProcWith (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (extraNames : List String) (tag : String)
    (pol : MergePolicy) :
    exploreProc cfg maxSteps runFuel F p extraNames tag pol =
      (exploreProcWith cfg maxSteps runFuel F p .unit none extraNames tag pol).result :=
  exploreProcWith_collect_result cfg maxSteps runFuel F p .unit none extraNames tag pol

end

end Core.SymExec
