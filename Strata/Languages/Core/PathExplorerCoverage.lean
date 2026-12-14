/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExecProps
import all Strata.DL.Imperative.Interpreter

/-! # Coverage of the path explorer under `per-path`

The coverage argument is a forward simulation along the explorer's loop. A property `P` of a path's
configuration and path state picks out the run being followed, for example "the path condition holds
under a model". At each step `StepClosed` matches that run with one of the
explorer's outcomes, and the coverage invariant (`Witness`, drawn below) says the explorer never
loses the path that matches it. That needs the merge policy that never merges (`per-path`), since a
merge replaces two paths by a new one; runs that merge are not covered here.

`B` is the condition under which a step may fail to keep `P`: for "the path condition holds under
a model", a step whose model makes an `assume` false, which no outcome of the step satisfies.

`exploreWith_covers`: if every ended path finished or is infeasible, some path finished with
`P`, or some path is infeasible at a configuration with `P`, or `B` held at a configuration with
`P`. `PathExplorerObligations` ties the case where no outcome satisfies the model to the run's
tree, using facts about steps proved here for both kinds of body (`StepExt`, `StepForks`,
`StepTotal`, `StepAssumeAdds`; see "How a step changes the path condition").

A step (`StepClosed`), from a configuration with `P`, at a fresh seed (defined below):

```
       (c, st) : P
           |  one step: one outcome, or two at a fork
       +---+---+
      out1    out2        some outcome continues with P, or stops; else B holds at (c, st)
```

The proof follows one path that has `P` (marked `*`) and ignores the others:

```
        root *            P at the start
          |
        fork
        /   \
       *     .            a step keeps P on some outcome: the mark moves there
      / \     \
     .   *     .
         |
         * finished       the marked path finishes: P holds there
```

The invariant (`Witness`), kept by every round of the loop:

```
  (a) a path still to run has P (and its counter is at most the explorer's)
  (b) or an ended path, if it finished, finished with P; if infeasible, is infeasible with P
  (c) or B held at a configuration with P
```

A round that steps another path keeps (a): placing and ending paths keep every other path (`Kept`)
and never lower the explorer's counter. A round on the marked path gives (a) for the outcome that
keeps `P`; (b) if the path ends instead of stepping, or that outcome stops or is infeasible
(`infeasibleStatus`); (c) if `B` holds. (b) and (c) are never undone, since ended paths stay
recorded. At the end of the run no path is left to run (a run that stops early records the paths
still pending as ended: finished only if already at a finished configuration), so (b) or (c) holds;
if every ended path finished or is infeasible (the hypothesis, on `Explored.ended`), (b) gives a
path that finished with `P` or is infeasible with `P`.

A seed is fresh for a path when it is at or above the path's counter (`PathState.next`). The
explorer seeds every step with its own counter (`DState.next`), which, under the policy that
never merges, is at or above the counter of every path still to run: a step raises it to at
least each outcome's counter (`recordStep`), and placing and ending paths keep it.
-/

namespace Core.SymExec

open Imperative Lambda

public section

variable {scfg : ExploreCfg} {C σ : Type}

/-! ## Paths still to run -/

/-- The paths of an explorer state still to run: on the worklist, or waiting at a join. -/
private def DState.live (s : DState C σ) : List (Entry C σ) := s.work ++ s.waiting.toList.flatten

/-- Two entries at the same configuration with the same path state. -/
private def Entry.Same (x y : Entry C σ) : Prop := x.cfg = y.cfg ∧ x.st = y.st

/-- Every path still to run in `s` has a counterpart in `s'`, and `s'` keeps every ended path
    of `s`. -/
private def Kept (s s' : DState C σ) : Prop :=
  (∀ x ∈ s.live, ∃ y ∈ s'.live, x.Same y) ∧ ∀ x ∈ s.ended, x ∈ s'.ended

/-- The fork tables of an explorer state are consistent: the two per-fork arrays have the same
    size, and every open join of a path still to run names a fork in them. -/
private def DState.WF (s : DState C σ) : Prop :=
  s.waiting.size = s.inBranches.size ∧ ∀ e ∈ s.live, ∀ j ∈ e.joins, j.fork < s.waiting.size

/-- An entry is `Same` as itself. -/
private theorem Entry.Same.refl (x : Entry C σ) : x.Same x := ⟨rfl, rfl⟩

/-- `Same` is transitive. -/
private theorem Entry.Same.trans {x y z : Entry C σ} (h₁ : x.Same y) (h₂ : y.Same z) : x.Same z :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- A state keeps its own paths. -/
private theorem Kept.refl (s : DState C σ) : Kept s s :=
  ⟨fun x hx => ⟨x, hx, .refl x⟩, fun _ h => h⟩

/-- `Kept` is transitive. -/
private theorem Kept.trans {s₁ s₂ s₃ : DState C σ} (h₁ : Kept s₁ s₂) (h₂ : Kept s₂ s₃) :
    Kept s₁ s₃ :=
  ⟨fun x hx =>
    let ⟨y, hy, hxy⟩ := h₁.1 x hx
    let ⟨z, hz, hyz⟩ := h₂.1 y hy
    ⟨z, hz, hxy.trans hyz⟩,
   fun x hx => h₂.2 x (h₁.2 x hx)⟩

/-! ## List facts -/

/-- An element of the flattening of `l` with its `i`-th list extended by `e` is in the
    flattening of `l` or is `e`, and conversely when `i` is in bounds. -/
private theorem mem_flatten_modify_append {α : Type} {l : List (List α)} {i : Nat} {e x : α}
    (hi : i < l.length) :
    x ∈ (l.modify i (· ++ [e])).flatten ↔ x ∈ l.flatten ∨ x = e := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [List.modify, List.modifyHead, or_comm, or_left_comm]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.modify_succ_cons, List.flatten_cons, List.mem_append, ih hi, or_assoc]

/-- An element of the flattening of `l` is in the flattening of `l` with its `i`-th list
    replaced by `[]`, or in that `i`-th list. -/
private theorem mem_flatten_of_set_nil {α : Type} {l : List (List α)} {i : Nat} {x : α}
    (h : x ∈ l.flatten) : x ∈ (l.set i []).flatten ∨ x ∈ l[i]?.getD [] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.flatten_cons, List.mem_append] at h
    cases i with
    | zero =>
      rcases h with h | h
      · exact Or.inr (by simpa using h)
      · exact Or.inl (by simpa using h)
    | succ i =>
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · rcases ih h (i := i) with h' | h'
        · exact Or.inl (by simp [h'])
        · exact Or.inr (by simpa using h')

/-! ## Placing paths keeps them -/

/-- A state with `e` added to the worklist keeps every path of `s`, and `e`. -/
private theorem kept_push_work (s : DState C σ) (e : Entry C σ) :
    Kept s { s with work := e :: s.work } ∧
      (∃ y ∈ ({ s with work := e :: s.work } : DState C σ).live, e.Same y) := by
  refine ⟨⟨fun x hx => ⟨x, ?_, .refl x⟩, fun _ h => h⟩, ⟨e, ?_, .refl e⟩⟩
  · simp only [DState.live, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · simp [DState.live]

/-- Adding `e` to the worklist keeps the fork tables consistent if `e`'s joins name forks in
    them. -/
private theorem wf_push_work {s : DState C σ} {e : Entry C σ} (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) :
    ({ s with work := e :: s.work } : DState C σ).WF := by
  refine ⟨hs.1, fun x hx => ?_⟩
  simp only [DState.live, List.mem_append, List.mem_cons] at hx
  rcases hx with (rfl | hx) | hx
  · exact he
  · exact hs.2 x (by simp [DState.live, hx])
  · exact hs.2 x (by simp [DState.live, hx])

/-- Folding a placement over `ps` keeps every path, each `p ∈ ps` (up to `Same`), and the
    consistency of the fork tables, if each placement does. -/
private theorem foldl_kept {g : DState C σ → Entry C σ → DState C σ} :
    ∀ (ps : List (Entry C σ)) (s : DState C σ),
    (∀ s p, s.WF → p ∈ ps → (∀ j ∈ p.joins, j.fork < s.waiting.size) →
      Kept s (g s p) ∧ (∃ y ∈ (g s p).live, p.Same y) ∧ (g s p).WF ∧
        (g s p).waiting.size = s.waiting.size) →
    s.WF → (∀ p ∈ ps, ∀ j ∈ p.joins, j.fork < s.waiting.size) →
    Kept s (ps.foldl g s) ∧ (∀ p ∈ ps, ∃ y ∈ (ps.foldl g s).live, p.Same y) ∧
      (ps.foldl g s).WF ∧ (ps.foldl g s).waiting.size = s.waiting.size
  | [], s, _, hs, _ => ⟨.refl s, by simp, hs, rfl⟩
  | p :: ps, s, hg, hs, hps => by
    obtain ⟨hk, hp, hw, hz⟩ := hg s p hs (by simp) (hps p (by simp))
    obtain ⟨hk', hps', hw', hz'⟩ := foldl_kept ps (g s p)
      (fun s q h hq hj => hg s q h (by simp [hq]) hj) hw
      (fun q hq j hj => hz ▸ hps q (by simp [hq]) j hj)
    refine ⟨hk.trans hk', ?_, hw', hz'.trans hz⟩
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · obtain ⟨y, hy, hpy⟩ := hp
      obtain ⟨z, hz, hyz⟩ := hk'.1 y hy
      exact ⟨z, hz, hpy.trans hyz⟩
    · exact hps' q hq

/-- An element of the flattening of `l` with its `i`-th list replaced by `[]` is in the
    flattening of `l`. -/
private theorem mem_flatten_of_mem_set_nil {α : Type} {l : List (List α)} {i : Nat} {x : α}
    (h : x ∈ (l.set i []).flatten) : x ∈ l.flatten := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.flatten_cons, List.nil_append] at h; simp [h]
    | succ i =>
      simp only [List.set_cons_succ, List.flatten_cons, List.mem_append] at h
      rcases h with h | h
      · simp [h]
      · simp [ih h]

/-- A path waiting at fork `f`'s join is still to run. -/
private theorem mem_live_of_waiting {s : DState C σ} {f : Nat} {p : Entry C σ}
    (h : p ∈ s.waiting[f]?.getD []) : p ∈ s.live := by
  simp only [DState.live, List.mem_append, List.mem_flatten]
  refine Or.inr ⟨s.waiting[f]?.getD [], ?_, h⟩
  cases hf : s.waiting[f]? with
  | none => simp [hf] at h
  | some l =>
    simp only [Option.getD_some]
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)

/-- `s` with fork `f`'s waiting paths taken out and `k` paths counted as waiting, as
    `joinBranchesF` does before it lets them continue. -/
private abbrev clearFork (s : DState C σ) (f k : Nat) : DState C σ :=
  { s with waiting := s.waiting.set! f [], waitingCount := k, inBranches := s.inBranches.set! f 0 }

/-- Taking fork `f`'s waiting paths out of `s`: every other path stays, the fork tables stay
    consistent, and their size and the ended paths are unchanged. -/
private theorem clear_facts (s : DState C σ) (f k : Nat) (hs : s.WF) :
    let s1 := clearFork s f k
    (∀ x ∈ s.live, x ∈ s1.live ∨ x ∈ s.waiting[f]?.getD []) ∧ s1.WF ∧
      s1.waiting.size = s.waiting.size ∧ s1.ended = s.ended := by
  intro s1
  have hsz : s1.waiting.size = s.waiting.size := by simp [s1]
  refine ⟨?_, ⟨?_, ?_⟩, hsz, rfl⟩
  · intro x hx
    simp only [DState.live, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [s1, DState.live, hx])
    · rcases mem_flatten_of_set_nil (i := f) hx with h | h
      · exact Or.inl (by simp only [s1, DState.live, Array.set!_eq_setIfInBounds,
          Array.toList_setIfInBounds, List.mem_append]; exact Or.inr h)
      · exact Or.inr (by simpa using h)
  · simp [s1, hs.1]
  · intro x hx j hj
    rw [hsz]
    apply hs.2 x _ j hj
    simp only [s1, DState.live, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
      List.mem_append] at hx
    simp only [DState.live, List.mem_append]
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (mem_flatten_of_mem_set_nil hx)

/-- What placing a path does to the paths still to run: it keeps every path of the state, adds
    the placed one (up to `Same`), and keeps the fork tables consistent and their size. -/
private def PlaceOK (g : DState C σ → Entry C σ → DState C σ) : Prop :=
  ∀ s e, s.WF → (∀ j ∈ e.joins, j.fork < s.waiting.size) →
    Kept s (g s e) ∧ (∃ y ∈ (g s e).live, e.Same y) ∧ (g s e).WF ∧
      (g s e).waiting.size = s.waiting.size

/-- Adding a path to the worklist is a placement. -/
private theorem placeOK_push_work :
    PlaceOK (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := p.joins.drop 1 } :: s.work }) := by
  intro s e hs he
  obtain ⟨hk, y, hy, hey⟩ := kept_push_work s { e with joins := e.joins.drop 1 }
  exact ⟨hk, ⟨y, hy, hey⟩, wf_push_work hs fun j hj => he j (List.mem_of_mem_drop hj), rfl⟩

/-- A placement of each path with its innermost join dropped is a placement. -/
private theorem placeOK_drop {g : DState C σ → Entry C σ → DState C σ} (hg : PlaceOK g) :
    PlaceOK (fun s p => g s { p with joins := p.joins.drop 1 }) := by
  intro s e hs he
  obtain ⟨hk, ⟨y, hy, hey⟩, hw, hz⟩ :=
    hg s { e with joins := e.joins.drop 1 } hs fun j hj => he j (List.mem_of_mem_drop hj)
  exact ⟨hk, ⟨y, hy, hey⟩, hw, hz⟩

/-- Under the policy that never merges, letting the paths waiting at fork `f` continue keeps
    every path, given that placing with fuel below `n` does. -/
private theorem joinBranchesF_kept {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never) (n : Nat)
    (hplace : ∀ m < n, PlaceOK (placeF R m)) (s : DState C σ) (f : Nat) (hs : s.WF) :
    Kept s (joinBranchesF R n s f) ∧ (joinBranchesF R n s f).WF ∧
      (joinBranchesF R n s f).waiting.size = s.waiting.size := by
  rw [joinBranchesF]
  dsimp only
  split
  · exact ⟨.refl s, hs, rfl⟩
  · obtain ⟨hk1, hw1, hz1, he1⟩ := clear_facts s f
      (s.waitingCount - (s.waiting[f]?.getD []).length) hs
    -- Folding a placement over the waiting paths gives back every path of `s`.
    have hrel : ∀ {g : DState C σ → Entry C σ → DState C σ}, PlaceOK g →
        ∀ qs, qs = s.waiting[f]?.getD [] →
        let s1 := clearFork s f (s.waitingCount - (s.waiting[f]?.getD []).length)
        Kept s (qs.foldl g s1) ∧ (qs.foldl g s1).WF ∧
          (qs.foldl g s1).waiting.size = s.waiting.size := by
      intro g hg qs hqs s1
      obtain ⟨hk, hps, hw, hz⟩ := foldl_kept (g := g) qs s1
        (fun s p h _ hj => hg s p h hj) hw1
        (fun p hp j hj => hz1 ▸ hs.2 p (mem_live_of_waiting (hqs ▸ hp)) j hj)
      refine ⟨⟨fun x hx => ?_, fun x hx => hk.2 x (he1 ▸ hx)⟩, hw, hz.trans hz1⟩
      rcases hk1 x hx with h | h
      · exact hk.1 x h
      · exact hps x (hqs ▸ h)
    match n with
    | 0 => exact hrel placeOK_push_work _ rfl
    | n + 1 =>
      have hp := placeOK_drop (hplace n (Nat.lt_succ_self n))
      dsimp only
      split
      · split
        · split
          · exact hrel hp _ rfl
          · simp only [hpol, MergePolicy.never, Bool.not_false, ↓reduceIte]
            exact hrel hp _ rfl
        · exact hrel hp _ rfl
      · exact hrel hp _ rfl

/-- Adding `e` to the waiting paths of fork `i` (in bounds) keeps every path, adds `e`, and keeps
    the fork tables consistent if `e`'s joins name forks in them. -/
private theorem wait_facts (s : DState C σ) (e : Entry C σ) (i k : Nat) (hs : s.WF)
    (hi : i < s.waiting.size) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) :
    let s1 : DState C σ := { s with waiting := s.waiting.modify i (· ++ [e]), waitingCount := k }
    Kept s s1 ∧ (∃ y ∈ s1.live, e.Same y) ∧ s1.WF ∧ s1.waiting.size = s.waiting.size := by
  intro s1
  have hmem : ∀ x, x ∈ s1.live ↔ x ∈ s.live ∨ x = e := by
    intro x
    simp only [s1, DState.live, List.mem_append, Array.toList_modify]
    rw [mem_flatten_modify_append (by simpa using hi)]
    exact or_assoc.symm
  have hsz : s1.waiting.size = s.waiting.size := by simp [s1]
  refine ⟨⟨fun x hx => ⟨x, (hmem x).2 (Or.inl hx), .refl x⟩, fun _ h => h⟩,
    ⟨e, (hmem e).2 (Or.inr rfl), .refl e⟩, ⟨by simp [s1, hs.1], fun x hx j hj => ?_⟩, hsz⟩
  rw [hsz]
  rcases (hmem x).1 hx with hx | rfl
  · exact hs.2 x hx j hj
  · exact he j hj

/-- Under the policy that never merges, placing a path keeps every path, adds the placed one,
    and keeps the fork tables consistent. -/
private theorem placeF_ok {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never) :
    ∀ n, PlaceOK (placeF R n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s e hs he
  unfold placeF
  split
  · exact ⟨(kept_push_work s e).1, (kept_push_work s e).2, wf_push_work hs he, rfl⟩
  · exact ⟨(kept_push_work s e).1, (kept_push_work s e).2, wf_push_work hs he, rfl⟩
  · rename_i j js m hj
    have hjf : j.fork < s.waiting.size := he j (by simp [hj])
    have hjs : ∀ j' ∈ js, j'.fork < s.waiting.size := fun j' h => he j' (by simp [hj, h])
    have hjoin := joinBranchesF_kept hpol (m + 1) (fun k hk => ih k hk)
    split
    · obtain ⟨hk1, hy1, hw1, hz1⟩ := wait_facts s e j.fork (s.waitingCount + 1) hs hjf he
      obtain ⟨hk2, hw2, hz2⟩ := hjoin _ j.fork hw1
      obtain ⟨y, hy, hey⟩ := hy1
      obtain ⟨z, hz, hyz⟩ := hk2.1 y hy
      exact ⟨hk1.trans hk2, ⟨z, hz, hey.trans hyz⟩, hw2, hz2.trans hz1⟩
    · split
      · let s1 : DState C σ := { s with inBranches := s.inBranches.modify j.fork (· - 1) }
        have hw1 : s1.WF := ⟨by simp [s1, hs.1], hs.2⟩
        obtain ⟨hk2, hw2, hz2⟩ := hjoin s1 j.fork hw1
        obtain ⟨hk3, hy3, hw3, hz3⟩ := ih m (by omega) _ { e with joins := js } hw2
          (fun j' h => hz2 ▸ hjs j' h)
        have hk1 : Kept s s1 := Kept.refl s
        obtain ⟨y, hy, hey⟩ := hy3
        exact ⟨hk1.trans (hk2.trans hk3), ⟨y, hy, ⟨hey.1, hey.2⟩⟩, hw3, hz3.trans hz2⟩
      · exact ⟨(kept_push_work s e).1, (kept_push_work s e).2, wf_push_work hs he, rfl⟩

/-! ## Ending paths keeps the others -/

/-- A state with only its per-fork counts changed keeps its paths and the consistency of its
    fork tables. -/
private theorem wf_modify_inBranches {s : DState C σ} (hs : s.WF) (i : Nat) (g : Nat → Nat) :
    ({ s with inBranches := s.inBranches.modify i g } : DState C σ).WF :=
  ⟨by simp [hs.1], hs.2⟩

/-- Under the policy that never merges, decrementing a fork's count and letting its waiting
    paths continue, for each join of a list in turn, keeps every path. -/
private theorem foldl_join_kept {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never) (m : Nat) :
    ∀ (js : List Join) (s : DState C σ), s.WF →
    Kept s (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s) ∧
      (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s).WF ∧
      (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s).waiting.size =
        s.waiting.size
  | [], s, hs => ⟨.refl s, hs, rfl⟩
  | j :: js, s, hs => by
    simp only [List.foldl_cons]
    obtain ⟨hk1, hw1, hz1⟩ := joinBranchesF_kept hpol m (fun k _ => placeF_ok hpol k) _ j.fork
      (wf_modify_inBranches hs j.fork (· - 1))
    obtain ⟨hk2, hw2, hz2⟩ := foldl_join_kept hpol m js _ hw1
    exact ⟨(Kept.refl s).trans (hk1.trans hk2), hw2, hz2.trans hz1⟩

/-- The record `endPath` keeps of the path `e` ending with `status`. -/
private abbrev endedOf (R : Run scfg C σ) (e : Entry C σ) (status : NodeStatus) : Ended σ :=
  Ended.ofEntry R.sh e status

/-- Under the policy that never merges, ending a path records it and keeps every other path. -/
private theorem endPath_ok {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (status : NodeStatus)
    (hs : s.WF) :
    Kept s (endPath R s e status) ∧ (endPath R s e status).WF ∧
      (endPath R s e status).waiting.size = s.waiting.size ∧
      endedOf R e status ∈ (endPath R s e status).ended := by
  unfold endPath
  simp only [hcol, ↓reduceIte]
  let s1 : DState C σ :=
    { s with nodes := setStatus s.nodes e.node status,
             finished := s.finished + (match status with | .finished => 1 | _ => 0),
             ended := s.ended.push (endedOf R e status) }
  have hk1 : Kept s s1 := ⟨fun x hx => ⟨x, hx, .refl x⟩, fun x hx => Array.mem_push.2 (Or.inl hx)⟩
  have hw1 : s1.WF := hs
  obtain ⟨hk2, hw2, hz2⟩ := foldl_join_kept hpol (e.joins.length + 1) e.joins s1 hw1
  exact ⟨hk1.trans hk2, hw2, hz2, hk2.2 _ (Array.mem_push.2 (Or.inr rfl))⟩

/-! ## Opening joins and placing outcomes -/

/-- Decrementing or incrementing per-fork counts along a list of joins keeps the array's size. -/
private theorem size_foldl_modify (js : List Join) (a : Array Nat) (g : Nat → Nat) :
    (js.foldl (fun l j => l.modify j.fork g) a).size = a.size := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih => simp [ih]

/-- Opening a join keeps every path and the consistency of the fork tables, does not shrink
    them, and gives each side joins that name forks in them. -/
private theorem openJoin_ok (sh : ProcBodyShape scfg C) (s : DState C σ) (e : Entry C σ)
    (outs : Outcomes C) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) :
    Kept s (openJoin sh s e outs).1 ∧ (openJoin sh s e outs).1.WF ∧
      s.waiting.size ≤ (openJoin sh s e outs).1.waiting.size ∧
      ∀ side, ∀ j ∈ (openJoin sh s e outs).2 side,
        j.fork < (openJoin sh s e outs).1.waiting.size := by
  have hsz : (e.joins.foldl (fun l j => l.modify j.fork (· + (outs.length - 1))) s.inBranches).size
      = s.waiting.size := by rw [size_foldl_modify, hs.1]
  unfold openJoin
  dsimp only
  split
  · exact ⟨.refl _, ⟨hsz.symm, hs.2⟩, Nat.le_refl _, fun _ => he⟩
  · split
    · rename_i g site _ _
      refine ⟨⟨fun x hx => ⟨x, ?_, .refl x⟩, fun _ h => h⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [DState.live, List.mem_append, Array.toList_push, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil] at hx ⊢
        exact hx
      · simp [hsz]
      · intro x hx j hj
        simp only [DState.live, List.mem_append, Array.toList_push, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil] at hx
        have := hs.2 x (by simpa [DState.live] using hx) j hj
        simp only [Array.size_push]; omega
      · simp
      · intro side j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · simp [hsz]
        · have := he j hj; simp only [Array.size_push]; omega
    · exact ⟨.refl _, ⟨hsz.symm, hs.2⟩, Nat.le_refl _, fun _ => he⟩
    · exact ⟨.refl _, ⟨hsz.symm, hs.2⟩, Nat.le_refl _, fun _ => he⟩

/-- Every outcome of a step is one of the targets `placeInTree` returns, with some node and side. -/
private theorem placeInTree_targets (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C) :
    ∀ x ∈ outs, ∃ i b, (x.1, x.2, i, b) ∈ (placeInTree nodes e outs).2 := by
  -- The fold over the indexed outcomes keeps the targets it has and adds one per outcome.
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      (∀ t ∈ ts, t ∈ r.2) ∧ ∀ x ∈ l, ∃ i b, (x.1.1, x.1.2, i, b) ∈ r.2 := by
    intro l
    induction l with
    | nil => intro ns ts; simp
    | cons x l ih =>
      intro ns ts
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih _ _
      refine ⟨fun t ht => h1 t (by simp [ht]), ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨ns.size, _ == 0, h1 _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · exact h2 y hy
  intro x hx
  unfold placeInTree
  split
  · rename_i o st
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨e.node, true, by simp⟩
  · obtain ⟨i, k, hk⟩ := List.mem_iff_getElem.mp hx
    have hz : (x, i) ∈ outs.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, ← hk]; exact List.getElem?_eq_getElem k
    exact (hfold outs.zipIdx _ []).2 (x, i) hz

/-- Where an outcome with path state `st`, at node `i`, of a step from path condition `before`
    went: a continuing outcome that is not infeasible (`infeasibleStatus`) is a path still to
    run, at its configuration with its path state without the step's obligations; an infeasible
    one is an ended path at `i` with that path state and the status `infeasibleStatus` gives; a
    stopped one is an ended path at `i` with that path state that stopped. -/
private def Placed (before : List (PCEntry)) (o : Out C) (st : PathState)
    (i : Nat) (s : DState C σ) : Prop :=
  match o with
  | .ok c' =>
    match infeasibleStatus before st with
    | none => ∃ y ∈ s.live, y.cfg = c' ∧ y.st = { st with segment := [] }
    | some status => ∃ en ∈ s.ended, en.node = i ∧ en.st = { st with segment := [] } ∧
        en.status = status
  | .stop r => ∃ en ∈ s.ended, en.node = i ∧ en.st = { st with segment := [] } ∧
      en.status = .stopped r

/-- Where an outcome went stays so in any state that keeps the paths. -/
private theorem Placed.kept {before : List (PCEntry)} {o : Out C}
    {st : PathState} {i : Nat} {s s' : DState C σ}
    (h : Placed before o st i s) (hk : Kept s s') : Placed before o st i s' := by
  cases o with
  | ok c' =>
    simp only [Placed] at h ⊢
    split at h
    · obtain ⟨y, hy, h1, h2⟩ := h
      obtain ⟨z, hz, hyz⟩ := hk.1 y hy
      exact ⟨z, hz, hyz.1 ▸ h1, hyz.2 ▸ h2⟩
    · obtain ⟨en, hen, h1⟩ := h
      exact ⟨en, hk.2 en hen, h1⟩
  | stop r =>
    obtain ⟨en, hen, h1⟩ := h
    exact ⟨en, hk.2 en hen, h1⟩

/-- `Placed.kept` for a step's target. -/
private theorem placed_kept_target (before : List (PCEntry))
    (t : Out C × PathState × Nat × Bool) (s s' : DState C σ)
    (h : Placed before t.1 t.2.1 t.2.2.1 s) (hk : Kept s s') :
    Placed before t.1 t.2.1 t.2.2.1 s' :=
  Placed.kept h hk

/-- Under the policy that never merges, placing one outcome keeps every path and puts the
    outcome where `Placed` says. -/
private theorem placeOutcome_ok {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ)
    (e : Entry C σ) (b : Nat)
    (joins : List Join) (o : Out C) (st : PathState) (i : Nat) (client : σ)
    (regions : List OpenRegion) (hs : s.WF) (hj : ∀ j ∈ joins, j.fork < s.waiting.size) :
    Kept s (placeOutcome R s e b joins o st i client regions) ∧
      (placeOutcome R s e b joins o st i client regions).WF ∧
      (placeOutcome R s e b joins o st i client regions).waiting.size = s.waiting.size ∧
      Placed e.st.pc o st i (placeOutcome R s e b joins o st i client regions) := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    cases hinf : infeasibleStatus e.st.pc st with
    | none =>
      simp only [Placed, hinf]
      obtain ⟨hk, ⟨y, hy, hey⟩, hw, hz⟩ := placeF_ok hpol _ s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } hs hj
      exact ⟨hk, hw, hz, y, hy, hey.1.symm, hey.2.symm⟩
    | some status =>
      simp only [Placed, hinf]
      obtain ⟨hk, hw, hz, hm⟩ := endPath_ok hpol hcol s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } status hs
      exact ⟨hk, hw, hz, _, hm, rfl, rfl, rfl⟩
  | stop r =>
    obtain ⟨hk, hw, hz, hm⟩ := endPath_ok hpol hcol s
      { e with st := { st with segment := [] }, node := i, joins, client, regions } (.stopped r) hs
    exact ⟨hk, hw, hz, _, hm, rfl, rfl, rfl⟩

/-- A right fold of steps that each keep the paths, the consistency of the fork tables and
    their size `N`, and each put their item where `E` says (kept by later steps), does all of
    that for every item. -/
private theorem foldr_kept {α : Type} {g : α → DState C σ → DState C σ}
    {E : α → DState C σ → Prop} {N : Nat}
    (hE : ∀ t s s', E t s → Kept s s' → E t s') :
    ∀ (T : List α),
    (∀ t ∈ T, ∀ s, s.WF → s.waiting.size = N →
      Kept s (g t s) ∧ (g t s).WF ∧ (g t s).waiting.size = N ∧ E t (g t s)) →
    ∀ s, s.WF → s.waiting.size = N →
    Kept s (T.foldr g s) ∧ (T.foldr g s).WF ∧ (T.foldr g s).waiting.size = N ∧
      ∀ t ∈ T, E t (T.foldr g s)
  | [], _, s, hs, hz => ⟨.refl s, hs, hz, by simp⟩
  | t :: T, hg, s, hs, hz => by
    obtain ⟨hk, hw, hz', hE'⟩ := foldr_kept hE T (fun t' ht' => hg t' (by simp [ht'])) s hs hz
    obtain ⟨hk2, hw2, hz2, hE2⟩ := hg t (by simp) _ hw hz'
    simp only [List.foldr_cons]
    refine ⟨hk.trans hk2, hw2, hz2, ?_⟩
    intro t' ht'
    simp only [List.mem_cons] at ht'
    rcases ht' with rfl | ht'
    · exact hE2
    · exact hE t' _ _ (hE' t' ht') hk2

/-- Under the policy that never merges, placing one target of a step keeps every path and puts
    the target's outcome where `Placed` says. -/
private theorem placeTarget_ok {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (t : Out C × PathState × Nat × Bool) (s : DState C σ), s.WF → s.waiting.size = N →
      Kept s (placeTarget R e b outs mkJoin rid t s) ∧
        (placeTarget R e b outs mkJoin rid t s).WF ∧
        (placeTarget R e b outs mkJoin rid t s).waiting.size = N ∧
        Placed e.st.pc t.1 t.2.1 t.2.2.1 (placeTarget R e b outs mkJoin rid t s) := by
  rintro ⟨o, st, i, side⟩ s hs hz
  have key : ∀ X client regions,
      Kept s (placeOutcome R { s with obls := X } e b (mkJoin side) o st i client regions) ∧
        (placeOutcome R { s with obls := X } e b (mkJoin side) o st i client regions).WF ∧
        (placeOutcome R { s with obls := X } e b (mkJoin side) o st i client
          regions).waiting.size = N ∧
        Placed e.st.pc o st i (placeOutcome R { s with obls := X } e b (mkJoin side) o st i client
          regions) := by
    intro X client regions
    obtain ⟨hk, hw, hz', hp⟩ := placeOutcome_ok hpol hcol { s with obls := X } e b
      (mkJoin side) o st i client regions hs (fun j h => hz ▸ hj side j h)
    exact ⟨hk, hw, hz'.trans hz, hp⟩
  unfold placeTarget
  dsimp only
  simp only [hcol, ↓reduceIte]
  split
  · exact key _ _ _
  · exact key _ _ _

/-! ## Placing paths changes neither the obligations nor the counter -/

/-- A placement that keeps the recorded obligations and the counter. -/
private def FrameOK (g : DState C σ → Entry C σ → DState C σ) : Prop :=
  ∀ s e, (g s e).obls = s.obls ∧ (g s e).next = s.next

/-- Folding a placement that keeps the obligations and the counter keeps them. -/
private theorem foldl_frame {g : DState C σ → Entry C σ → DState C σ} (hg : FrameOK g) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ),
      (ps.foldl g s).obls = s.obls ∧ (ps.foldl g s).next = s.next
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, s => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_frame hg ps (g s p)
    exact ⟨h1.trans (hg s p).1, h2.trans (hg s p).2⟩

/-- Under the policy that never merges, letting the paths waiting at a fork continue keeps the
    obligations and the counter, given that placing with fuel below `n` does. (A merge names
    values with fresh symbols, so it moves the counter.) -/
private theorem joinBranchesF_frame {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (n : Nat) (hplace : ∀ m < n, FrameOK (placeF R m)) (s : DState C σ) (f : Nat) :
    (joinBranchesF R n s f).obls = s.obls ∧ (joinBranchesF R n s f).next = s.next := by
  have hpush : FrameOK (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := p.joins.drop 1 } :: s.work }) := fun _ _ => ⟨rfl, rfl⟩
  rw [joinBranchesF]
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · match n with
    | 0 => exact foldl_frame hpush _ _
    | n + 1 =>
      have hp : FrameOK (fun s (p : Entry C σ) =>
          placeF R n s { p with joins := p.joins.drop 1 }) :=
        fun s p => hplace n (by omega) s _
      dsimp only
      split
      · split
        · split
          · exact foldl_frame hp _ _
          · simp only [hpol, MergePolicy.never, Bool.not_false, ↓reduceIte]
            exact foldl_frame hp _ _
        · exact foldl_frame hp _ _
      · exact foldl_frame hp _ _

/-- Under the policy that never merges, placing a path keeps the obligations and the counter. -/
private theorem placeF_frame {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never) :
    ∀ n, FrameOK (placeF R n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s e
  unfold placeF
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rename_i j js m hj
    have hjoin := joinBranchesF_frame (R := R) hpol (m + 1) (fun k hk => ih k hk)
    split
    · exact hjoin _ _
    · split
      · obtain ⟨h1, h2⟩ := hjoin { s with inBranches := s.inBranches.modify j.fork (· - 1) }
          j.fork
        obtain ⟨h3, h4⟩ := ih m (by omega) _ { e with joins := js }
        exact ⟨h3.trans h1, h4.trans h2⟩
      · exact ⟨rfl, rfl⟩

/-- Under the policy that never merges, ending a path keeps the obligations and the counter. -/
private theorem endPath_frame {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (s : DState C σ) (e : Entry C σ)
    (status : NodeStatus) :
    (endPath R s e status).obls = s.obls ∧ (endPath R s e status).next = s.next := by
  have h : ∀ (js : List Join) (m : Nat) (t : DState C σ),
      (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) t).obls = t.obls ∧
      (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) t).next =
        t.next := by
    intro js m
    induction js with
    | nil => intro t; exact ⟨rfl, rfl⟩
    | cons j js ih =>
      intro t
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih _
      obtain ⟨h3, h4⟩ := joinBranchesF_frame (R := R) hpol m (fun k _ => placeF_frame hpol k)
        { t with inBranches := t.inBranches.modify j.fork (· - 1) } j.fork
      exact ⟨h1.trans h3, h2.trans h4⟩
  unfold endPath
  exact h _ _ _

/-- Opening a join keeps the obligations and the counter. -/
private theorem openJoin_frame (sh : ProcBodyShape scfg C) (s : DState C σ) (e : Entry C σ)
    (outs : Outcomes C) :
    (openJoin sh s e outs).1.obls = s.obls ∧ (openJoin sh s e outs).1.next = s.next := by
  unfold openJoin
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- A fold that never lowers its accumulator and ends at least at each element's counter. -/
private theorem foldl_max_le (f : Nat → Out C × PathState → Nat)
    (hf : ∀ n x, n ≤ f n x ∧ x.2.next ≤ f n x) :
    ∀ (l : Outcomes C) (n0 : Nat), n0 ≤ l.foldl f n0 ∧ ∀ x ∈ l, x.2.next ≤ l.foldl f n0
  | [], _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: l, n0 => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_max_le f hf l (f n0 x)
    refine ⟨Nat.le_trans (hf n0 x).1 h1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Nat.le_trans (hf n0 y).2 h1
    · exact h2 y hy

/-- Putting every waiting path back on the worklist keeps the obligations and the counter. -/
private theorem releaseWaiting_frame (s : DState C σ) :
    (releaseWaiting s).obls = s.obls ∧ (releaseWaiting s).next = s.next := by
  unfold releaseWaiting
  exact foldl_frame (g := fun (s : DState C σ) (p : Entry C σ) =>
    { s with work := { p with joins := [] } :: s.work }) (fun _ _ => ⟨rfl, rfl⟩) _ _


/-- Under the policy that never merges, placing an outcome keeps the counter. -/
private theorem placeOutcome_next (R : Run scfg C σ)
    (hpol : R.pol = MergePolicy.never) (s : DState C σ) (e : Entry C σ) (b : Nat)
    (joins : List Join) (o : Out C) (st : PathState) (i : Nat) (client : σ)
    (regions : List OpenRegion) :
    (placeOutcome R s e b joins o st i client regions).next = s.next := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · exact (endPath_frame (R := R) hpol _ _ _).2
    · exact (placeF_frame (R := R) hpol _ _ _).2
  | stop r => exact (endPath_frame (R := R) hpol _ _ _).2

/-- Under the policy that never merges, placing a step's targets keeps the counter. -/
private theorem foldr_placeTarget_next (R : Run scfg C σ)
    (hpol : R.pol = MergePolicy.never) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ),
      (T.foldr (placeTarget R e b outs mkJoin rid) u).next = u.next
  | [], _ => rfl
  | t :: T, u => by
    simp only [List.foldr_cons]
    refine Eq.trans ?_ (foldr_placeTarget_next R hpol e b outs mkJoin rid T u)
    generalize T.foldr (placeTarget R e b outs mkJoin rid) u = v
    obtain ⟨o, st, i, side⟩ := t
    unfold placeTarget
    dsimp only
    split <;> (rw [placeOutcome_next R hpol]; split <;> rfl)

/-- Recording a step never lowers the counter and leaves it at or above each outcome's. -/
private theorem recordStep_next (R : Run scfg C σ) (s : DState C σ) (e : Entry C σ)
    (outs : Outcomes C) :
    s.next ≤ (recordStep R s e outs).next ∧
      ∀ x ∈ outs, x.2.next ≤ (recordStep R s e outs).next := by
  unfold recordStep
  exact foldl_max_le _ (fun n x => ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩) outs _

/-- Under the policy that never merges, after a step with outcomes `outs`, the counter is the one
    `recordStep` sets. -/
private theorem step_rest_next (R : Run scfg C σ)
    (hpol : R.pol = MergePolicy.never) (s : DState C σ) (e : Entry C σ) (b : Nat)
    (outs : Outcomes C) :
    (let rid := s.nextRegion
     let (s, mkJoin) := openJoin R.sh (recordStep R s e outs) e outs
     let (nodes, targets) := placeInTree s.nodes e outs
     targets.foldr (placeTarget R e b outs mkJoin rid) { s with nodes }).next =
      (recordStep R s e outs).next := by
  have h3 := (openJoin_frame R.sh (recordStep R s e outs) e outs).2
  generalize openJoin R.sh (recordStep R s e outs) e outs = oj at h3
  obtain ⟨s3, mkJoin⟩ := oj
  dsimp only at h3 ⊢
  generalize placeInTree s3.nodes e outs = pt
  obtain ⟨nodes, targets⟩ := pt
  exact (foldr_placeTarget_next R hpol e b outs mkJoin _ targets _).trans h3

/-- Under the policy that never merges, advancing a path never lowers the counter. -/
private theorem stepPath_next (R : Run scfg C σ)
    (hpol : R.pol = MergePolicy.never) (s : DState C σ) (e : Entry C σ) :
    s.next ≤ (stepPath R s e).next := by
  unfold stepPath
  split
  · exact Nat.le_of_eq (endPath_frame (R := R) hpol _ _ _).2.symm
  · split
    · exact Nat.le_of_eq (endPath_frame (R := R) hpol _ _ _).2.symm
    · rename_i b _
      dsimp only
      split
      · exact Nat.le_of_eq (endPath_frame (R := R) hpol _ _ _).2.symm
      · rw [step_rest_next R hpol s e b]; exact (recordStep_next R s e _).1

/-! ## Coverage -/

/-- A property `P` of a path's configuration and path state that each step keeps: from a
    configuration with `P` that has not ended, at any step budget and any symbol seed at or
    above the path state's counter, the step (from `stepInput`) has an outcome that continues
    with `P` (its path state without the step's obligations) or stops; or `B` holds there. -/
def StepClosed (sh : ProcBodyShape scfg C) (P B : C → PathState → Prop) : Prop :=
  ∀ c st, P c st → sh.ended c = none → ∀ fuel seed, st.next ≤ seed →
    B c st ∨ ∃ x ∈ sh.step fuel c scfg (stepInput sh c st seed),
      (∃ c', x.1 = .ok c' ∧ P c' { x.2 with segment := [] }) ∨ (∃ r, x.1 = .stop r)

/-- Why the ended path `en` is infeasible with label `l`, at a configuration `c` with `P`:
    `ProcBodyShape.ended` says so at `c`, or a step ended it (`infeasibleStatus`). -/
def InfeasibleWith (sh : ProcBodyShape scfg C) (P : C → PathState → Prop) (en : Ended σ)
    (l : String) : Prop :=
  ∃ c, P c en.st ∧
    (sh.ended c = some (.infeasible l) ∨
      ∃ before, infeasibleStatus before en.st = some (.infeasible l))

/-- If the ended path `en` finished, it finished at a configuration with `P` whose environment
    is `en.env`; if it is infeasible, it is `InfeasibleWith` `P`. -/
def EndsWith (sh : ProcBodyShape scfg C) (P : C → PathState → Prop) (en : Ended σ) : Prop :=
  (en.status = .finished →
    ∃ c, P c en.st ∧ en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∧
  ∀ l, en.status = .infeasible l → InfeasibleWith sh P en l

/-- The coverage invariant: a path with `P` whose counter is at most the explorer's is still to
    run, or an ended path is `EndsWith`, or `B` held at a configuration with `P`. -/
private def Witness (sh : ProcBodyShape scfg C) (P B : C → PathState → Prop) (s : DState C σ) :
    Prop :=
  (∃ y ∈ s.live, P y.cfg y.st ∧ y.st.next ≤ s.next) ∨ (∃ en ∈ s.ended, EndsWith sh P en) ∨
    ∃ c st, P c st ∧ B c st

/-- The coverage invariant holds in any state that keeps the paths and does not lower the
    counter. -/
private theorem Witness.kept {sh : ProcBodyShape scfg C} {P B : C → PathState → Prop}
    {s s' : DState C σ} (h : Witness sh P B s) (hk : Kept s s') (hn : s.next ≤ s'.next) :
    Witness sh P B s' := by
  rcases h with ⟨y, hy, hp, hy'⟩ | ⟨en, hen, hp⟩ | hb
  · obtain ⟨z, hz, hyz⟩ := hk.1 y hy
    exact Or.inl ⟨z, hz, hyz.1 ▸ hyz.2 ▸ hp, hyz.2 ▸ Nat.le_trans hy' hn⟩
  · exact Or.inr (Or.inl ⟨en, hk.2 en hen, hp⟩)
  · exact Or.inr (Or.inr hb)

/-- A path that stopped is `EndsWith` anything. -/
private theorem endsWith_stopped (sh : ProcBodyShape scfg C) (P : C → PathState → Prop)
    {en : Ended σ} {r : StopReason} (h : en.status = .stopped r) : EndsWith sh P en :=
  ⟨fun hf => (by rw [h] at hf; cases hf), fun _ hf => (by rw [h] at hf; cases hf)⟩

/-- An ended path that a step ended as infeasible (`infeasibleStatus`), with a path state that
    has `P` at some configuration, is `EndsWith` `P`. -/
theorem endsWith_infeasible {sh : ProcBodyShape scfg C} {P : C → PathState → Prop}
    {before : List (PCEntry)} {st : PathState} {status : NodeStatus}
    {en : Ended σ} {c : C} (hinf : infeasibleStatus before st = some status)
    (hst : en.st = { st with segment := [] }) (hs : en.status = status)
    (hp : P c { st with segment := [] }) : EndsWith sh P en := by
  have hinf' : infeasibleStatus before en.st = some en.status := by rw [hst, hs]; exact hinf
  refine ⟨fun hf => ?_, fun l hl => ⟨c, hst ▸ hp, Or.inr ⟨before, hl ▸ hinf'⟩⟩⟩
  obtain ⟨l, hl⟩ := infeasibleStatus_infeasible hinf'
  rw [hf] at hl; cases hl

/-- Under the policy that never merges, advancing a path keeps every other path; and if the path
    has a property `P` that each step keeps, the coverage invariant holds afterwards. -/
private theorem stepPath_ok {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {P B : C → PathState → Prop}
    (hcl : StepClosed R.sh P B) (s : DState C σ) (e : Entry C σ) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) :
    Kept s (stepPath R s e) ∧ (stepPath R s e).WF ∧
      (P e.cfg e.st → e.st.next ≤ s.next → Witness R.sh P B (stepPath R s e)) := by
  unfold stepPath
  split
  · rename_i status hend
    obtain ⟨hk, hw, _, hm⟩ := endPath_ok hpol hcol s e status hs
    refine ⟨hk, hw, fun hp _ => Or.inr (Or.inl ⟨_, hm, fun hf => ⟨e.cfg, hp, rfl, ?_⟩,
      fun l hl => ⟨e.cfg, hp, Or.inl ?_⟩⟩)⟩
    · have hst : status = .finished := hf
      exact hst ▸ hend
    · have hst : status = .infeasible l := hl
      exact hst ▸ hend
  · rename_i hend
    split
    · obtain ⟨hk, hw, _, hm⟩ := endPath_ok hpol hcol s e (.stopped .replayFuelExhausted) hs
      exact ⟨hk, hw, fun _ _ => Or.inr (Or.inl ⟨_, hm, endsWith_stopped _ _ rfl⟩)⟩
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · obtain ⟨hk, hw, _, hm⟩ :=
          endPath_ok hpol hcol s e (.stopped (.interrupted "a step had no outcome")) hs
        exact ⟨hk, hw, fun _ _ => Or.inr (Or.inl ⟨_, hm, endsWith_stopped _ _ rfl⟩)⟩
      have hw2 : (recordStep R s e outs).WF := hs
      have hk2 : Kept s (recordStep R s e outs) := Kept.refl s
      have he2 : ∀ j ∈ e.joins, j.fork < (recordStep R s e outs).waiting.size := he
      obtain ⟨hk3, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he2
      have hf3 := (openJoin_frame R.sh (recordStep R s e outs) e outs).2
      have hN := (recordStep_next R s e outs).2
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hk3 hw3 hj3 hf3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hk3 hw3 hj3 hf3 ⊢
      generalize hpt : placeInTree s3.nodes e outs = pt
      obtain ⟨nodes, targets⟩ := pt
      dsimp only
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      have hk4 : Kept s3 { s3 with nodes } := Kept.refl s3
      obtain ⟨hk5, hw5, _, hp5⟩ := foldr_kept (E := fun t s => Placed e.st.pc t.1 t.2.1 t.2.2.1 s)
        (N := s3.waiting.size) (placed_kept_target e.st.pc) targets
        (fun t _ =>
          placeTarget_ok hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 t)
        _ hw4 rfl
      refine ⟨hk2.trans (hk3.trans (hk4.trans hk5)), hw5, fun hp hle => ?_⟩
      rcases hcl e.cfg e.st hp hend (b + 1) s.next hle with hb | ⟨x, hx, hok⟩
      · exact Or.inr (Or.inr ⟨_, _, hp, hb⟩)
      · have hxn : x.2.next ≤ (targets.foldr (placeTarget R e b outs mkJoin s.nextRegion)
            { s3 with nodes }).next := by
          rw [foldr_placeTarget_next R hpol]
          show x.2.next ≤ s3.next
          rw [hf3]; exact hN x (houts ▸ hx)
        rw [houts] at hx
        obtain ⟨i, side, hi⟩ := placeInTree_targets s3.nodes e outs x hx
        rw [hpt] at hi
        have hpl := hp5 _ hi
        rcases hok with ⟨c', hc', hpc⟩ | ⟨r, hr⟩
        · simp only [Placed, hc'] at hpl
          split at hpl
          · obtain ⟨y, hy, hyc, hys⟩ := hpl
            exact Or.inl ⟨y, hy, hyc ▸ hys ▸ hpc, by rw [hys]; exact hxn⟩
          · rename_i status hinf
            obtain ⟨en, hen, _, hens, hst⟩ := hpl
            exact Or.inr (Or.inl ⟨en, hen, endsWith_infeasible hinf hens hst hpc⟩)
        · simp only [Placed, hr] at hpl
          obtain ⟨en, hen, -, -, hens⟩ := hpl
          exact Or.inr (Or.inl ⟨en, hen, endsWith_stopped _ _ hens⟩)

/-! ## The run -/

/-- Recording the paths still to run when the run stops early keeps every ended path and records
    each of them, with the status `ProcBodyShape.ended` gives, else `status`. -/
private theorem markUnfinished_ended (sh : ProcBodyShape scfg C) (s : DState C σ)
    (status : NodeStatus) :
    (∀ x ∈ s.ended, x ∈ (markUnfinished sh s status).ended) ∧
      ∀ y ∈ s.live,
        Ended.ofEntry sh y ((sh.ended y.cfg).getD status) ∈ (markUnfinished sh s status).ended := by
  have h : ∀ (l : List (Entry C σ)) (t : DState C σ),
      let r := l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := s.ended.push (Ended.ofEntry sh e status) }) t
      (∀ x ∈ t.ended, x ∈ r.ended) ∧
        ∀ y ∈ l, Ended.ofEntry sh y ((sh.ended y.cfg).getD status) ∈ r.ended := by
    intro l
    induction l with
    | nil => intro t; simp
    | cons y l ih =>
      intro t
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih _
      refine ⟨fun x hx => h1 x (Array.mem_push.2 (Or.inl hx)), fun z hz => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h1 _ (Array.mem_push.2 (Or.inr rfl))
      · exact h2 z hz
  exact h (s.work ++ s.waiting.toList.flatten) s

/-- A default other than `t` gives `t` only from `some t`. -/
private theorem getD_of_ne {o : Option NodeStatus} {d t : NodeStatus}
    (hd : d ≠ t) (h : o.getD d = t) : o = some t := by
  cases o with
  | none => exact absurd h hd
  | some x => simpa using h

/-- Recording the paths still to run when the run stops early keeps the coverage invariant as
    an ended path, for a default status that is neither `finished` nor `infeasible`. -/
private theorem markUnfinished_witness {sh : ProcBodyShape scfg C} {P B : C → PathState → Prop}
    {s : DState C σ} {status : NodeStatus} (hd : status ≠ .finished)
    (hdi : ∀ l, status ≠ .infeasible l) (h : Witness sh P B s) :
    (∃ en ∈ (markUnfinished sh s status).ended, EndsWith sh P en) ∨ ∃ c st, P c st ∧ B c st := by
  obtain ⟨h1, h2⟩ := markUnfinished_ended sh s status
  rcases h with ⟨y, hy, hp, _⟩ | ⟨en, hen, hp⟩ | hb
  · exact Or.inl ⟨_, h2 y hy, fun hf => ⟨y.cfg, hp, rfl, getD_of_ne hd hf⟩,
      fun l hl => ⟨y.cfg, hp, Or.inl (getD_of_ne (hdi l) hl)⟩⟩
  · exact Or.inl ⟨en, h1 en hen, hp⟩
  · exact Or.inr hb

/-- Putting every waiting path back on the worklist keeps every path and the consistency of the
    fork tables. -/
private theorem releaseWaiting_ok (s : DState C σ) (hs : s.WF) :
    Kept s (releaseWaiting s) ∧ (releaseWaiting s).WF := by
  have hnil : ∀ l : List (List (Entry C σ)),
      (l.map fun _ => ([] : List (Entry C σ))).flatten = [] := by
    intro l; induction l <;> simp_all
  let b0 : DState C σ := { s with waiting := s.waiting.map (fun _ => []), waitingCount := 0 }
  have hlive0 : b0.live = s.work := by simp [b0, DState.live, hnil]
  have hw0 : b0.WF := by
    refine ⟨by simp [b0, hs.1], fun x hx j hj => ?_⟩
    rw [hlive0] at hx
    have := hs.2 x (by simp [DState.live, hx]) j hj
    simpa [b0] using this
  have hg : PlaceOK (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := [] } :: s.work }) := by
    intro t p ht _
    obtain ⟨hk, y, hy, hpy⟩ := kept_push_work t { p with joins := [] }
    exact ⟨hk, ⟨y, hy, hpy⟩, wf_push_work ht (by simp), rfl⟩
  obtain ⟨hk, hps, hw, _⟩ := foldl_kept (g := fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := [] } :: s.work }) s.waiting.toList.flatten b0
    (fun t p h _ hj => hg t p h hj) hw0
    (fun p hp j hj => by
      have := hs.2 p (by simp only [DState.live, List.mem_append]; exact Or.inr hp) j hj
      simpa [b0] using this)
  unfold releaseWaiting
  refine ⟨⟨fun x hx => ?_, fun x hx => hk.2 x hx⟩, hw⟩
  simp only [DState.live, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hk.1 x (hlive0 ▸ hx)
  · exact hps x hx

/-- Under the policy that never merges, the explorer's loop keeps the coverage invariant to its
    end: some ended path is `EndsWith`, or `B` held at a configuration with `P`. -/
private theorem go_covers {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {P B : C → PathState → Prop}
    (hcl : StepClosed R.sh P B) (finish : DState C σ → Explored σ)
    (hfin : ∀ s, (finish s).ended = s.ended) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → Witness R.sh P B s →
      (∃ en ∈ (exploreWith.go R.sh R finish fuel s).ended, EndsWith R.sh P en) ∨
        ∃ c st, P c st ∧ B c st := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hw
    simp only [exploreWith.go, hfin, hcol]
    exact markUnfinished_witness (by simp) (by simp) hw
  | succ fuel ih =>
    intro s hs hw
    simp only [exploreWith.go, hcol]
    split
    · rw [hfin]; exact markUnfinished_witness (by simp) (by simp) hw
    · split
      · rename_i hwork
        split
        · rename_i hnone
          rw [hfin]
          rcases hw with ⟨y, hy, _⟩ | h | h
          · simp only [DState.live, hwork, List.nil_append, noneWaiting,
              List.isEmpty_iff] at hy hnone
            simp [hnone] at hy
          · exact Or.inl h
          · exact Or.inr h
        · obtain ⟨hk, hw'⟩ := releaseWaiting_ok s hs
          exact ih _ hw' (hw.kept hk (Nat.le_of_eq (releaseWaiting_frame s).2.symm))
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
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        obtain ⟨hk, hw1, hpw⟩ := stepPath_ok hpol hcol hcl s0 e hs0 he
        have hn1 := stepPath_next R hpol s0 e
        apply ih _ hw1
        rcases hw with ⟨y, hy, hp, hy'⟩ | ⟨en, hen, hp⟩ | hb
        · rcases hmem y hy with rfl | hy
          · exact hpw hp hy'
          · exact Witness.kept (Or.inl ⟨y, hy, hp, hy'⟩) hk hn1
        · exact Witness.kept (s := s0) (Or.inr (Or.inl ⟨en, hen, hp⟩)) hk hn1
        · exact Or.inr (Or.inr hb)

/-- **Coverage under `per-path`.** A property `P` that steps keep reaches a finished path: some
    ended path finished at a configuration `c` with `P`, and its environment is `c`'s; or some
    ended path is infeasible, at a configuration with `P` (`InfeasibleWith`); or `B`
    held at a configuration with `P`. For a run that never merges, given:
    * the start has no open joins (`hj`);
    * every step at a fresh seed keeps `P` on some outcome or has an outcome that stops, unless
      `B` holds (`hcl`, `StepClosed`);
    * the start has `P` (`hstart`);
    * every ended path finished or is infeasible (`hfin`).

    The case where `B` holds says something about the run only if `P` ties a configuration to it;
    `exploreWith_covers_obls_model` states the model's case over the run's tree instead. The
    module doc draws the argument. -/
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
  have h := go_covers (R := { sh, cl, pol := .never, proc }) rfl rfl hcl
    (fun s => { result := done s, ended := s.ended, obls := s.obls, next := s.next })
    (fun _ => rfl) maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    (Or.inl ⟨{ start with node := 0 }, by simp [DState.live], hstart, Nat.le_refl _⟩)
  rcases h with ⟨en, hen, hp⟩ | hb
  · rcases hfin en hen with hf | ⟨l, hl⟩
    · exact Or.inl ⟨en, hen, hp.1 hf⟩
    · exact Or.inr (Or.inl ⟨en, hen, l, hl, hp.2 l hl⟩)
  · exact Or.inr (Or.inr hb)

/-! ## How a step changes the path condition

Every step only adds entries at the front of the path condition (`StepExt`); a step with more
than one outcome is a fork, one of whose outcomes has a newest entry that holds under any model
that respects `negate` (`StepForks`); a step that runs no `assume`, from a path state a model
satisfies, has an outcome the model satisfies (`StepTotal`); and an `assume` adds only its own
entry (`StepAssumeAdds`). -/

/-- Every outcome of every step adds entries only at the front of the step's path condition. -/
def StepExt (sh : ProcBodyShape scfg C) : Prop :=
  ∀ fuel c st, ∀ x ∈ sh.step fuel c scfg st, ∃ new, x.2.pc = new ++ st.pc

/-- Every step has at most one outcome, or an outcome whose newest path-condition entry, if any,
    holds under `holds`. -/
def StepForks (sh : ProcBodyShape scfg C) (holds : Expression.Expr → Prop) : Prop :=
  ∀ fuel c st, (sh.step fuel c scfg st).length ≤ 1 ∨
    ∃ x ∈ sh.step fuel c scfg st, ∀ p, x.2.pc.head? = some p → holds p.2.1

/-- Whether a command is an `assume`. -/
def isAssumeCmd : Command → Bool
  | .cmd (.assume ..) => true
  | _ => false

/-- Whether the step at a structured configuration runs an `assume`. -/
def stmtAtAssume {scfg : ExploreCfg} (c : StmtConfig scfg) : Bool :=
  letI := symLang scfg
  match deepest c with
  | .stmt (.cmd cmd) _ => isAssumeCmd cmd
  | _ => false

/-- Whether the step at a CFG configuration runs an `assume`. -/
def blockAtAssume {scfg : ExploreCfg} (c : BlockConfig scfg) : Bool :=
  letI := symLang scfg
  match c with
  | .inBlock _ _ (cmd :: _) _ _ => isAssumeCmd cmd
  | _ => false

/-- The entry an `assume` command adds to the path condition of a path with path state `st`, in
    environment `env`, under configuration `cfg`: its label, its condition evaluated (`symEval`)
    over the path's named values (`Memo.rewrite`), and its metadata; `none` for any other command
    or a condition that does not evaluate. -/
def cmdAssumeEntry (cfg : ExploreCfg) (env : @IEnv Expression (symLang cfg)) (st : PathState)
    (cmd : Command) : Option (PCEntry) :=
  letI := symLang cfg
  match cmd with
  | .cmd (.assume l e md) =>
    (symEval cfg env.factory env.store.get e).map fun v => (l, st.memo.rewrite v, md)
  | _ => none

/-- The entry the step at a structured configuration adds if it runs an `assume`
    (`cmdAssumeEntry`). -/
def stmtAssumeEntry {scfg : ExploreCfg} (c : StmtConfig scfg) (st : PathState) :
    Option (PCEntry) :=
  letI := symLang scfg
  match deepest c with
  | .stmt (.cmd cmd) env => cmdAssumeEntry scfg env st cmd
  | _ => none

/-- The entry the step at a CFG configuration adds if it runs an `assume` (`cmdAssumeEntry`). -/
def blockAssumeEntry {scfg : ExploreCfg} (c : BlockConfig scfg) (st : PathState) :
    Option (PCEntry) :=
  letI := symLang scfg
  match c with
  | .inBlock _ _ (cmd :: _) _ ρ => cmdAssumeEntry scfg ρ st cmd
  | _ => none

/-- A step at a configuration without `A`, from a path state whose path condition holds under
    `holds`, has no outcome or an outcome whose path condition holds. -/
def StepTotal (sh : ProcBodyShape scfg C) (holds : Expression.Expr → Prop) (A : C → Prop) :
    Prop :=
  ∀ fuel c st seed, ¬ A c → PCHolds holds st →
    sh.step fuel c scfg (stepInput sh c st seed) = [] ∨
      ∃ x ∈ sh.step fuel c scfg (stepInput sh c st seed), PCHolds holds x.2

/-- A step at a configuration with `A` keeps the path condition, or adds exactly the entry `E`
    gives for it. -/
def StepAssumeAdds (sh : ProcBodyShape scfg C) (A : C → Prop)
    (E : C → PathState → Option (PCEntry)) : Prop :=
  ∀ fuel c st seed, A c → ∀ x ∈ sh.step fuel c scfg (stepInput sh c st seed),
    x.2.pc = st.pc ∨ ∃ en, E c st = some en ∧ x.2.pc = en :: st.pc

section Shape

variable {holds : Expression.Expr → Prop}

/-- Every outcome adds path-condition entries only at the front. -/
private def Ext {α : Type} (x : ForkM α) : Prop :=
  ∀ cfg st, ∀ o ∈ x cfg st, ∃ new, o.2.pc = new ++ st.pc

/-- Exactly one outcome. -/
private def One {α : Type} (x : ForkM α) : Prop :=
  ∀ cfg st, (x cfg st).length = 1

/-- One outcome, with the path state unchanged. -/
private def Keep {α : Type} (x : ForkM α) : Prop :=
  ∀ cfg st, ∃ o, x cfg st = [o] ∧ o.2 = st

/-- One outcome, or an outcome whose newest path-condition entry, if any, holds. -/
private def Forks {α : Type} (holds : Expression.Expr → Prop) (x : ForkM α) : Prop :=
  ∀ cfg st, (x cfg st).length = 1 ∨ ∃ o ∈ x cfg st, ∀ p, o.2.pc.head? = some p → holds p.2.1

/-- An outcome that keeps the path condition adds no entry. -/
private theorem ext_of_pc {α : Type} {x : ForkM α}
    (h : ∀ cfg st, ∀ o ∈ x cfg st, o.2.pc = st.pc) : Ext x :=
  fun cfg st o ho => ⟨[], by rw [h cfg st o ho]; rfl⟩

/-- `pure` adds no entry. -/
private theorem ext_pure {α : Type} (a : α) : Ext (pure a : ForkM α) :=
  ext_of_pc fun _ _ o ho => by simp only [pure, List.mem_singleton] at ho; subst ho; rfl

/-- `throw` adds no entry. -/
private theorem ext_throw {α : Type} (r : StopReason) : Ext (throw r : ForkM α) :=
  ext_of_pc fun _ _ o ho => by simp only [throw, List.mem_singleton] at ho; subst ho; rfl

/-- Binding computations that add entries only at the front adds entries only at the front. -/
private theorem ext_bind {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : Ext x)
    (hf : ∀ a, Ext (f a)) : Ext (x >>= f) := by
  intro cfg st o ho
  obtain ⟨⟨o1, st1⟩, h1, h2⟩ := List.mem_flatMap.1 ho
  obtain ⟨n1, hn1⟩ := hx cfg st _ h1
  cases o1 with
  | ok a =>
    obtain ⟨n2, hn2⟩ := hf a cfg st1 o h2
    exact ⟨n2 ++ n1, by rw [hn2, List.append_assoc]; exact congrArg _ hn1⟩
  | stop r =>
    simp only [List.mem_singleton] at h2; subst h2
    exact ⟨n1, hn1⟩

/-- `branch` adds at most its guard or the guard's negation. -/
private theorem ext_branch (c : ExploreCfg) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (g : Expression.Expr) :
    Ext (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g) := by
  intro cfg st o ho
  rcases (forkBranch_outcomes c F σ g cfg st).1 o ho with
    ⟨l, he⟩ | ⟨_, he⟩ | ⟨l, he⟩ | ⟨_, he⟩ <;> subst he
  · exact ⟨[_], rfl⟩
  · exact ⟨[], rfl⟩
  · exact ⟨[_], rfl⟩
  · exact ⟨[], rfl⟩

/-- `choose` keeps the path condition. -/
private theorem ext_choose (c : ExploreCfg) (name : String) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    Ext (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty) :=
  ext_of_pc fun cfg st o ho => by
    have he : @InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty cfg
        st =
        match ty.toMonoType? with
        | some mty => [(.ok (mkSym cfg.pre st.next mty name),
            { st with next := st.next + 1,
                      choices := .sym (mkSym cfg.pre st.next mty name) :: st.choices })]
        | none => [(.stop .illTypedValue, st)] := rfl
    rw [he] at ho
    split at ho <;> (simp only [List.mem_singleton] at ho; subst ho; rfl)

/-- Emitting an event adds at most an `assume`'s condition. -/
private theorem ext_emit (c : ExploreCfg) (name : String) (ev : @IEvent Expression (symLang c)) :
    Ext (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev) := by
  have hEval : ∀ arg, Ext (evalCond arg) := fun arg => ext_of_pc fun cfg st o ho => by
    unfold evalCond at ho; split at ho <;> (simp only [List.mem_singleton] at ho; subst ho; rfl)
  have hRec : ∀ k arg cnd, Ext (record k arg cnd) := fun k arg cnd =>
    ext_of_pc fun cfg st o ho => by
      simp only [record, List.mem_singleton] at ho; subst ho; rfl
  have hAss : ∀ l cnd md, Ext (assumeCond l cnd md) := fun l cnd md => fun cfg st o ho => by
    unfold assumeCond at ho; simp only at ho
    split at ho <;> (simp only [List.mem_singleton] at ho; subst ho)
    · exact ⟨[], rfl⟩
    · exact ⟨[_], rfl⟩
  cases ev with
  | assume arg => exact ext_bind (hEval arg) fun cnd => hAss _ cnd _
  | assert arg => exact ext_bind (hEval arg) fun cnd => hRec _ arg cnd
  | cover arg => exact ext_bind (hEval arg) fun cnd => hRec _ arg cnd

/-- Running computations that add entries only at the front in sequence (`forM`) does too. -/
private theorem ext_forM {α : Type} (f : α → ForkM PUnit) (hf : ∀ a, Ext (f a)) :
    ∀ l : List α, Ext (l.forM f)
  | [] => ext_pure _
  | a :: as => ext_bind (hf a) fun _ => ext_forM f hf as

/-- Naming an assigned value keeps the path condition. -/
private theorem ext_nameValue (x : CoreIdent) (v : Expression.Expr) : Ext (nameValue x v) :=
  ext_of_pc fun cfg st o ho => by
    unfold nameValue at ho
    repeat' split at ho
    all_goals (simp only [List.mem_singleton] at ho; subst ho; rfl)

/-- A command step adds entries only at the front of the path condition. -/
private theorem ext_symStepCmd (c : ExploreCfg) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (cmd : Command) : Ext (symStepCmd c fuel env cmd) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ _ => exact ext_throw _
  | cmd base =>
    show Ext (stepBase c fuel env base >>= fun store => pure _)
    refine ext_bind ?_ fun _ => ext_pure _
    letI := forkEffects c (havocName base)
    unfold stepBase
    refine ext_bind ?_ fun store => ?_
    case refine_2 =>
      dsimp only
      repeat' (first
        | exact ext_pure _
        | refine ext_bind (ext_nameValue _ _) fun _ => ?_
        | (split <;> try dsimp only))
    unfold stepBaseCmdStore
    dsimp only [InterpMeter.evalE_unmetered]
    repeat' (first
      | exact ext_pure _
      | exact ext_throw _
      | refine ext_bind (ext_choose c _ _ _ _) fun _ => ?_
      | refine ext_bind (ext_forM _ (ext_emit c _) _) fun _ => ?_
      | refine ext_bind ?_ fun _ => ?_
      | (split <;> try dsimp only))

/-- Guard resolution adds at most the guard or its negation. -/
private theorem ext_resolveGuard (c : ExploreCfg) (fuel : Nat) (env : @IEnv Expression (symLang c))
    (g : ExprOrNondet Expression) :
    Ext (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g) := by
  cases g with
  | det e =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    repeat' (first
      | exact ext_pure _
      | exact ext_throw _
      | exact ext_branch c _ _ _
      | contradiction
      | split)
  | nondet =>
    unfold resolveGuard
    refine ext_bind (ext_choose c _ _ _ _) fun v => ?_
    repeat' (first
      | exact ext_pure _
      | exact ext_throw _
      | split)

/-- A structured step adds entries only at the front of the path condition. -/
private theorem ext_stepInterp (c : ExploreCfg) (fuel : Nat)
    (k : @IConfig Expression (symLang c) Command) :
    Ext (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
      (symStepCmd c) fuel k) := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd => exact ext_symStepCmd c fuel env cmd
    | block => exact ext_pure _
    | ite g t e md => exact ext_bind (ext_resolveGuard c fuel env g) fun _ => ext_pure _
    | loop g m i b md => exact ext_bind (ext_resolveGuard c fuel env g) fun _ => ext_pure _
    | exit => exact ext_pure _
  | stmts ss env =>
    match ss with
    | [] => exact ext_pure _
    | [_] => exact ext_pure _
    | _ :: _ :: _ => exact ext_pure _
  | terminal => exact ext_pure _
  | exiting => exact ext_pure _
  | seq inner rest ih =>
    cases inner with
    | terminal => exact ext_pure _
    | exiting => exact ext_pure _
    | _ => exact ext_bind ih fun _ => ext_pure _
  | seqs inner k ih =>
    cases inner with
    | terminal => cases k <;> exact ext_pure _
    | exiting => cases k <;> exact ext_pure _
    | _ => exact ext_bind ih fun i => by cases i <;> exact ext_pure _
  | block label frame inner ih =>
    cases inner with
    | terminal => exact ext_pure _
    | exiting l env =>
      show Ext (if label = some l then pure _ else pure _)
      by_cases h : label = some l <;> simp only [h, ↓reduceIte] <;> exact ext_pure _
    | _ => exact ext_bind ih fun _ => ext_pure _

/-- A CFG step adds entries only at the front of the path condition. -/
private theorem ext_stepInterpCFG (c : ExploreCfg) (fuel : Nat)
    (k : @ICFGConfig String Command Expression (symLang c)) :
    Ext (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
      (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) := by
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    repeat' (first
      | exact ext_pure _
      | exact ext_throw _
      | split)
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      exact ext_bind (ext_bind (ext_symStepCmd c fuel _ cmd) fun _ => ext_pure _)
        fun _ => ext_pure _
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        repeat' (first
          | exact ext_pure _
          | exact ext_throw _
          | exact ext_bind (ext_branch c _ _ _) fun _ => ext_pure _
          | split)
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine ext_bind (ext_choose c _ _ _ _) fun _ => ?_
        repeat' (first
          | exact ext_pure _
          | exact ext_throw _
          | exact ext_bind (ext_branch c _ _ _) fun _ => ext_pure _
          | split)
      | finish md => exact ext_pure _
  | terminal ρ => exact ext_pure _

/-- `pure` keeps the path state. -/
private theorem keep_pure {α : Type} (a : α) : Keep (pure a : ForkM α) :=
  fun _ _ => ⟨_, rfl, rfl⟩

/-- `throw` keeps the path state. -/
private theorem keep_throw {α : Type} (r : StopReason) : Keep (throw r : ForkM α) :=
  fun _ _ => ⟨_, rfl, rfl⟩

/-- A computation that keeps the path state has one outcome. -/
private theorem one_of_keep {α : Type} {x : ForkM α} (h : Keep x) : One x := fun cfg st => by
  obtain ⟨o, he, -⟩ := h cfg st; rw [he]; rfl

/-- Binding computations with one outcome each has one outcome. -/
private theorem one_bind {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : One x)
    (hf : ∀ a, One (f a)) : One (x >>= f) := by
  intro cfg st
  have h := hx cfg st
  show ((x cfg st).flatMap _).length = 1
  match hxe : x cfg st, h with
  | [(o, st')], _ =>
    cases o with
    | ok a => simpa using hf a cfg st'
    | stop r => rfl

/-- A computation given as one outcome has one outcome. -/
private theorem one_single {α : Type} {x : ForkM α} (h : ∀ cfg st, ∃ o, x cfg st = [o]) :
    One x := fun cfg st => by obtain ⟨o, he⟩ := h cfg st; rw [he]; rfl

/-- `choose` has one outcome. -/
private theorem one_choose (c : ExploreCfg) (name : String) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    One (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty) :=
  one_single fun cfg st => by
    show ∃ o, (match ty.toMonoType? with
        | some mty => [((Out.ok (mkSym cfg.pre st.next mty name) : Out Expression.Expr),
            { st with next := st.next + 1,
                      choices := .sym (mkSym cfg.pre st.next mty name) :: st.choices })]
        | none => [(.stop .illTypedValue, st)]) = [o]
    split <;> exact ⟨_, rfl⟩

/-- Emitting an event has one outcome. -/
private theorem one_emit (c : ExploreCfg) (name : String) (ev : @IEvent Expression (symLang c)) :
    One (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev) := by
  have hEval : ∀ arg, One (evalCond arg) := fun arg =>
    one_single fun cfg st => by unfold evalCond; split <;> exact ⟨_, rfl⟩
  have hRec : ∀ k arg cnd, One (record k arg cnd) := fun k arg cnd =>
    one_single fun cfg st => ⟨_, rfl⟩
  have hAss : ∀ l cnd md, One (assumeCond l cnd md) := fun l cnd md =>
    one_single fun cfg st => by unfold assumeCond; simp only; split <;> exact ⟨_, rfl⟩
  cases ev with
  | assume arg => exact one_bind (hEval arg) fun cnd => hAss _ cnd _
  | assert arg => exact one_bind (hEval arg) fun cnd => hRec _ arg cnd
  | cover arg => exact one_bind (hEval arg) fun cnd => hRec _ arg cnd

/-- Running computations with one outcome each in sequence (`forM`) has one outcome. -/
private theorem one_forM {α : Type} (f : α → ForkM PUnit) (hf : ∀ a, One (f a)) :
    ∀ l : List α, One (l.forM f)
  | [] => one_of_keep (keep_pure _)
  | a :: as => one_bind (hf a) fun _ => one_forM f hf as

/-- Naming an assigned value has one outcome. -/
private theorem one_nameValue (x : CoreIdent) (v : Expression.Expr) : One (nameValue x v) :=
  one_single fun cfg st => by
    unfold nameValue
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-- A command step has one outcome. -/
private theorem one_symStepCmd (c : ExploreCfg) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (cmd : Command) : One (symStepCmd c fuel env cmd) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ _ => exact one_of_keep (keep_throw _)
  | cmd base =>
    show One (stepBase c fuel env base >>= fun store => pure _)
    refine one_bind ?_ fun _ => one_of_keep (keep_pure _)
    letI := forkEffects c (havocName base)
    unfold stepBase
    refine one_bind ?_ fun store => ?_
    case refine_2 =>
      dsimp only
      repeat' (first
        | exact one_of_keep (keep_pure _)
        | refine one_bind (one_nameValue _ _) fun _ => ?_
        | (split <;> try dsimp only))
    unfold stepBaseCmdStore
    dsimp only [InterpMeter.evalE_unmetered]
    repeat' (first
      | exact one_of_keep (keep_pure _)
      | exact one_of_keep (keep_throw _)
      | refine one_bind (one_choose c _ _ _ _) fun _ => ?_
      | refine one_bind (one_forM _ (one_emit c _) _) fun _ => ?_
      | refine one_bind ?_ fun _ => ?_
      | (split <;> try dsimp only))

/-- A computation with one outcome `Forks`. -/
private theorem forks_of_one {α : Type} {x : ForkM α} (h : One x) : Forks holds x :=
  fun cfg st => Or.inl (h cfg st)

/-- One outcome followed by a computation that `Forks` `Forks`. -/
private theorem forks_bind_one {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : One x)
    (hf : ∀ a, Forks holds (f a)) : Forks holds (x >>= f) := by
  intro cfg st
  have h := hx cfg st
  show ((x cfg st).flatMap _).length = 1 ∨ ∃ o ∈ (x cfg st).flatMap _, _
  match hxe : x cfg st, h with
  | [(o, st')], _ =>
    cases o with
    | ok a => simpa using hf a cfg st'
    | stop r => exact Or.inl rfl

/-- A computation that `Forks`, followed by one that keeps the path state, `Forks`. -/
private theorem forks_bind_keep {α β : Type} {x : ForkM α} {f : α → ForkM β}
    (hx : Forks holds x) (hf : ∀ a, Keep (f a)) : Forks holds (x >>= f) := by
  intro cfg st
  rcases hx cfg st with h | ⟨⟨o, s⟩, ho, hh⟩
  · refine Or.inl ?_
    show ((x cfg st).flatMap _).length = 1
    match hxe : x cfg st, h with
    | [(o, s)], _ =>
      cases o with
      | ok a => obtain ⟨o', he, -⟩ := hf a cfg s; simp [he]
      | stop r => rfl
  · refine Or.inr ?_
    cases o with
    | ok a =>
      obtain ⟨o', he, hs⟩ := hf a cfg s
      exact ⟨o', List.mem_flatMap.2 ⟨(.ok a, s), ho, by
        show o' ∈ f a cfg s; rw [he]; exact List.mem_singleton_self _⟩, hs ▸ hh⟩
    | stop r => exact ⟨(.stop r, s), List.mem_flatMap.2 ⟨(.stop r, s), ho, by simp⟩, hh⟩

/-- `branch` has one outcome, or forks into its guard and its negation, one of which holds
    under a model that respects `negate`. -/
private theorem forks_branch (c : ExploreCfg) (hn : NegSound holds)
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (g : Expression.Expr) :
    Forks holds (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g) := by
  intro cfg st
  show (forkBranch c F σ g cfg st).length = 1 ∨ ∃ o ∈ forkBranch c F σ g cfg st, _
  rw [forkBranch_eq]
  simp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · refine Or.inr ?_
      by_cases hg : holds (st.memo.rewrite g)
      · exact ⟨_, List.mem_cons_self .., fun p hp => by
          simp only [List.head?_cons, Option.some.injEq] at hp; subst hp; exact hg⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun p hp => by
          simp only [List.head?_cons, Option.some.injEq] at hp; subst hp
          exact (hn _).2 hg⟩

/-- Guard resolution `Forks`. -/
private theorem forks_resolveGuard (c : ExploreCfg) (hn : NegSound holds) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression) :
    Forks holds
      (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g) := by
  cases g with
  | det e =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    repeat' (first
      | exact forks_of_one (one_of_keep (keep_pure _))
      | exact forks_of_one (one_of_keep (keep_throw _))
      | exact forks_branch c hn _ _ _
      | contradiction
      | split)
  | nondet =>
    unfold resolveGuard
    refine forks_bind_one (one_choose c _ _ _ _) fun v => ?_
    repeat' (first
      | exact forks_of_one (one_of_keep (keep_pure _))
      | exact forks_of_one (one_of_keep (keep_throw _))
      | split)

/-- A structured step `Forks`. -/
private theorem forks_stepInterp (c : ExploreCfg) (hn : NegSound holds) (fuel : Nat)
    (k : @IConfig Expression (symLang c) Command) :
    Forks holds (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
      (symStepCmd c) fuel k) := by
  have kp : ∀ {α : Type} (a : α), Forks holds (pure a : ForkM α) :=
    fun a => forks_of_one (one_of_keep (keep_pure a))
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd => exact forks_of_one (one_symStepCmd c fuel env cmd)
    | block => exact kp _
    | ite g t e md =>
      exact forks_bind_keep (forks_resolveGuard c hn fuel env g) fun _ => keep_pure _
    | loop g m i b md =>
      exact forks_bind_keep (forks_resolveGuard c hn fuel env g) fun _ => keep_pure _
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
    | _ => exact forks_bind_keep ih fun _ => keep_pure _
  | seqs inner k ih =>
    cases inner with
    | terminal => cases k <;> exact kp _
    | exiting => cases k <;> exact kp _
    | _ => exact forks_bind_keep ih fun i => by cases i <;> exact keep_pure _
  | block label frame inner ih =>
    cases inner with
    | terminal => exact kp _
    | exiting l env =>
      show Forks holds (if label = some l then pure _ else pure _)
      by_cases h : label = some l <;> simp only [h, ↓reduceIte] <;> exact kp _
    | _ => exact forks_bind_keep ih fun _ => keep_pure _

/-- A CFG step `Forks`. -/
private theorem forks_stepInterpCFG (c : ExploreCfg) (hn : NegSound holds) (fuel : Nat)
    (k : @ICFGConfig String Command Expression (symLang c)) :
    Forks holds (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c)
      _ _ _ (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) := by
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    repeat' (first
      | exact forks_of_one (one_of_keep (keep_pure _))
      | exact forks_of_one (one_of_keep (keep_throw _))
      | split)
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      exact forks_of_one (one_bind (one_bind (one_symStepCmd c fuel _ cmd)
        fun _ => one_of_keep (keep_pure _)) fun _ => one_of_keep (keep_pure _))
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        repeat' (first
          | exact forks_of_one (one_of_keep (keep_pure _))
          | exact forks_of_one (one_of_keep (keep_throw _))
          | exact forks_bind_keep (forks_branch c hn _ _ _) fun _ => keep_pure _
          | split)
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine forks_bind_one (one_choose c _ _ _ _) fun _ => ?_
        repeat' (first
          | exact forks_of_one (one_of_keep (keep_pure _))
          | exact forks_of_one (one_of_keep (keep_throw _))
          | exact forks_bind_keep (forks_branch c hn _ _ _) fun _ => keep_pure _
          | split)
      | finish md => exact forks_of_one (one_of_keep (keep_pure _))
  | terminal ρ => exact forks_of_one (one_of_keep (keep_pure _))

end Shape

/-- A structured body's steps add path-condition entries only at the front. -/
theorem structuredShape_stepExt (scfg : ExploreCfg) : StepExt (structuredShape scfg) :=
  fun fuel c st => ext_stepInterp scfg fuel c scfg st

/-- A CFG body's steps add path-condition entries only at the front. -/
theorem cfgShape_stepExt (scfg : ExploreCfg) (g : Core.DetCFG) : StepExt (cfgShape scfg g) :=
  fun fuel c st => ext_stepInterpCFG scfg fuel c scfg st

/-- A structured body's steps have one outcome, or one whose newest entry holds under a model
    that respects `negate`. -/
theorem structuredShape_stepForks (scfg : ExploreCfg) {holds : Expression.Expr → Prop}
    (hn : NegSound holds) : StepForks (structuredShape scfg) holds :=
  fun fuel c st => (forks_stepInterp scfg hn fuel c scfg st).imp_left Nat.le_of_eq

/-- A CFG body's steps have one outcome, or one whose newest entry holds under a model that
    respects `negate`. -/
theorem cfgShape_stepForks (scfg : ExploreCfg) (g : Core.DetCFG) {holds : Expression.Expr → Prop}
    (hn : NegSound holds) : StepForks (cfgShape scfg g) holds :=
  fun fuel c st => (forks_stepInterpCFG scfg hn fuel c scfg st).imp_left Nat.le_of_eq

section Total

open Classical

variable {holds : Expression.Expr → Prop}

/-- From every state whose path condition holds, some outcome's path condition holds. -/
private def Total {α : Type} (holds : Expression.Expr → Prop) (x : ForkM α) : Prop :=
  ∀ cfg st, PCHolds holds st → ∃ o ∈ x cfg st, PCHolds holds o.2

/-- `pure` is `Total`: its one outcome keeps the path state, so its path condition holds. -/
private theorem total_pure {α : Type} (a : α) : Total holds (pure a : ForkM α) :=
  fun _ st h => ⟨(.ok a, st), List.mem_singleton_self _, h⟩

/-- `throw` is `Total`: its one outcome stops and keeps the path state, so its path condition
    holds. -/
private theorem total_throw {α : Type} (r : StopReason) : Total holds (throw r : ForkM α) :=
  fun _ st h => ⟨(.stop r, st), List.mem_singleton_self _, h⟩

/-- `Total` is closed under bind: an outcome of the first computation whose path condition holds
    either stops or continues into an outcome of the second whose path condition holds. -/
private theorem total_bind {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : Total holds x)
    (hf : ∀ a, Total holds (f a)) : Total holds (x >>= f) := by
  intro cfg st hst
  obtain ⟨⟨o, st'⟩, ho, hp⟩ := hx cfg st hst
  cases o with
  | ok a =>
    obtain ⟨o', ho', hp'⟩ := hf a cfg st' hp
    exact ⟨o', List.mem_flatMap.2 ⟨(.ok a, st'), ho, ho'⟩, hp'⟩
  | stop r => exact ⟨(.stop r, st'), List.mem_flatMap.2 ⟨(.stop r, st'), ho, by simp⟩, hp⟩

/-- A computation with one outcome that keeps the path condition is `Total`: that outcome's path
    condition holds wherever the start's does. -/
private theorem total_single {α : Type} {x : ForkM α}
    (h : ∀ cfg st, ∃ o, x cfg st = [o] ∧ o.2.pc = st.pc) : Total holds x := by
  intro cfg st hst
  obtain ⟨o, he, hpc⟩ := h cfg st
  exact ⟨o, he ▸ List.mem_singleton_self _, fun p hp => hst p (hpc ▸ hp)⟩

/-- `branch` has an outcome consistent with any model of the path condition that respects
    `negate`. -/
private theorem total_branch (c : ExploreCfg) (hn : NegSound holds)
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (g : Expression.Expr) :
    Total holds (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g) :=
  fun cfg st h => by
    show ∃ o ∈ forkBranch c F σ g cfg st, PCHolds holds o.2
    rw [forkBranch_eq]
    simp only
    split
    · exact ⟨_, List.mem_singleton_self _, h⟩
    · split
      · exact ⟨_, List.mem_singleton_self _, h⟩
      · by_cases hg : holds (st.memo.rewrite g)
        · refine ⟨_, List.mem_cons_self .., fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hg
          · exact h p hp
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact (hn _).2 hg
          · exact h p hp

/-- `choose` has one outcome and keeps the path condition. -/
private theorem total_choose (c : ExploreCfg) (name : String) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    Total holds
      (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty) :=
  total_single fun cfg st => by
    show ∃ o, (match ty.toMonoType? with
        | some mty => [((Out.ok (mkSym cfg.pre st.next mty name) : Out Expression.Expr),
            { st with next := st.next + 1,
                      choices := .sym (mkSym cfg.pre st.next mty name) :: st.choices })]
        | none => [(.stop .illTypedValue, st)]) = [o] ∧ o.2.pc = st.pc
    split <;> exact ⟨_, rfl, rfl⟩

/-- Emitting an `assert` or a `cover` has one outcome and keeps the path condition. -/
private theorem total_emit (c : ExploreCfg) (name : String) (ev : @IEvent Expression (symLang c))
    (hev : ∀ arg, ev ≠ .assume arg) :
    Total holds (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev) := by
  have hEval : ∀ arg, Total holds (evalCond arg) := fun arg =>
    total_single fun cfg st => by unfold evalCond; split <;> exact ⟨_, rfl, rfl⟩
  have hRec : ∀ k arg cnd, Total holds (record k arg cnd) := fun k arg cnd =>
    total_single fun cfg st => ⟨_, rfl, rfl⟩
  cases ev with
  | assume arg => exact absurd rfl (hev arg)
  | assert arg => exact total_bind (hEval arg) fun cnd => hRec _ arg cnd
  | cover arg => exact total_bind (hEval arg) fun cnd => hRec _ arg cnd

/-- Running computations in sequence (`forM`) that each have an outcome whose path condition
    holds, from a start whose path condition holds, has such an outcome too (`Total`). -/
private theorem total_forM {α : Type} (f : α → ForkM PUnit) :
    ∀ l : List α, (∀ a ∈ l, Total holds (f a)) → Total holds (l.forM f)
  | [], _ => total_pure _
  | a :: as, h => total_bind (h a (by simp))
      fun _ => total_forM f as fun b hb => h b (by simp [hb])

/-- Naming an assigned value (`nameValue`) has one outcome and keeps the path condition. -/
private theorem total_nameValue (x : CoreIdent) (v : Expression.Expr) :
    Total holds (nameValue x v) :=
  total_single fun cfg st => by
    unfold nameValue
    repeat' split
    all_goals exact ⟨_, rfl, rfl⟩

/-- A command step of `symStepCmd` that is not an `assume` has, from a path state whose path
    condition holds under the model, an outcome whose path condition holds (`Total`). -/
private theorem total_symStepCmd (c : ExploreCfg) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (cmd : Command) (hcmd : isAssumeCmd cmd = false) :
    Total holds (symStepCmd c fuel env cmd) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact total_throw _
  | cmd base =>
    show Total holds (stepBase c fuel env base >>= fun store => pure _)
    refine total_bind ?_ fun _ => total_pure _
    letI := forkEffects c (havocName base)
    have hstore : Total holds
        (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base) := by
      cases base with
      | assume => simp [isAssumeCmd] at hcmd
      | assert l e md =>
        unfold stepBaseCmdStore
        exact total_bind (total_forM _ _ fun ev hev => total_emit c _ ev (by
          intro arg h
          simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
          subst hev; cases h)) fun _ => total_pure _
      | cover l e md =>
        unfold stepBaseCmdStore
        exact total_bind (total_forM _ _ fun ev hev => total_emit c _ ev (by
          intro arg h
          simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
          subst hev; cases h)) fun _ => total_pure _
      | init x ty e md =>
        unfold stepBaseCmdStore
        dsimp only [InterpMeter.evalE_unmetered]
        repeat' (first
          | exact total_pure _
          | exact total_throw _
          | refine total_bind (total_choose c _ _ _ _) fun _ => ?_
          | (split <;> try dsimp only))
      | set x e md =>
        unfold stepBaseCmdStore
        dsimp only [InterpMeter.evalE_unmetered]
        repeat' (first
          | exact total_pure _
          | exact total_throw _
          | refine total_bind (total_choose c _ _ _ _) fun _ => ?_
          | (split <;> try dsimp only))
    unfold stepBase
    refine total_bind hstore fun store => ?_
    dsimp only
    split
    · split
      · exact total_bind (total_nameValue _ _) fun _ => total_pure _
      · exact total_pure _
    · exact total_pure _

/-- Guard resolution in `ForkM` has, from a path state whose path condition holds under a model
    that respects `negate`, an outcome whose path condition holds (`Total`). -/
private theorem total_resolveGuard (c : ExploreCfg) (hn : NegSound holds) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression) :
    Total holds
      (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g) := by
  cases g with
  | det e =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    repeat' (first
      | exact total_pure _
      | exact total_throw _
      | exact total_branch c hn _ _ _
      | contradiction
      | split)
  | nondet =>
    unfold resolveGuard
    refine total_bind (total_choose c _ _ _ _) fun v => ?_
    repeat' (first
      | exact total_pure _
      | exact total_throw _
      | split)

/-- A structured step that does not run an `assume` has an outcome consistent with any model
    of the path condition that respects `negate`. -/
private theorem total_stepInterp (c : ExploreCfg) (hn : NegSound holds) (fuel : Nat)
    (k : @IConfig Expression (symLang c) Command)
    (hk : stmtAtAssume (scfg := c) k = false) :
    Total holds
      (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
        (symStepCmd c) fuel k) := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd =>
      exact total_symStepCmd c fuel env cmd (by simpa [stmtAtAssume, deepest] using hk)
    | block => exact total_pure _
    | ite g t e md =>
      exact total_bind (total_resolveGuard c hn fuel env g) fun _ => total_pure _
    | loop g m i b md =>
      exact total_bind (total_resolveGuard c hn fuel env g) fun _ => total_pure _
    | exit => exact total_pure _
  | stmts ss env =>
    match ss with
    | [] => exact total_pure _
    | [_] => exact total_pure _
    | _ :: _ :: _ => exact total_pure _
  | terminal => exact total_pure _
  | exiting => exact total_pure _
  | seq inner rest ih =>
    have hi : stmtAtAssume (scfg := c) inner = false := by simpa [stmtAtAssume, deepest] using hk
    cases inner with
    | terminal => exact total_pure _
    | exiting => exact total_pure _
    | _ => exact total_bind (ih hi) fun _ => total_pure _
  | seqs inner k ih =>
    have hi : stmtAtAssume (scfg := c) inner = false := by simpa [stmtAtAssume, deepest] using hk
    cases inner with
    | terminal => cases k <;> exact total_pure _
    | exiting => cases k <;> exact total_pure _
    | _ => exact total_bind (ih hi) fun i => by cases i <;> exact total_pure _
  | block label frame inner ih =>
    have hi : stmtAtAssume (scfg := c) inner = false := by simpa [stmtAtAssume, deepest] using hk
    cases inner with
    | terminal => exact total_pure _
    | exiting l env =>
      show Total holds (if label = some l then pure _ else pure _)
      by_cases h : label = some l <;> simp only [h, ↓reduceIte] <;> exact total_pure _
    | _ => exact total_bind (ih hi) fun _ => total_pure _

/-- A CFG step that does not run an `assume` has an outcome consistent with any model of the
    path condition that respects `negate`. -/
private theorem total_stepInterpCFG (c : ExploreCfg) (hn : NegSound holds) (fuel : Nat)
    (k : @ICFGConfig String Command Expression (symLang c))
    (hk : blockAtAssume (scfg := c) k = false) :
    Total holds
      (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
        (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) := by
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    repeat' (first
      | exact total_pure _
      | exact total_throw _
      | contradiction
      | split)
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      refine total_bind (total_bind ?_ fun _ => total_pure _) fun _ => total_pure _
      exact total_symStepCmd c fuel _ cmd (by simpa [blockAtAssume] using hk)
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        repeat' (first
          | exact total_pure _
          | exact total_throw _
          | exact total_bind (total_branch c hn _ _ _) fun _ => total_pure _
          | contradiction
          | split)
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine total_bind (total_choose c _ _ _ _) fun _ => ?_
        repeat' (first
          | exact total_pure _
          | exact total_throw _
          | exact total_bind (total_branch c hn _ _ _) fun _ => total_pure _
          | contradiction
          | split)
      | finish md => exact total_pure _
  | terminal ρ => exact total_pure _

end Total

section Assume

/-- From every path state `st`, every outcome keeps the path condition or adds exactly the entry
    `g st`. -/
private def AddsOnly {α : Type} (cfg : ExploreCfg)
    (g : PathState → Option (PCEntry)) (x : ForkM α) : Prop :=
  ∀ st, ∀ o ∈ x cfg st, o.2.pc = st.pc ∨ ∃ en, g st = some en ∧ o.2.pc = en :: st.pc

/-- A computation that adds at most `g`'s entry, followed by one that keeps the path state, adds
    at most that entry. -/
private theorem addsOnly_bind_keep {α β : Type} {cfg : ExploreCfg}
    {g : PathState → Option (PCEntry)} {x : ForkM α} {f : α → ForkM β}
    (hx : AddsOnly cfg g x) (hf : ∀ a, Keep (f a)) : AddsOnly cfg g (x >>= f) := by
  intro st o ho
  rw [forkM_bind_apply] at ho
  obtain ⟨⟨o1, s1⟩, h1, h2⟩ := List.mem_flatMap.1 ho
  have hp1 := hx st _ h1
  cases o1 with
  | ok a =>
    obtain ⟨o', he, hs⟩ := hf a cfg s1
    simp only [bindCont, he, List.mem_singleton] at h2; subst h2
    rw [hs]; exact hp1
  | stop r =>
    simp only [bindCont, List.mem_singleton] at h2; subst h2; exact hp1

/-- An `assume` command step keeps the path condition or adds exactly its entry
    (`cmdAssumeEntry`). -/
private theorem addsOnly_assume (c : ExploreCfg) (fuel : Nat) (env : @IEnv Expression (symLang c))
    (l : String) (e : Expression.Expr) (md : Imperative.MetaData Expression) :
    AddsOnly c (fun st => cmdAssumeEntry c env st (.cmd (.assume l e md)))
      (symStepCmd c fuel env (.cmd (.assume l e md))) := by
  letI := symLang c
  have hemit : AddsOnly c (fun st => cmdAssumeEntry c env st (.cmd (.assume l e md)))
      (evalCond { factory := env.factory, store := env.store.get, label := l, expr := e,
                  metadata := md } >>= fun v => assumeCond l v md) := by
    intro st o ho
    rw [forkM_bind_apply] at ho
    obtain ⟨⟨o1, s1⟩, h1, h2⟩ := List.mem_flatMap.1 ho
    simp only [evalCond] at h1
    cases hv : symEval c env.factory env.store.get e with
    | none =>
      simp only [hv, List.mem_singleton] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      simp only [bindCont, List.mem_singleton] at h2; subst h2; exact Or.inl rfl
    | some v =>
      simp only [hv, List.mem_singleton] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      simp only [bindCont, assumeCond] at h2
      split at h2
      · simp only [List.mem_singleton] at h2; subst h2; exact Or.inl rfl
      · simp only [List.mem_singleton] at h2; subst h2
        refine Or.inr ⟨_, ?_, rfl⟩
        show (symEval c env.factory env.store.get e).map _ = _
        rw [hv]; rfl
  show AddsOnly c _ (stepBase c fuel env (.assume l e md) >>= fun store => pure _)
  refine addsOnly_bind_keep ?_ fun _ => keep_pure _
  letI := forkEffects c (havocName (.assume l e md))
  unfold stepBase
  refine addsOnly_bind_keep ?_ fun _ => keep_pure _
  unfold stepBaseCmdStore
  dsimp only [InterpMeter.evalE_unmetered, Cmd.rEmittedEvents]
  refine addsOnly_bind_keep ?_ fun _ => keep_pure _
  show AddsOnly c _ ((evalCond _ >>= fun v => assumeCond l v md) >>= fun _ => List.forM [] _)
  exact addsOnly_bind_keep hemit fun _ => keep_pure _

/-- A structured step that runs an `assume` keeps the path condition or adds exactly its entry
    (`stmtAssumeEntry`). -/
private theorem addsOnly_stepInterp (c : ExploreCfg) (fuel : Nat)
    (k : @IConfig Expression (symLang c) Command) (hk : stmtAtAssume (scfg := c) k = true) :
    AddsOnly c (stmtAssumeEntry (scfg := c) k)
      (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
        (symStepCmd c) fuel k) := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd =>
      cases cmd with
      | cmd base =>
        cases base with
        | assume l e md => exact addsOnly_assume c fuel env l e md
        | _ => simp [stmtAtAssume, deepest, isAssumeCmd] at hk
      | call => simp [stmtAtAssume, deepest, isAssumeCmd] at hk
    | _ => simp [stmtAtAssume, deepest] at hk
  | stmts => simp [stmtAtAssume, deepest] at hk
  | terminal => simp [stmtAtAssume, deepest] at hk
  | exiting => simp [stmtAtAssume, deepest] at hk
  | seq inner rest ih =>
    have hi : stmtAtAssume (scfg := c) inner = true := by simpa [stmtAtAssume, deepest] using hk
    cases inner with
    | terminal => simp [stmtAtAssume, deepest] at hi
    | exiting => simp [stmtAtAssume, deepest] at hi
    | _ => exact addsOnly_bind_keep (ih hi) fun _ => keep_pure _
  | seqs inner k ih =>
    have hi : stmtAtAssume (scfg := c) inner = true := by simpa [stmtAtAssume, deepest] using hk
    cases inner with
    | terminal => simp [stmtAtAssume, deepest] at hi
    | exiting => simp [stmtAtAssume, deepest] at hi
    | _ => exact addsOnly_bind_keep (ih hi) fun i => by cases i <;> exact keep_pure _
  | block label frame inner ih =>
    have hi : stmtAtAssume (scfg := c) inner = true := by simpa [stmtAtAssume, deepest] using hk
    cases inner with
    | terminal => simp [stmtAtAssume, deepest] at hi
    | exiting => simp [stmtAtAssume, deepest] at hi
    | _ => exact addsOnly_bind_keep (ih hi) fun _ => keep_pure _

/-- A CFG step that runs an `assume` keeps the path condition or adds exactly its entry
    (`blockAssumeEntry`). -/
private theorem addsOnly_stepInterpCFG (c : ExploreCfg) (fuel : Nat)
    (k : @ICFGConfig String Command Expression (symLang c))
    (hk : blockAtAssume (scfg := c) k = true) :
    AddsOnly c (blockAssumeEntry (scfg := c) k)
      (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
        (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) := by
  cases k with
  | atBlock => simp [blockAtAssume] at hk
  | terminal => simp [blockAtAssume] at hk
  | inBlock g t cs tr ρ =>
    cases cs with
    | nil => simp [blockAtAssume] at hk
    | cons cmd cs =>
      cases cmd with
      | cmd base =>
        cases base with
        | assume l e md =>
          exact addsOnly_bind_keep (addsOnly_bind_keep (addsOnly_assume c fuel _ l e md)
            fun _ => keep_pure _) fun _ => keep_pure _
        | _ => simp [blockAtAssume, isAssumeCmd] at hk
      | call => simp [blockAtAssume, isAssumeCmd] at hk

end Assume

/-- In a structured body, a step that does not run an `assume`, from a path state whose path
    condition holds under a model that respects `negate`, has an outcome whose path condition
    holds. -/
theorem structuredShape_stepTotal (scfg : ExploreCfg) {holds : Expression.Expr → Prop}
    (hn : NegSound holds) :
    StepTotal (structuredShape scfg) holds (fun c => stmtAtAssume c = true) :=
  fun fuel c _ _ hc hp => Or.inr (total_stepInterp scfg hn fuel c (by simpa using hc) scfg _ hp)

/-- In a CFG body, a step that does not run an `assume`, from a path state whose path condition
    holds under a model that respects `negate`, has an outcome whose path condition holds. -/
theorem cfgShape_stepTotal (scfg : ExploreCfg) (g : Core.DetCFG) {holds : Expression.Expr → Prop}
    (hn : NegSound holds) :
    StepTotal (cfgShape scfg g) holds (fun c => blockAtAssume c = true) :=
  fun fuel c _ _ hc hp =>
    Or.inr (total_stepInterpCFG scfg hn fuel c (by simpa using hc) scfg _ hp)

/-- In a structured body, a step that runs an `assume` keeps the path condition or adds exactly
    the `assume`'s entry (`stmtAssumeEntry`). -/
theorem structuredShape_stepAssumeAdds (scfg : ExploreCfg) :
    StepAssumeAdds (structuredShape scfg) (fun c => stmtAtAssume c = true) stmtAssumeEntry :=
  fun fuel c st seed hc x hx =>
    addsOnly_stepInterp scfg fuel c hc (stepInput (structuredShape scfg) c st seed) x hx

/-- In a CFG body, a step that runs an `assume` keeps the path condition or adds exactly the
    `assume`'s entry (`blockAssumeEntry`). -/
theorem cfgShape_stepAssumeAdds (scfg : ExploreCfg) (g : Core.DetCFG) :
    StepAssumeAdds (cfgShape scfg g) (fun c => blockAtAssume c = true) blockAssumeEntry :=
  fun fuel c st seed hc x hx =>
    addsOnly_stepInterpCFG scfg fuel c hc (stepInput (cfgShape scfg g) c st seed) x hx

end -- public section

end Core.SymExec
