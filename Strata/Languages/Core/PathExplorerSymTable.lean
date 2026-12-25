/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerTable
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.PathExplorerMergedCoverage
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerTable

/-! # One table of the run's symbols

The symbols a run creates are the definitions it names (`Def`) and the symbols it draws as
choices (`Choice.sym`), each at its own index of the run's one counter. A table of both by index
(`SymTable`) is well formed (`SymTable.WF`) when every drawn symbol is the symbol of its index
and no index holds both a definition and a drawn symbol. A path state is in a table at a counter
(`TableAt`) when its definitions and the symbols it drew from the start's counter on are the
table's entries below the counter, with the facts on choices and definitions of `TableInv`.

With such a table as a ghost of the run (`symTableProps`), the coverage of
`PathExplorerMergedCoverage` holds for a property `W` of the counter, a table, a configuration, a
path state and the followed path's obligations that steps and merges keep (`StepSemS`,
`MergeSemS`), with no valuation: the run is `SymCovered` (`exploreWith_covers_symTable`, and
`structured_covers_symTable`, `cfg_covers_symTable` for structured and CFG bodies). At a merge
both branches are in one table (`SymTableAt`), so two symbols the branches drew at one index from
the start's counter on are one (`SymTableAt.choice_fun`), and no definition of one branch is at
the index of a symbol the other drew (`SymTableAt.def_not_choice`); and the branches agree on
what they had at the fork (`ForkBase`, `mergeBranches_forkBase`). A step that forks gives all
its outcomes one record of choices (`StepForkShared`), so one table serves every outcome. -/

namespace Core.SymExec
open Imperative Lambda

@[expose] public section

/-! ## Tables of symbols -/

/-- The run's symbols by index: the definitions (`defs`) and the symbols drawn as choices
    (`chs`). -/
structure SymTable where
  /-- The definitions, by index. -/
  defs : DefTable
  /-- The symbols drawn as choices, by index. -/
  chs : Nat → Option Expression.Expr

/-- The table with no entry. -/
def SymTable.empty : SymTable := ⟨fun _ => none, fun _ => none⟩

/-- A table of symbols is well formed: its definitions are (`TableWF`), every drawn symbol is the
    symbol of its index, and no index holds both a definition and a drawn symbol. -/
def SymTable.WF (pre : String) (S : SymTable) : Prop :=
  TableWF pre S.defs ∧ (∀ k x, S.chs k = some x → ∃ ty name, x = mkSym pre k ty name) ∧
    ∀ k, S.defs k = none ∨ S.chs k = none

/-- A path state `st` is in the table `S` at the counter `n`, for the start's counter `n0`: its
    definitions are `S`'s entries below `n`, `TableInv` holds of `S`'s definitions, and every
    symbol of an index from `n0` on that `st` drew is `S`'s drawn symbol at that index, below
    `n`. -/
def TableAt (pre : String) (n0 n : Nat) (S : SymTable) (st : PathState) : Prop :=
  (∀ d ∈ st.defs, d.idx < n ∧ S.defs d.idx = some d) ∧ TableInv pre n0 n S.defs st ∧
    ∀ k x, ChoiceSymAt pre k x st.choices → n0 ≤ k → k < n ∧ S.chs k = some x

/-- Every path state of `sts` is in the well-formed table `S` at the counter `n` (`TableAt`). -/
def SymTableAt (pre : String) (n0 n : Nat) (sts : List PathState) (S : SymTable) : Prop :=
  S.WF pre ∧ ∀ st ∈ sts, TableAt pre n0 n S st

/-- Two path states in one table that drew symbols of one index from the start's counter on drew
    the same symbol. -/
theorem SymTableAt.choice_fun {pre : String} {n0 n : Nat} {sts : List PathState} {S : SymTable}
    (h : SymTableAt pre n0 n sts S) {st st' : PathState} (hst : st ∈ sts) (hst' : st' ∈ sts)
    {k : Nat} {x x' : Expression.Expr} (hx : ChoiceSymAt pre k x st.choices)
    (hx' : ChoiceSymAt pre k x' st'.choices) (hk : n0 ≤ k) : x = x' := by
  have h1 := ((h.2 st hst).2.2 k x hx hk).2
  have h2 := ((h.2 st' hst').2.2 k x' hx' hk).2
  rw [h1] at h2
  exact Option.some.inj h2

/-- No definition of a path state in a table is at the index of a symbol another path state in
    it drew. -/
theorem SymTableAt.def_not_choice {pre : String} {n0 n : Nat} {sts : List PathState}
    {S : SymTable} (h : SymTableAt pre n0 n sts S) {st st' : PathState} (hst : st ∈ sts)
    (hst' : st' ∈ sts) {d : Def} (hd : d ∈ st.defs) {x : Expression.Expr}
    (hx : ChoiceSymAt pre d.idx x st'.choices) : False := by
  obtain ⟨hlt, h1⟩ := (h.2 st hst).1 d hd
  have hk : n0 ≤ d.idx := ((h.2 st hst).2.1.2.2.2 d.idx hlt d h1).1
  have h2 := ((h.2 st' hst').2.2 d.idx x hx hk).2
  rcases h.1.2.2 d.idx with h3 | h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3

/-! ## Growing a table of symbols -/

section Grow

/-- Two symbols of one index in a record of created symbols are one. -/
private theorem created_unique {pre : String} {a : Nat} :
    ∀ {l : List Choice} {b : Nat}, Created pre a l b → ∀ {x y : Expression.Expr} {i : Nat}
      {ty ty' : LMonoTy} {name name' : String}, Choice.sym x ∈ l → Choice.sym y ∈ l →
      x = mkSym pre i ty name → y = mkSym pre i ty' name' → x = y
  | [], _, _, _, _, _, _, _, _, _, hx, _, _, _ => by cases hx
  | .sym z :: l, _, h, x, y, i, ty, ty', name, name', hx, hy, hxi, hyi => by
    obtain ⟨k, tz, nz, _, rfl, h'⟩ := h
    rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
    · cases hx; cases hy; rfl
    · cases hx
      obtain ⟨k', _, _, _, hk', hy'⟩ := Created.mem h' hy
      have h1 := (mkSym_index_ty_inj hxi).1
      have h2 := (mkSym_index_ty_inj (hy'.symm.trans hyi)).1
      omega
    · cases hy
      obtain ⟨k', _, _, _, hk', hx'⟩ := Created.mem h' hx
      have h1 := (mkSym_index_ty_inj hyi).1
      have h2 := (mkSym_index_ty_inj (hx'.symm.trans hxi)).1
      omega
    · exact created_unique h' hx hy hxi hyi
  | .merge _ _ _ :: _, _, h, _, _, _, _, _, _, _, _, _, _, _ => h.elim

open Classical in
/-- The symbol of index `i` that `new` records, if any. -/
private noncomputable def choiceSymOf (pre : String) (new : List Choice) (i : Nat) :
    Option Expression.Expr :=
  if h : ∃ x, Choice.sym x ∈ new ∧ ∃ ty name, x = mkSym pre i ty name then
    some (Classical.choose h) else none

/-- A symbol that `choiceSymOf` gives is recorded at its index. -/
private theorem choiceSymOf_some {pre : String} {new : List Choice} {i : Nat}
    {x : Expression.Expr} (h : choiceSymOf pre new i = some x) :
    Choice.sym x ∈ new ∧ ∃ ty name, x = mkSym pre i ty name := by
  unfold choiceSymOf at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

/-- In a record of created symbols, `choiceSymOf` gives the recorded symbol of its index. -/
private theorem choiceSymOf_of_mem {pre : String} {a b : Nat} {new : List Choice}
    (hc : Created pre a new b) {x : Expression.Expr} (hx : Choice.sym x ∈ new) {i : Nat}
    {ty : LMonoTy} {name : String} (hxi : x = mkSym pre i ty name) :
    choiceSymOf pre new i = some x := by
  have he : ∃ x, Choice.sym x ∈ new ∧ ∃ ty name, x = mkSym pre i ty name :=
    ⟨x, hx, ty, name, hxi⟩
  unfold choiceSymOf
  split
  · rename_i he'
    obtain ⟨hm, ty', name', hs⟩ := Classical.choose_spec he'
    exact congrArg some (created_unique hc hm hx hs hxi)
  · exact absurd he ‹_›

/-- The table `S` below `n`, with the definitions `nd` and the symbols `new` records from `n`
    on. -/
private noncomputable def extendSym (pre : String) (S : SymTable) (n : Nat) (nd : List Def)
    (new : List Choice) : SymTable where
  defs := extendTable S.defs n nd
  chs i := if i < n then S.chs i else choiceSymOf pre new i

/-- The extended table agrees with `S` below `n`. -/
private theorem extendSym_below {pre : String} {S : SymTable} {n : Nat} {nd : List Def}
    {new : List Choice} {i : Nat} (hi : i < n) :
    (extendSym pre S n nd new).defs i = S.defs i ∧ (extendSym pre S n nd new).chs i = S.chs i :=
  ⟨extendTable_below hi, by simp [extendSym, hi]⟩

/-- Extending a well-formed table by created definitions and created symbols at different
    indices keeps it well formed. -/
private theorem extendSym_wf {pre : String} {S : SymTable} (hS : S.WF pre) {n N : Nat}
    {nd : List Def} {new : List Choice} (hc : DefsCreated pre n nd N)
    (hap : CreatedApart pre new nd) : (extendSym pre S n nd new).WF pre := by
  refine ⟨extendTable_wf hS.1 hc, fun k x hk => ?_, fun k => ?_⟩
  · simp only [extendSym] at hk
    split at hk
    · exact hS.2.1 k x hk
    · exact (choiceSymOf_some hk).2
  · by_cases hkn : k < n
    · obtain ⟨h1, h2⟩ := extendSym_below (pre := pre) (nd := nd) (new := new) (S := S) hkn
      rw [h1, h2]; exact hS.2.2 k
    · cases hd : (extendSym pre S n nd new).defs k with
      | none => exact .inl rfl
      | some d =>
        refine .inr ?_
        cases hx : (extendSym pre S n nd new).chs k with
        | none => rfl
        | some x =>
          exfalso
          simp only [extendSym, hkn, ↓reduceIte] at hx
          obtain ⟨hm, ty, name, hs⟩ := choiceSymOf_some hx
          rcases extendTable_some hd with ⟨hlt, -⟩ | ⟨-, hdm, hidx⟩
          · exact hkn hlt
          · subst hs
            exact hap d hdm k ty name hm hidx.symm

/-- `TableAt` carries over to a larger counter and a table that agrees below the smaller one. -/
private theorem TableAt.mono {pre : String} {n0 n n' : Nat} {S S' : SymTable} {st : PathState}
    (hnn : n ≤ n') (hE : ∀ i < n, S'.defs i = S.defs i ∧ S'.chs i = S.chs i)
    (h : TableAt pre n0 n S st) : TableAt pre n0 n' S' st := by
  refine ⟨fun d hd => ?_, h.2.1.mono hnn fun i hi => (hE i hi).1, fun k x hk hk0 => ?_⟩
  · obtain ⟨hl, hT⟩ := h.1 d hd
    exact ⟨Nat.lt_of_lt_of_le hl hnn, (hE _ hl).1.trans hT⟩
  · obtain ⟨hl, hT⟩ := h.2.2 k x hk hk0
    exact ⟨Nat.lt_of_lt_of_le hl hnn, (hE _ hl).2.trans hT⟩

end Grow

/-! ## The run's properties with a table of symbols -/

section Props

variable {scfg : ExploreCfg} {C σ : Type} {pol : MergePolicy}

/-- Well-formed tables of symbols, growing by agreement below the counter. -/
private def symGhost (pre : String) : Ghost {S : SymTable // S.WF pre} where
  E n S S' := ∀ i < n, S'.1.defs i = S.1.defs i ∧ S'.1.chs i = S.1.chs i
  refl _ _ _ _ := ⟨rfl, rfl⟩
  trans hnn h₁ h₂ i hi :=
    ⟨(h₂ i (Nat.lt_of_lt_of_le hi hnn)).1.trans (h₁ i hi).1,
      (h₂ i (Nat.lt_of_lt_of_le hi hnn)).2.trans (h₁ i hi).2⟩

/-- Merges keep `Base` and `W`. For a merge of two paths with `Base` at the explorer's counter
    `n`, the then-branch's `a` and the else-branch's `b` (`MergeJoins`), which agree outside the
    join (`JoinAgree`), are both at the join's site (`AtJoinBoth`) and agree on what they had at
    the fork (`ForkBase`), and every table of symbols `S` that holds both
    (`SymTableAt`, with the start's counter `n0`):
    * the merged path has `Base` at the counter after the merge;
    * if either branch has `W` at `n` and `S` with the obligations `os`, the merged path has `W`
      with `os` at that counter and every table that holds it there and agrees with `S` below
      `n`. -/
def MergeSemS (sh : ProcBodyShape scfg C) (σ : Type) (n0 : Nat)
    (Base : Nat → C → PathState → Prop)
    (W : Nat → SymTable → C → PathState → List Obl → Prop) : Prop :=
  ∀ (j : Join) (n : Nat) (a b m : Entry C σ) (d u n' : Nat), MergeJoins j a b → JoinAgree sh a b →
    AtJoinBoth sh j a b → mergeBranches sh j n a b = some (m, d, u, n') → ForkBase j a.st b.st →
    Base n a.cfg a.st → Base n b.cfg b.st →
    ∀ S : SymTable, SymTableAt scfg.pre n0 n [a.st, b.st] S →
      Base n' m.cfg m.st ∧
      ∀ os, (W n S a.cfg a.st os ∨ W n S b.cfg b.st os →
        ∀ S' : SymTable, SymTableAt scfg.pre n0 n' [m.st] S' →
          (∀ i < n, S'.defs i = S.defs i ∧ S'.chs i = S.chs i) → W n' S' m.cfg m.st os)

/-- `W` carries over to a larger counter and a table that agrees below the smaller one, for a
    path with `Base`. -/
def WLocalS (Base : Nat → C → PathState → Prop)
    (W : Nat → SymTable → C → PathState → List Obl → Prop) : Prop :=
  ∀ n n' S S' c st os, n ≤ n' → (∀ i < n, S'.defs i = S.defs i ∧ S'.chs i = S.chs i) →
    Base n c st → W n S c st os → W n' S' c st os

/-- The run's properties with a table of symbols as ghost, for the start's counter `n0`: every
    path has `Base` and is in the table (`TableAt`); the followed path has `W` at the counter and
    the table, with the obligations its steps recorded. -/
private noncomputable def symTableProps {sh : ProcBodyShape scfg C} {P : C → Nat → Prop}
    (hJ : MergePolicy.Merges pol → JoinFresh sh P) (n0 : Nat)
    (Base : Nat → C → PathState → Prop) (hBm : ∀ n n' c st, n ≤ n' → Base n c st → Base n' c st)
    (hBf : ∀ n c st, Base n c st → P c n ∧ StateBelow scfg.pre n st)
    (W : Nat → SymTable → C → PathState → List Obl → Prop) (hWl : WLocalS Base W)
    (hmerge : MergePolicy.Merges pol → MergeSemS sh σ n0 Base W) :
    RunProps sh σ pol (symGhost scfg.pre) where
  Q n S c st := Base n c st ∧ TableAt scfg.pre n0 n S.1 st
  Wt n S c st os := W n S.1 c st os
  qmono := fun hnn hE q => ⟨hBm _ _ _ _ hnn q.1, q.2.mono hnn hE⟩
  wmono := fun hnn hE q w => hWl _ _ _ _ _ _ _ hnn hE q.1 w
  merge hp j n S a b m d u n' hj hag h qa qb := by
    obtain ⟨nd, hnd, hc⟩ := mergeBranches_defs (hJ hp) h (hBf _ _ _ qa.1) (hBf _ _ _ qb.1)
    have hnn : n ≤ n' := hc.le
    have hch := mergeBranches_choices h
    obtain ⟨hent, hinv⟩ := tableInv_merge S.2.1 qa.2.1 qa.2.2.1 qb.2.1 qb.2.2.1 hnd hc hch
    have hSab : SymTableAt scfg.pre n0 n [a.st, b.st] S.1 := ⟨S.2, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact qa.2
      · exact qb.2⟩
    obtain ⟨hBm', hW⟩ := hmerge hp j n a b m d u n' hj (hag rfl).1 (hag rfl).2 h
      (mergeBranches_forkBase h) qa.1
      qb.1
      S.1 hSab
    have hwf : (extendSym scfg.pre S.1 n nd []).WF scfg.pre :=
      extendSym_wf S.2 hc fun _ _ _ _ _ hm => by cases hm
    have hE : ∀ i < n, (extendSym scfg.pre S.1 n nd []).defs i = S.1.defs i ∧
        (extendSym scfg.pre S.1 n nd []).chs i = S.1.chs i := fun i hi => extendSym_below hi
    have hat : TableAt scfg.pre n0 n' (extendSym scfg.pre S.1 n nd []) m.st := by
      refine ⟨hent, hinv, fun k x hk hk0 => ?_⟩
      rw [hch] at hk
      have hb : k < n ∧ S.1.chs k = some x := by
        rcases choiceSymAt_mergeChoices hk with hk | hk
        · exact qa.2.2.2 k x hk hk0
        · exact qb.2.2.2 k x hk hk0
      exact ⟨Nat.lt_of_lt_of_le hb.1 hnn, (hE k hb.1).2.trans hb.2⟩
    exact ⟨⟨_, hwf⟩, hnn, hE, ⟨hBm', hat⟩, fun os hw => hW os hw _
      ⟨hwf, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact hat⟩ hE⟩

end Props

/-! ## Steps -/

section Steps

variable {scfg : ExploreCfg} {C σ : Type} {pol : MergePolicy}

/-- Steps keep `Base` and `W`, or `Bl` holds (`Bl`: where the followed path may stop being
    followed). For a step at the explorer's counter `n` from a configuration with `Base` that
    has not ended, at every step budget:
    * every outcome's choices and definitions are new ones in front of the start's, the
      choices' symbols and the definitions created from `n` up to below its counter (`Created`,
      `DefsCreated`), at different indices (`CreatedApart`);
    * for every table of symbols `S` that holds the start at `n` (`SymTableAt`, with the start's
      counter `n0`): every outcome that continues has `Base` at its counter; and if the start has
      `W` at `n` and `S` with the obligations `os`, then `Bl` holds there, or some outcome stops,
      or some outcome continues with `W` with `os` followed by the step's obligations, oldest
      first, at its counter and every table that holds it there and agrees with `S` below
      `n`. -/
def StepSemS (sh : ProcBodyShape scfg C) (n0 : Nat) (Base : Nat → C → PathState → Prop)
    (W Bl : Nat → SymTable → C → PathState → List Obl → Prop) : Prop :=
  ∀ n c st, Base n c st → sh.ended c = none → ∀ fuel,
    (∀ x ∈ sh.step fuel c scfg (stepInput sh c st n),
      ∃ new nd, x.2.choices = new ++ st.choices ∧ Created scfg.pre n new x.2.next ∧
        x.2.defs = nd ++ st.defs ∧ DefsCreated scfg.pre n nd x.2.next ∧
        CreatedApart scfg.pre new nd) ∧
    ∀ S : SymTable, SymTableAt scfg.pre n0 n [st] S →
      (∀ x ∈ sh.step fuel c scfg (stepInput sh c st n), ∀ c', x.1 = .ok c' →
        Base x.2.next c' { x.2 with segment := [] }) ∧
      ∀ os, (W n S c st os → Bl n S c st os ∨ ∃ x ∈ sh.step fuel c scfg (stepInput sh c st n),
        (∃ c', x.1 = .ok c' ∧ ∀ S' : SymTable,
          SymTableAt scfg.pre n0 x.2.next [{ x.2 with segment := [] }] S' →
          (∀ i < n, S'.defs i = S.defs i ∧ S'.chs i = S.chs i) →
          W x.2.next S' c' { x.2 with segment := [] } (os ++ x.2.segment.reverse)) ∨
          ∃ r, x.1 = .stop r)

/-- With a table of symbols as ghost, every step keeps the run's properties (`StepClosedG`),
    when a step that forks gives all its outcomes one record of choices and no new definitions
    (`StepForkShared`) and steps keep `Base` and `W` (`StepSemS`). -/
private theorem symTableProps_stepClosed {sh : ProcBodyShape scfg C} {P : C → Nat → Prop}
    (hJ : MergePolicy.Merges pol → JoinFresh sh P) {n0 : Nat} {Base : Nat → C → PathState → Prop}
    {hBm : ∀ n n' c st, n ≤ n' → Base n c st → Base n' c st}
    {hBf : ∀ n c st, Base n c st → P c n ∧ StateBelow scfg.pre n st}
    {W : Nat → SymTable → C → PathState → List Obl → Prop} {hWl : WLocalS Base W}
    {hmerge : MergePolicy.Merges pol → MergeSemS sh σ n0 Base W}
    {Bl : Nat → SymTable → C → PathState → List Obl → Prop}
    (hfs : StepForkShared sh) (hstep : StepSemS sh n0 Base W Bl) :
    StepClosedG sh (symTableProps (pol := pol) hJ n0 Base hBm hBf W hWl hmerge)
      (fun n S c st os => Bl n S.1 c st os) := by
  intro n S c st q hend fuel
  obtain ⟨hfront, hsem⟩ := hstep n c st q.1 hend fuel
  have hS1 : SymTableAt scfg.pre n0 n [st] S.1 := ⟨S.2, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact q.2⟩
  obtain ⟨hB, hW⟩ := hsem S.1 hS1
  generalize houts : sh.step fuel c scfg (stepInput sh c st n) = outs at hfront hB hW
  -- One list of new definitions and one of new symbols for every outcome.
  obtain ⟨nd0, new0, N0, hc0, hap0, hcom⟩ : ∃ nd0 new0 N0, DefsCreated scfg.pre n nd0 N0 ∧
      CreatedApart scfg.pre new0 nd0 ∧
      ∀ x ∈ outs, x.2.defs = nd0 ++ st.defs ∧ x.2.choices = new0 ++ st.choices ∧
        N0 ≤ x.2.next ∧ Created scfg.pre n new0 x.2.next := by
    rcases hfs fuel c (stepInput sh c st n) with h1 | ⟨h1, h2⟩
    · rw [houts] at h1
      match outs, h1 with
      | [x], _ =>
        obtain ⟨new, nd, hx1, hx2, hx3, hx4, hx5⟩ := hfront x (List.mem_singleton_self _)
        refine ⟨nd, new, x.2.next, hx4, hx5, fun y hy => ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        exact ⟨hx3, hx1, Nat.le_refl _, hx2⟩
    · rw [houts] at h1 h2
      match outs, h1, h2 with
      | [], _, _ =>
        refine ⟨[], [], n, Nat.le_refl _, ?_, ?_⟩
        · intro d hd; cases hd
        · intro x hx; cases hx
      | x0 :: rest, h1, h2 =>
        obtain ⟨new, -, hx1, -, -, -, -⟩ := hfront x0 (List.mem_cons_self ..)
        refine ⟨[], new, n, Nat.le_refl _, ?_, fun x hx => ?_⟩
        · intro d hd; cases hd
        obtain ⟨newx, ndx, hy1, hy2, -, -, -⟩ := hfront x hx
        have hxc : x.2.choices = new ++ st.choices :=
          (h2 x hx x0 (List.mem_cons_self ..)).trans hx1
        have hnew : newx = new := List.append_cancel_right (hy1.symm.trans hxc)
        subst hnew
        exact ⟨h1 x hx, hxc, hy2.le, hy2⟩
  have hwf : (extendSym scfg.pre S.1 n nd0 new0).WF scfg.pre := extendSym_wf S.2 hc0 hap0
  have hE : ∀ i < n, (extendSym scfg.pre S.1 n nd0 new0).defs i = S.1.defs i ∧
      (extendSym scfg.pre S.1 n nd0 new0).chs i = S.1.chs i := fun i hi => extendSym_below hi
  -- Every outcome is in the extended table.
  have hat : ∀ x ∈ outs, TableAt scfg.pre n0 x.2.next (extendSym scfg.pre S.1 n nd0 new0) x.2 := by
    intro x hx
    obtain ⟨new, nd, hch, hcr, hxd, hcx, hapx⟩ := hfront x hx
    obtain ⟨hxd0, hxc0, hN, hcr0⟩ := hcom x hx
    obtain ⟨hent, hinv⟩ := tableInv_step q.2.1 q.2.2.1 hc0 hxd0 hN hch hcr hxd hcx hapx
    refine ⟨hent, hinv, fun k y hk hk0 => ?_⟩
    rw [hxc0] at hk
    rcases choiceSymAt_append hk with hk | hk
    · obtain ⟨hm, ⟨ty, name, hyk⟩, hnk, hkx⟩ := choiceSymAt_created hcr0 hk
      refine ⟨hkx, ?_⟩
      show (if k < n then S.1.chs k else choiceSymOf scfg.pre new0 k) = some y
      simp only [show ¬ k < n from Nat.not_lt.2 hnk, ↓reduceIte]
      exact choiceSymOf_of_mem hcr0 hm hyk
    · obtain ⟨hl, hT⟩ := q.2.2.2 k y hk hk0
      exact ⟨Nat.lt_of_lt_of_le hl hcr0.le, (hE k hl).2.trans hT⟩
  refine ⟨⟨_, hwf⟩, hE, fun x hx c' hc => ⟨hB x hx c' hc, hat x hx⟩, fun os hw => ?_⟩
  rcases hW os hw with hb | ⟨x, hx, ⟨c', hc, hwx⟩ | hr⟩
  · exact .inl hb
  · refine .inr ⟨x, hx, .inl ⟨c', hc, hwx _ ⟨hwf, fun y hy => ?_⟩ hE⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy; exact hat x hx
  · exact .inr ⟨x, hx, .inr hr⟩

end Steps

/-! ## Coverage with a table of symbols -/

section Cover

variable {scfg : ExploreCfg} {C σ : Type}

/-- A path state has `Base` at some counter `n`, is in a well-formed table `S` at `n`
    (`SymTableAt`, with the start's counter `n0`), and has `W` at `n` and `S` with the
    obligations `os`. -/
def SymHolds (pre : String) (n0 : Nat) (Base : Nat → C → PathState → Prop)
    (W : Nat → SymTable → C → PathState → List Obl → Prop) (os : List Obl) (c : C)
    (st : PathState) : Prop :=
  ∃ n S, Base n c st ∧ SymTableAt pre n0 n [st] S ∧ W n S c st os

/-- A run `r` covered with one table of symbols: for some obligations `os`, one of
    * an ended path finished at a configuration `c` where it `SymHolds` with `os`, its
      environment is `c`'s, and `os` are the obligations along a way through `r`'s tree to its
      node (`Way`);
    * an ended path is infeasible where it `SymHolds` with `os` (`InfeasibleWith`), and `os` are
      the obligations along a way to its node;
    * at some configuration and path state with `Base` in a well-formed table `S` at `n`, `W`
      and `Bl` hold with `os` at `n` and `S`, and `os` starts the obligations along a way to
      some node; that configuration is tied to the run only through `Base` and `W`. -/
def SymCovered (sh : ProcBodyShape scfg C) (n0 : Nat) (Base : Nat → C → PathState → Prop)
    (W Bl : Nat → SymTable → C → PathState → List Obl → Prop) (r : Explored σ) : Prop :=
  ∃ os,
    (∃ en ∈ r.ended, ∃ c stk, SymHolds scfg.pre n0 Base W os c en.st ∧
        en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished ∧
        Way r.result.nodes en.node os stk) ∨
      (∃ en ∈ r.ended, ∃ l stk, en.status = .infeasible l ∧
        InfeasibleWith sh (SymHolds scfg.pre n0 Base W os) en l ∧
        Way r.result.nodes en.node os stk) ∨
      ∃ (n : Nat) (S : SymTable) (c : C) (st : PathState), Base n c st ∧
        SymTableAt scfg.pre n0 n [st] S ∧ W n S c st os ∧ Bl n S c st os ∧
        ∃ i os' stk, os <+: os' ∧ Way r.result.nodes i os' stk

/-- **Under any merge policy, the followed path ends finished or infeasible, or `Bl` holds,
    with one table of the run's symbols** (`SymCovered`). Given:
    * `hj`, `hdefs`, `hch0`, `hB0`, `hW0`: the start has no open joins and no definitions,
      records only choices of indices below its counter, has `Base` at its counter, and has `W`
      at its counter and the empty table with no obligations;
    * `hBm`: `Base` is monotone in the counter;
    * `hBf`: `Base` gives `P` and a path state below the counter (`StateBelow`);
    * `hJ` (`JoinFresh`), if the policy ever merges: merging keeps `P`;
    * `hWl` (`WLocalS`): `W` carries over to a larger counter and an agreeing table;
    * `hfs` (`StepForkShared`): a step that forks gives all its outcomes one record of choices
      and no new definitions;
    * `hstep` (`StepSemS`): steps keep `Base` and `W`, or `Bl` holds;
    * `hmerge` (`MergeSemS`), if the policy ever merges: merges keep `Base` and `W`;
    * `hsib` (`SiblingKeeps`), if the policy ever merges: the start configuration has the
      invariant of a sibling law;
    * `hfin`: every ended path finished or is infeasible. -/
theorem exploreWith_covers_symTable {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {pol : MergePolicy} {proc : String}
    {P : C → Nat → Prop} (hJ : MergePolicy.Merges pol → JoinFresh sh P)
    {Base : Nat → C → PathState → Prop}
    (hBm : ∀ n n' c st, n ≤ n' → Base n c st → Base n' c st)
    (hBf : ∀ n c st, Base n c st → P c n ∧ StateBelow scfg.pre n st)
    {W : Nat → SymTable → C → PathState → List Obl → Prop} (hWl : WLocalS Base W)
    (hmerge : MergePolicy.Merges pol → MergeSemS sh σ start.st.next Base W)
    (hsib : MergePolicy.Merges pol → SiblingKeeps sh start.cfg)
    {Bl : Nat → SymTable → C → PathState → List Obl → Prop}
    (hfs : StepForkShared sh) (hstep : StepSemS sh start.st.next Base W Bl)
    (hj : start.joins = []) (hdefs : start.st.defs = [])
    (hch0 : ∀ k, ChoiceAt scfg.pre k start.st.choices → k < start.st.next)
    (hB0 : Base start.st.next start.cfg start.st)
    (hW0 : W start.st.next SymTable.empty start.cfg start.st [])
    (hfin : ∀ en ∈ (exploreWith sh maxSteps start cl pol proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l) :
    SymCovered sh start.st.next Base W Bl (exploreWith sh maxSteps start cl pol proc) := by
  let X := symTableProps (σ := σ) (pol := pol) hJ start.st.next Base hBm hBf W hWl hmerge
  have hS0 : SymTable.empty.WF scfg.pre := by
    unfold SymTable.WF
    refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ => Or.inl rfl⟩
    · simp [SymTable.empty] at h
    · simp [SymTable.empty] at h
  have hhold : ∀ os c st, X.Holds os c st → SymHolds scfg.pre start.st.next Base W os c st :=
    fun _ _ _ ⟨n, S, hq, hw⟩ => ⟨n, S.1, hq.1, ⟨S.2, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact hq.2⟩, hw⟩
  have h := exploreWith_covers_anyPolicy (maxSteps := maxSteps) (cl := cl) (proc := proc) X
    (symTableProps_stepClosed hJ hfs hstep) hj hsib ⟨_, hS0⟩
    ⟨hB0, (fun d hd => by rw [hdefs] at hd; cases hd),
      ⟨Nat.le_refl _, hch0, (fun d hd => by rw [hdefs] at hd; cases hd),
        fun _ _ _ h => by cases h⟩,
      fun k x hk hk0 => absurd (hch0 k hk.at) (Nat.not_lt.2 hk0)⟩ hW0 hfin
  obtain ⟨os, h⟩ := h
  refine ⟨os, ?_⟩
  rcases h with ⟨en, hen, c, stk, hc, h1, h2, hway⟩ | ⟨en, hen, l, stk, hl, ⟨c, hc, h1⟩, hway⟩ |
    ⟨n, S, c, st, hq, hw, hb, i, os', stk, hp, hway⟩
  · exact .inl ⟨en, hen, c, stk, hhold _ _ _ hc, h1, h2, hway⟩
  · exact .inr (.inl ⟨en, hen, l, stk, hl, ⟨c, hhold _ _ _ hc, h1⟩, hway⟩)
  · exact .inr (.inr ⟨n, S.1, c, st, hq.1, ⟨S.2, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact hq.2⟩, hw, hb, i, os', stk, hp, hway⟩)

end Cover

/-! ## Structured and CFG bodies -/

section Shapes

variable {scfg : ExploreCfg} {C σ : Type}

/-- `StepSemS` without its condition that a step's new choices and definitions are created in
    front (`Created`, `DefsCreated`, `CreatedApart`); structured and CFG steps meet that condition
    (`structured_step_seed_defs`, `cfg_step_seed_defs`). -/
def StepSemBodyS (sh : ProcBodyShape scfg C) (n0 : Nat) (Base : Nat → C → PathState → Prop)
    (W Bl : Nat → SymTable → C → PathState → List Obl → Prop) : Prop :=
  ∀ n c st, Base n c st → sh.ended c = none → ∀ fuel,
    ∀ S : SymTable, SymTableAt scfg.pre n0 n [st] S →
      (∀ x ∈ sh.step fuel c scfg (stepInput sh c st n), ∀ c', x.1 = .ok c' →
        Base x.2.next c' { x.2 with segment := [] }) ∧
      ∀ os, (W n S c st os → Bl n S c st os ∨ ∃ x ∈ sh.step fuel c scfg (stepInput sh c st n),
        (∃ c', x.1 = .ok c' ∧ ∀ S' : SymTable,
          SymTableAt scfg.pre n0 x.2.next [{ x.2 with segment := [] }] S' →
          (∀ i < n, S'.defs i = S.defs i ∧ S'.chs i = S.chs i) →
          W x.2.next S' c' { x.2 with segment := [] } (os ++ x.2.segment.reverse)) ∨
          ∃ r, x.1 = .stop r)

/-- **On a structured body, under any merge policy, the run is `SymCovered`.**
    `exploreWith_covers_symTable` with the body's facts proved: merges keep freshness, a step
    that forks gives all its outcomes one record of choices and no new definitions, steps create
    choices and definitions in front, and a start at a list of statements has the invariant of
    the structured sibling law (`structuredShape_siblingKeeps_stmts`). Needs `hBm`, `hWl`,
    `hmerge`, `hj`, `hdefs`, `hch0`, `hB0`, `hW0`, `hfin` as there, and:
    * `hcfg`: the start configuration is the list of statements `ss` in the environment `env`;
    * `hBf`: `Base` gives `CfgBelow` and a path state below the counter;
    * `hstep` (`StepSemBodyS`): steps keep `Base` and `W`, or `Bl` holds. -/
theorem structured_covers_symTable {maxSteps : Nat} {start : Entry (StmtConfig scfg) σ}
    {cl : ExplorerClient σ} {pol : MergePolicy} {proc : String} {ss : List Statement}
    {env : @IEnv Expression (symLang scfg)}
    (hcfg : start.cfg = (letI := symLang scfg; .stmts ss env))
    {Base : Nat → StmtConfig scfg → PathState → Prop}
    (hBm : ∀ n n' c st, n ≤ n' → Base n c st → Base n' c st)
    (hBf : ∀ n c st, Base n c st → CfgBelow scfg n c ∧ StateBelow scfg.pre n st)
    {W : Nat → SymTable → StmtConfig scfg → PathState → List Obl → Prop}
    (hWl : WLocalS Base W)
    (hmerge : MergePolicy.Merges pol → MergeSemS (structuredShape scfg) σ start.st.next Base W)
    {Bl : Nat → SymTable → StmtConfig scfg → PathState → List Obl → Prop}
    (hstep : StepSemBodyS (structuredShape scfg) start.st.next Base W Bl)
    (hj : start.joins = []) (hdefs : start.st.defs = [])
    (hch0 : ∀ k, ChoiceAt scfg.pre k start.st.choices → k < start.st.next)
    (hB0 : Base start.st.next start.cfg start.st)
    (hW0 : W start.st.next SymTable.empty start.cfg start.st [])
    (hfin : ∀ en ∈ (exploreWith (structuredShape scfg) maxSteps start cl pol proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l) :
    SymCovered (structuredShape scfg) start.st.next Base W Bl
      (exploreWith (structuredShape scfg) maxSteps start cl pol proc) :=
  exploreWith_covers_symTable (fun _ => structuredShape_joinFresh scfg) hBm hBf hWl hmerge
    (fun _ => hcfg ▸ structuredShape_siblingKeeps_stmts ss env)
    (structuredShape_stepForkShared scfg) (fun n c st hb hend fuel =>
      ⟨fun x hx => by
        obtain ⟨hk, hs⟩ := hBf n c st hb
        exact structured_step_seed_defs fuel n c st hk hs.1 hs.2.1 hs.2.2 x hx,
       hstep n c st hb hend fuel⟩) hj hdefs hch0 hB0 hW0 hfin

/-- **On a CFG body, under any merge policy, the run is `SymCovered`.** As
    `structured_covers_symTable`, from any start configuration (every CFG configuration has the
    invariant of the CFG sibling law, `cfgShape_siblingKeeps`), with `hBf` giving
    `BlockCfgBelow`. -/
theorem cfg_covers_symTable {g : Core.DetCFG} {maxSteps : Nat}
    {start : Entry (BlockConfig scfg) σ} {cl : ExplorerClient σ} {pol : MergePolicy}
    {proc : String} {Base : Nat → BlockConfig scfg → PathState → Prop}
    (hBm : ∀ n n' c st, n ≤ n' → Base n c st → Base n' c st)
    (hBf : ∀ n c st, Base n c st → BlockCfgBelow scfg n c ∧ StateBelow scfg.pre n st)
    {W : Nat → SymTable → BlockConfig scfg → PathState → List Obl → Prop}
    (hWl : WLocalS Base W)
    (hmerge : MergePolicy.Merges pol → MergeSemS (cfgShape scfg g) σ start.st.next Base W)
    {Bl : Nat → SymTable → BlockConfig scfg → PathState → List Obl → Prop}
    (hstep : StepSemBodyS (cfgShape scfg g) start.st.next Base W Bl)
    (hj : start.joins = []) (hdefs : start.st.defs = [])
    (hch0 : ∀ k, ChoiceAt scfg.pre k start.st.choices → k < start.st.next)
    (hB0 : Base start.st.next start.cfg start.st)
    (hW0 : W start.st.next SymTable.empty start.cfg start.st [])
    (hfin : ∀ en ∈ (exploreWith (cfgShape scfg g) maxSteps start cl pol proc).ended,
      en.status = .finished ∨ ∃ l, en.status = .infeasible l) :
    SymCovered (cfgShape scfg g) start.st.next Base W Bl
      (exploreWith (cfgShape scfg g) maxSteps start cl pol proc) :=
  exploreWith_covers_symTable (fun _ => cfgShape_joinFresh scfg g) hBm hBf hWl hmerge
    (fun _ => cfgShape_siblingKeeps g _)
    (cfgShape_stepForkShared scfg g) (fun n c st hb hend fuel =>
      ⟨fun x hx => by
        obtain ⟨hk, hs⟩ := hBf n c st hb
        exact cfg_step_seed_defs g fuel n c st hk hs.1 hs.2.1 hs.2.2 x hx,
       hstep n c st hb hend fuel⟩) hj hdefs hch0 hB0 hW0 hfin

end Shapes

end

end Core.SymExec
