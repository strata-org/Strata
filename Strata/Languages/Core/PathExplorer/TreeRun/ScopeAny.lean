/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Scope
public import Strata.Languages.Core.PathExplorer.TreeRun.StepGround
public import Strata.Languages.Core.PathExplorerSymTable
public import Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.TreeRun.TreeAny
import all Strata.Languages.Core.PathExplorer.TreeRun.LoopInv
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorerMerging
import Strata.Util.ListUtilsProps
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerTable
import all Strata.Languages.Core.PathExplorerSymTable
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import Strata.Languages.Core.PathExplorer.TreeRun.StepGroundCFG
import Strata.Languages.Core.PathExplorer.TreeRun.MergeNamesCFG

/-! # The scoping of the path explorer's runs under any merge policy

For every merge policy, the run of a body is `RunTyped` (`exploreWith_scoped`; for a structured body
`exploreWith_structured_scoped`, for a CFG body `exploreWith_cfg_scoped`), and so is the run of a
structured procedure (`exploreProcWith_structured_typed`) and of a CFG procedure
(`exploreProcWith_cfg_typed`). The loop keeps, with a ghost of havoc names `G`, definitions' symbols
`Dg`, a table of the run's symbols (`SymTable`) and the joins of the path that created each
definition (`SGhost.own`):
* the tree's facts of `RunTyped` for `G` and `Dg` at the explorer's counter (`Glob`);
* for every path still to run, its scoping (`PathIn`, choices in `G`, definitions `DefForm` and
  apart from `G`, their symbols in `Dg`), its place in the table (`TableAt`), the facts a merge
  needs of it (`ChoicesFrom`, `PcGround`), and that each of its joins is open when each of its
  definitions numbered from the join's counter on is created (`LiveScoped.ow`).

The last fact makes a merge's definitions `DefForm`: the then-branch's and the else-branch's own
definitions were created on different sides of one fork, so at different indices. A merge's
other facts come from the body's merge lemma (`mergeBranches_pathIn`, for the run's one table).
The loop's induction is `LoopInv`'s, for the invariant `Inv` with the ghost `SGhost` (`scInv`).

`exploreProcWith_structured_scoped` and `exploreProcWith_cfg_scoped` are deprecated per-path
forms of `exploreProcWith_{structured,cfg}_typed`.
-/

namespace Core.SymExec

open Imperative Lambda

section

variable {scfg : ExploreCfg} {C σ : Type}

/-! ## The invariant -/

/-- The ghost of a run's scoping: the havoc names `G`, the definitions' symbols `Dg`, a table of
    the run's symbols `S`, and, at each index, the joins of the path that created the
    definition of that index (`own`). -/
private structure SGhost where
  G : NameSet
  Dg : NameSet
  S : SymTable
  own : Nat → List Join

/-- What a run fixes for its scoping: a property `In` of configurations by a factory, the
    factory `F`, a property `Pc` of configurations at a counter, monotone in it, the annotated
    names `B`, and the start's counter `n0`. -/
private structure ScopeFix (C : Type) where
  In : Lambda.Factory CoreLParams → NameSet → C → Prop
  F : Lambda.Factory CoreLParams
  Pc : C → Nat → Prop
  pcm : ∀ k n m, n ≤ m → Pc k n → Pc k m
  B : NameSet
  n0 : Nat

/-- The ghost `γ'` extends `γ` from index `n` on: it has more havoc names, each new one of an
    index from `n` on, more definitions' symbols, and the same table and creators below `n`. -/
private def SGhost.Ext (pre : String) (n : Nat) (γ γ' : SGhost) : Prop :=
  NameSubset γ.G γ'.G ∧ (∀ x, γ'.G x → γ.G x ∨ ∃ k name, n ≤ k ∧ x.1 = symIdent pre k name) ∧
    NameSubset γ.Dg γ'.Dg ∧ (∀ i < n, γ'.S.defs i = γ.S.defs i ∧ γ'.S.chs i = γ.S.chs i) ∧
    ∀ i < n, γ'.own i = γ.own i

/-- A ghost extends itself. -/
private theorem SGhost.Ext.refl (pre : String) (n : Nat) (γ : SGhost) : SGhost.Ext pre n γ γ :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => h, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- Extending from `n`, then from a larger `n'`, extends from `n`. -/
private theorem SGhost.Ext.trans {pre : String} {n n' : Nat} {γ γ' γ'' : SGhost} (hn : n ≤ n')
    (h₁ : SGhost.Ext pre n γ γ') (h₂ : SGhost.Ext pre n' γ' γ'') : SGhost.Ext pre n γ γ'' := by
  refine ⟨fun x h => h₂.1 x (h₁.1 x h), fun x h => ?_, fun x h => h₂.2.2.1 x (h₁.2.2.1 x h),
    fun i hi => ?_, fun i hi => ?_⟩
  · rcases h₂.2.1 x h with h | ⟨k, name, hk, he⟩
    · exact h₁.2.1 x h
    · exact .inr ⟨k, name, Nat.le_trans hn hk, he⟩
  · have h2 := h₂.2.2.2.1 i (Nat.lt_of_lt_of_le hi hn)
    have h1 := h₁.2.2.2.1 i hi
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact (h₂.2.2.2.2 i (Nat.lt_of_lt_of_le hi hn)).trans (h₁.2.2.2.2 i hi)

/-- What a path still to run keeps, at configuration `c` with path state `st` and joins `js`,
    for the explorer's counter `n` and the ghost `γ`: it is `PathIn` and `In` the names it
    knows; its choices are in `G`; its counter is at most `n`; its definitions are `DefForm` its
    counter, none at the index of a symbol in `G`, with symbols in `Dg`; it has `Pc` and is below
    `n`; it is in the table at `n`; its drawn symbols are of indices from the start's counter on
    and its path condition is `PcGround`; and each of its joins is one of the creator's joins of
    each of its definitions numbered from the join's counter on. -/
private structure LiveScoped (pre : String) (X : ScopeFix C) (n : Nat) (γ : SGhost) (c : C)
    (st : PathState) (js : List Join) : Prop where
  pin : PathIn pre X.B st
  cin : X.In X.F (PathKnown X.B st) c
  ch : NameSubset (ChVars st.choices) γ.G
  nx : st.next ≤ n
  df : DefForm pre st.next st.defs
  dg : ∀ d ∈ st.defs, ¬ SymIndexIn pre γ.G d.idx
  dd : ∀ d ∈ st.defs, ∀ p ∈ LExpr.freeVars d.sym, γ.Dg p
  pc : X.Pc c n
  sb : StateBelow pre n st
  tab : TableAt pre X.n0 n γ.S st
  cf : ChoicesFrom pre X.n0 st.choices
  pg : PcGround X.F st.pc
  ow : ∀ d ∈ st.defs, ∀ J ∈ js, J.baseNext ≤ d.idx → J ∈ γ.own d.idx

/-- What the explorer's state `s` keeps for the ghost `γ`: `G` holds `B`; `G` and `Dg` hold only
    symbols below the counter and give each name one annotation; every dead-branch obligation is
    closed; every point and obligation of the tree is scoped for `G` at the counter, and every
    definition of the tree is apart from `G`, with its symbol in `Dg`; the table is well formed;
    and the creator's joins of each index name distinct forks. -/
private structure Glob (pre : String) (X : ScopeFix C) (s : DState C σ) (γ : SGhost) : Prop where
  bG : NameSubset X.B γ.G
  gLow : ∀ x, γ.G x → ∃ k < s.next, ∃ name, x.1 = symIdent pre k name
  dLow : ∀ p, γ.Dg p → ∃ k < s.next, ∃ nm, p.1 = symIdent pre k nm
  kf : KnownFunctional (fun p => γ.G p ∨ γ.Dg p)
  dead : ∀ o ∈ s.dead, ClosedObl o
  nodes : ∀ (i : Nat) n, s.nodes[i]? = some n → PointScoped pre γ.G s.next n.startSnap ∧
    ∀ o ∈ n.obls.toList, OblScoped pre γ.G s.next o
  tdG : ∀ d, TreeDef s.nodes d → ¬ SymIndexIn pre γ.G d.idx
  tdD : ∀ d, TreeDef s.nodes d → ∀ p ∈ LExpr.freeVars d.sym, γ.Dg p
  swf : γ.S.WF pre
  own : ∀ k, ((γ.own k).map (·.fork)).Nodup

/-- The scoping invariant of the state `s` for the ghost `γ`: `Glob`, and every path still to
    run keeps `LiveScoped` at the counter. -/
private def Inv (pre : String) (X : ScopeFix C) (s : DState C σ) (γ : SGhost) : Prop :=
  Glob pre X s γ ∧ ∀ x ∈ s.live, LiveScoped pre X s.next γ x.cfg x.st x.joins

/-- From `s` to `t`: for some ghost extending `γ` from `s`'s counter on, `t` has a counter no
    smaller and keeps the invariant. -/
private def SKept (pre : String) (X : ScopeFix C) (s t : DState C σ) (γ : SGhost) : Prop :=
  ∃ γ', SGhost.Ext pre s.next γ γ' ∧ s.next ≤ t.next ∧ Inv pre X t γ'

/-- `SKept` from a state to itself. -/
private theorem SKept.refl {pre : String} {X : ScopeFix C} {s : DState C σ} {γ : SGhost}
    (h : Inv pre X s γ) : SKept pre X s s γ :=
  ⟨γ, .refl _ _ _, Nat.le_refl _, h⟩

/-- A state with the counter of `s` that keeps the invariant is `SKept` from `s`. -/
private theorem SKept.of_inv {pre : String} {X : ScopeFix C} {s t : DState C σ} {γ : SGhost}
    (h : Inv pre X t γ) (hx : t.next = s.next) : SKept pre X s t γ :=
  ⟨γ, .refl _ _ _, Nat.le_of_eq hx.symm, h⟩

/-- `SKept` composes. -/
private theorem SKept.trans {pre : String} {X : ScopeFix C} {s t u : DState C σ} {γ : SGhost}
    (h₁ : SKept pre X s t γ)
    (h₂ : ∀ γ', SGhost.Ext pre s.next γ γ' → s.next ≤ t.next → Inv pre X t γ' →
      SKept pre X t u γ') :
    SKept pre X s u γ := by
  obtain ⟨γ1, e1, n1, i1⟩ := h₁
  obtain ⟨γ2, e2, n2, i2⟩ := h₂ γ1 e1 n1 i1
  exact ⟨γ2, e1.trans n1 e2, Nat.le_trans n1 n2, i2⟩

/-- `LiveScoped` carries over to a larger counter and an extended ghost. -/
private theorem LiveScoped.mono {pre : String} {X : ScopeFix C} {n n' : Nat} {γ γ' : SGhost} {c : C}
    {st : PathState} {js : List Join} (h : LiveScoped pre X n γ c st js) (hn : n ≤ n')
    (hE : SGhost.Ext pre n γ γ') : LiveScoped pre X n' γ' c st js where
  pin := h.pin
  cin := h.cin
  ch := fun x hx => hE.1 x (h.ch x hx)
  nx := Nat.le_trans h.nx hn
  df := h.df
  dg := fun d hd ⟨x, name, hx, hxe⟩ => by
    have hlt : d.idx < n := Nat.lt_of_lt_of_le (h.df.1 d hd).1 h.nx
    rcases hE.2.1 x hx with hx | ⟨k, name', hk, he⟩
    · exact h.dg d hd ⟨x, name, hx, hxe⟩
    · have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans he)
      omega
  dd := fun d hd p hp => hE.2.2.1 p (h.dd d hd p hp)
  pc := X.pcm _ _ _ hn h.pc
  sb := h.sb.mono hn
  tab := h.tab.mono hn hE.2.2.2.1
  cf := h.cf
  pg := h.pg
  ow := fun d hd J hJ hle => by
    have hlt : d.idx < n := Nat.lt_of_lt_of_le (h.df.1 d hd).1 h.nx
    rw [hE.2.2.2.2 _ hlt]
    exact h.ow d hd J hJ hle

/-- `LiveScoped` holds of some of the joins. -/
private theorem LiveScoped.joins {pre : String} {X : ScopeFix C} {n : Nat} {γ : SGhost} {c : C}
    {st : PathState} {js js' : List Join} (h : LiveScoped pre X n γ c st js)
    (hs : ∀ J ∈ js', J ∈ js) :
    LiveScoped pre X n γ c st js' :=
  { h with ow := fun d hd J hJ hle => h.ow d hd J (hs J hJ) hle }

/-- A path with `LiveScoped` is at a point scoped for `G` at the counter. -/
private theorem LiveScoped.pointScoped {pre : String} {X : ScopeFix C} {n : Nat} {γ : SGhost}
    {c : C} {st : PathState} {js : List Join} (h : LiveScoped pre X n γ c st js)
    (hB : NameSubset X.B γ.G) :
    PointScoped pre γ.G n st.snap := by
  have hkn : ∀ defs : List Def, NameSubset (KnownNames X.B st.choices defs)
      (fun x => γ.G x ∨ DefVars defs x) := by
    intro defs x hx
    rcases hx with hx | hx | hx
    · exact .inl (hB x hx)
    · exact .inl (h.ch x hx)
    · exact .inr hx
  exact ⟨fun p hp => (h.pin.pc p hp).mono (hkn _),
    fun newer d older he => ((h.pin.defs newer d older he).1).mono (hkn older),
    h.df.mono h.nx⟩

/-- `Glob` carries over to a state with the same tree up to status, the same counter and the
    same dead-branch obligations. -/
private theorem Glob.transfer {pre : String} {X : ScopeFix C} {s t : DState C σ} {γ : SGhost}
    (hn : Strip t.nodes s.nodes) (hx : t.next = s.next) (hd : t.dead = s.dead)
    (h : Glob pre X s γ) : Glob pre X t γ where
  bG := h.bG
  gLow := hx ▸ h.gLow
  dLow := hx ▸ h.dLow
  kf := h.kf
  dead := hd ▸ h.dead
  nodes := fun i n hi => by
    obtain ⟨m, hm, he⟩ := hn.get hi
    obtain ⟨-, h2', h3', -, -⟩ := strip_eq he
    rw [hx, ← h2', ← h3']
    exact h.nodes i m hm
  tdG := fun d hd => h.tdG d (hd.strip hn)
  tdD := fun d hd => h.tdD d (hd.strip hn)
  swf := h.swf
  own := h.own

/-- The invariant carries over to a state with the same tree up to status, the same counter,
    the same dead-branch obligations, and paths still to run each at the configuration and path
    state of one of `s`'s, with some of its joins. -/
private theorem Inv.transfer {pre : String} {X : ScopeFix C} {s t : DState C σ} {γ : SGhost}
    (hn : Strip t.nodes s.nodes) (hx : t.next = s.next) (hd : t.dead = s.dead)
    (hl : ∀ x ∈ t.live, ∃ y ∈ s.live, x.cfg = y.cfg ∧ x.st = y.st ∧ ∀ J ∈ x.joins, J ∈ y.joins)
    (h : Inv pre X s γ) : Inv pre X t γ := by
  refine ⟨h.1.transfer hn hx hd, fun x hx' => ?_⟩
  obtain ⟨y, hy, hc, hs, hj⟩ := hl x hx'
  rw [hx, hc, hs]
  exact (h.2 y hy).joins hj

/-! ## What the body gives -/

/-- What the body's steps and merges give the scoping of run `R` with the fixed parts `X`: its
    steps are `StepRels` and `StepKnown` for `In`, skip only closed checks, share one record of
    choices and add no definitions when they fork, and keep `Pc` with a table of symbols
    (`StepSemS`); merging keeps `Pc` (`JoinFresh`); steps keep `ChoicesFrom` and `PcGround`; and
    a merge of two paths in one table keeps `PathIn`, `In`, `ChoicesFrom` and `PcGround`. -/
private structure Hyp (R : Run scfg C σ) (X : ScopeFix C) : Prop where
  rels : StepRels R.sh
  kn : StepKnown R.sh X.In
  sk : ∀ k outs, ∀ o ∈ R.sh.skippedObls k outs, ClosedObl o
  fs : StepForkShared R.sh
  jf : JoinFresh R.sh X.Pc
  sem : StepSemS R.sh X.n0 (fun n c st => X.Pc c n ∧ StateBelow scfg.pre n st)
    (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => False)
  gr : ∀ fuel (k : C) (st : PathState) seed, PathIn scfg.pre X.B st →
    X.In X.F (PathKnown X.B st) k → X.n0 ≤ seed → ChoicesFrom scfg.pre X.n0 st.choices →
    PcGround X.F st.pc → ∀ o ∈ R.sh.step fuel k scfg (stepInput R.sh k st seed),
      ChoicesFrom scfg.pre X.n0 o.2.choices ∧ PcGround X.F o.2.pc
  mg : ∀ (j : Join) (n : Nat) (a b m : Entry C σ) (dn u n' : Nat) (S : SymTable),
    mergeBranches R.sh j n a b = some (m, dn, u, n') → SymTableAt scfg.pre X.n0 n [a.st, b.st] S →
    PathIn scfg.pre X.B a.st → PathIn scfg.pre X.B b.st →
    X.In X.F (PathKnown X.B a.st) a.cfg → X.In X.F (PathKnown X.B b.st) b.cfg →
    a.st.next ≤ n → b.st.next ≤ n →
    ChoicesFrom scfg.pre X.n0 a.st.choices → ChoicesFrom scfg.pre X.n0 b.st.choices →
    PcGround X.F a.st.pc → PcGround X.F b.st.pc →
    PathIn scfg.pre X.B m.st ∧ X.In X.F (PathKnown X.B m.st) m.cfg ∧
      ChoicesFrom scfg.pre X.n0 m.st.choices ∧ PcGround X.F m.st.pc

/-! ## A merge's definitions -/

/-- The definitions of a merge are `DefForm` the counter after it: the new ones, created from
    the counter `n` on, then the branches' merged ones, whose own definitions at the fork `j`
    are at different indices. -/
private theorem defForm_merge {pre : String} {n n' na nb : Nat} {j : Join} {nd da db : List Def}
    (hc : DefsCreated pre n nd n') (ha : DefForm pre na da) (hb : DefForm pre nb db)
    (hna : na ≤ n) (hnb : nb ≤ n) (hfk : da.dropWhile j.ownDef = db.dropWhile j.ownDef)
    (hdisj : ∀ d ∈ da, ∀ d' ∈ db, j.baseNext ≤ d.idx → j.baseNext ≤ d'.idx → d.idx ≠ d'.idx) :
    DefForm pre n' (nd ++ mergeDefs j da db) := by
  have hnn := hc.le
  have hlo : ∀ d ∈ mergeDefs j da db, d.idx < n := by
    intro d hd
    rcases mem_mergeDefs hd with hd | hd
    · exact Nat.lt_of_lt_of_le (ha.1 d hd).1 hna
    · exact Nat.lt_of_lt_of_le (hb.1 d hd).1 hnb
  refine ⟨fun d hd => ?_, ?_⟩
  · rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨-, h2, h3, -⟩ := DefsCreated.mem hc hd
      exact ⟨h2, h3⟩
    · refine ⟨Nat.lt_of_lt_of_le (hlo d hd) hnn, ?_⟩
      rcases mem_mergeDefs hd with hd | hd
      · exact (ha.1 d hd).2
      · exact (hb.1 d hd).2
  rw [List.map_append, List.nodup_append]
  refine ⟨DefsCreated.idx_nodup hc, ?_, fun x hx y hy hxy => ?_⟩
  · have hda : ((da.takeWhile j.ownDef ++ da.dropWhile j.ownDef).map (·.idx)).Nodup := by
      rw [List.takeWhile_append_dropWhile]; exact ha.2
    have hdb : ((db.takeWhile j.ownDef ++ db.dropWhile j.ownDef).map (·.idx)).Nodup := by
      rw [List.takeWhile_append_dropWhile]; exact hb.2
    unfold mergeDefs
    rw [List.append_assoc, List.map_append, List.nodup_append]
    rw [List.map_append, List.nodup_append] at hdb
    refine ⟨hdb.1, hda, fun x hx y hy hxy => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hy
    have hown : j.baseNext ≤ d.idx := by
      have := List.all_eq_true.1 List.all_takeWhile d hd
      simpa [Join.ownDef] using this
    rcases List.mem_append.1 hd' with hd' | hd'
    · have hown' : j.baseNext ≤ d'.idx := by
        have := List.all_eq_true.1 List.all_takeWhile d' hd'
        simpa [Join.ownDef] using this
      exact hdisj d' ((List.takeWhile_sublist _).subset hd') d
        ((List.takeWhile_sublist _).subset hd) hown' hown hxy.symm
    · rw [hfk] at hd'
      exact hdb.2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem hd') hxy
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hy
    have h1 := (DefsCreated.mem hc hd).1
    have h2 := hlo d' hd'
    omega

/-! ## Placing paths -/

/-- Adding a path with `LiveScoped` to the worklist keeps the invariant. -/
private theorem Inv.push {pre : String} {X : ScopeFix C} {s : DState C σ} {e : Entry C σ}
    {γ : SGhost} (h : Inv pre X s γ) (he : LiveScoped pre X s.next γ e.cfg e.st e.joins) :
    Inv pre X { s with work := e :: s.work } γ := by
  refine ⟨Glob.transfer (s := s) (Strip.refl _) rfl rfl h.1, fun x hx => ?_⟩
  simp only [DState.live, List.mem_append, List.mem_cons] at hx
  rcases hx with (rfl | hx) | hx
  · exact he
  · exact h.2 x (by simp [DState.live, hx])
  · exact h.2 x (by simp [DState.live, hx])

/-- Folding a placement that is `SKept` for every path it places, with `LiveScoped` for the joins
    `it` gives, is `SKept`. -/
private theorem foldl_kept {pre : String} {X : ScopeFix C}
    {gf : DState C σ → Entry C σ → DState C σ} {it : Entry C σ → List Join × Nat}
    (hg : ∀ s e L Gs γ, JW s (it e :: L) Gs → Inv pre X s γ →
      LiveScoped pre X s.next γ e.cfg e.st (it e).1 → SKept pre X s (gf s e) γ)
    (hgj : PlaceJ gf it) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ) (L : List (List Join × Nat))
      (Gs : List (List Join)) (γ : SGhost), JW s (ps.map it ++ L) Gs → Inv pre X s γ →
      (∀ p ∈ ps, LiveScoped pre X s.next γ p.cfg p.st (it p).1) → SKept pre X s (ps.foldl gf s) γ
  | [], _, _, _, _, _, hI, _ => .refl hI
  | p :: ps, s, L, Gs, γ, hJ, hI, hps => by
    have hJ1 := (hgj s p _ Gs hJ).1
    exact (hg s p (ps.map it ++ L) Gs γ hJ hI (hps p List.mem_cons_self)).trans
      fun γ' hE hn hI' => foldl_kept hg hgj ps (gf s p) L Gs γ' hJ1 hI' (fun q hq =>
        (hps q (List.mem_cons_of_mem _ hq)).mono hn hE)

/-- The joins of a path still to run name distinct forks. -/
private theorem jw_nodup_live {s : DState C σ} {L : List (List Join × Nat)}
    {Gs : List (List Join)} (hJ : JW s L Gs) {x : Entry C σ} (hx : x ∈ s.live) :
    (x.joins.map (·.fork)).Nodup :=
  hJ.nodup x.joins (by
    simp only [List.map_append, List.mem_append, List.map_map, DState.items]
    exact .inl (.inl (List.mem_map.2 ⟨x, hx, rfl⟩)))

/-! ## A merge -/

/-- A node of the tree after a merge is a node of the tree before it, with its start and
    obligations, or the merged path's node, starting at its point with no obligations. -/
private theorem joined_node {s : DState C σ} {f : Nat} {jp : Join} {a b m : Entry C σ}
    {u n' : Nat} (hjl : jp.node < s.nodes.size) {i : Nat} {n : Node}
    (h : (joinedState s f jp a b m u n').nodes[i]? = some n) :
    (∃ n0, s.nodes[i]? = some n0 ∧ n.startSnap = n0.startSnap ∧ n.obls = n0.obls) ∨
      (n.startSnap = m.st.snap ∧ n.obls = #[]) := by
  let nd : Node := { parent := none, cond := none, startPc := m.st.pc, startDefs := m.st.defs }
  have hS : Strip (joinedState s f jp a b m u n').nodes
      ((s.nodes.push nd).modify jp.node fun n => { n with cont := some s.nodes.size }) :=
    Strip.modify_cont ((strip_setJoined _ _ _).trans (strip_setJoined _ _ _)) _ _
  obtain ⟨m', hm', he⟩ := hS.get h
  obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
  by_cases hlt : i < s.nodes.size
  · obtain ⟨n0, hn0⟩ : ∃ n0, s.nodes[i]? = some n0 := ⟨_, Array.getElem?_eq_getElem hlt⟩
    obtain ⟨m0, hm0, -, hs0, ho0⟩ := (ptsKept_cont_push s.nodes jp.node (nd := nd) rfl).1 i n0 hn0
    rw [hm'] at hm0
    cases hm0
    exact .inl ⟨n0, hn0, h2.symm.trans hs0, h3.symm.trans ho0⟩
  · have hi := (Array.getElem?_eq_some_iff.1 hm').1
    simp only [Array.size_modify, Array.size_push] at hi
    obtain rfl : i = s.nodes.size := by omega
    have hatn : ((s.nodes.push nd).modify jp.node
        fun n => { n with cont := some s.nodes.size })[s.nodes.size]? = some nd := by
      simp only [Array.getElem?_modify, Array.getElem?_push,
        show ¬ jp.node = s.nodes.size by omega, ↓reduceIte]
    rw [hatn] at hm'
    cases hm'
    exact .inr ⟨h2.symm, h3.symm⟩

/-- **A merge keeps the invariant.** Merging the two paths `a` and `b` waiting at fork `f` (with
    join `jp`) into `m` from a state with the invariant gives, for some ghost extending `γ` from
    the counter on, the invariant of the state after the merge, and `LiveScoped` of `m` there. -/
private theorem merge_inv {R : Run scfg C σ} {X : ScopeFix C} (H : Hyp R X) {s : DState C σ}
    {f : Nat} {jp : Join} {a b m : Entry C σ} {dn u n' : Nat} {L : List (List Join × Nat)}
    {Gs : List (List Join)} {γ : SGhost} (hJ : JW s L Gs) (hI : Inv scfg.pre X s γ)
    (hab2 : s.waiting[f]?.getD [] = [a, b] ∨ s.waiting[f]?.getD [] = [b, a])
    (hjp' : a.joins.head? = some jp ∨ b.joins.head? = some jp)
    (hsd : ∃ ja jb, a.joins.head? = some ja ∧ b.joins.head? = some jb ∧ ja.side = true ∧
      jb.side = false)
    (hmb : mergeBranches R.sh jp s.next a b = some (m, dn, u, n')) :
    ∃ γ', SGhost.Ext scfg.pre s.next γ γ' ∧ s.next ≤ n' ∧
      Inv scfg.pre X (joinedState s f jp a b m u n') γ' ∧
      LiveScoped scfg.pre X n' γ' m.cfg m.st m.joins := by
  obtain ⟨hG, hL⟩ := hI
  obtain ⟨ja, jb, r, ha, hb, hjab, hsa, hsb, hjp⟩ := jw_mergeJoins hJ hab2 hjp' hsd
  have hwa : a ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
  have hwb : b ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
  have hla := mem_live_of_waiting hwa
  have hlb := mem_live_of_waiting hwb
  have hPa := hL a hla
  have hPb := hL b hlb
  obtain ⟨nd, hnd, hc⟩ := mergeBranches_defs H.jf hmb ⟨hPa.pc, hPa.sb⟩ ⟨hPb.pc, hPb.sb⟩
  obtain ⟨hnn, hmn⟩ := mergeBranches_next hmb
  have hch := mergeBranches_choices hmb
  have hfk := mergeBranches_forkBase hmb
  have hja := mergeBranches_joins hmb
  have hfr := mergeBranches_fresh X.pcm H.jf hmb ⟨hPa.pc, hPa.sb⟩ ⟨hPb.pc, hPb.sb⟩
  -- The branches are in one table, and the merged path in its extension.
  have hSab : SymTableAt scfg.pre X.n0 s.next [a.st, b.st] γ.S := ⟨hG.swf, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hPa.tab
    · exact hPb.tab⟩
  obtain ⟨hent, hinv⟩ :=
    tableInv_merge hG.swf.1 hPa.tab.1 hPa.tab.2.1 hPb.tab.1 hPb.tab.2.1 hnd hc hch
  have hwf : (extendSym scfg.pre γ.S s.next nd []).WF scfg.pre :=
    extendSym_wf hG.swf hc fun _ _ _ _ _ hm => by cases hm
  have hE : ∀ i < s.next, (extendSym scfg.pre γ.S s.next nd []).defs i = γ.S.defs i ∧
      (extendSym scfg.pre γ.S s.next nd []).chs i = γ.S.chs i := fun i hi => extendSym_below hi
  have hat : TableAt scfg.pre X.n0 n' (extendSym scfg.pre γ.S s.next nd []) m.st := by
    refine ⟨hent, hinv, fun k x hk hk0 => ?_⟩
    rw [hch] at hk
    have hb' : k < s.next ∧ γ.S.chs k = some x := by
      rcases choiceSymAt_mergeChoices hk with hk | hk
      · exact hPa.tab.2.2 k x hk hk0
      · exact hPb.tab.2.2 k x hk hk0
    exact ⟨Nat.lt_of_lt_of_le hb'.1 hnn, (hE k hb'.1).2.trans hb'.2⟩
  obtain ⟨hmP, hmIn, hmCF, hmPG⟩ := H.mg jp s.next a b m dn u n' γ.S hmb hSab hPa.pin hPb.pin
    hPa.cin hPb.cin hPa.nx hPb.nx hPa.cf hPb.cf hPa.pg hPb.pg
  -- The branches' own definitions were created on different sides of the fork.
  have hjb : ja.baseNext = jb.baseNext ∧ ja.fork = jb.fork ∧ ja.node = jb.node := by
    have h1 := congrArg Join.baseNext hjab
    have h2 := congrArg Join.fork hjab
    have h3 := congrArg Join.node hjab
    exact ⟨h1, h2, h3⟩
  have hjpb : jp.baseNext = ja.baseNext ∧ jp.node = ja.node := by
    rcases hjp with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨hjb.1.symm, hjb.2.2.symm⟩
  have hdisj : ∀ d ∈ a.st.defs, ∀ d' ∈ b.st.defs, jp.baseNext ≤ d.idx → jp.baseNext ≤ d'.idx →
      d.idx ≠ d'.idx := by
    intro d hd d' hd' h1 h2 heq
    have ha' := hPa.ow d hd ja (by rw [ha]; exact List.mem_cons_self)
      (by rw [← hjpb.1]; exact h1)
    have hb' := hPb.ow d' hd' jb (by rw [hb]; exact List.mem_cons_self)
      (by rw [← hjb.1, ← hjpb.1]; exact h2)
    rw [← heq] at hb'
    have := List.nodup_map_injOn (hG.own d.idx) ha' hb' hjb.2.1
    rw [this] at hsa
    rw [hsa] at hsb
    cases hsb
  have hdf : DefForm scfg.pre n' m.st.defs := by
    rw [hnd]; exact defForm_merge hc hPa.df hPb.df hPa.nx hPb.nx hfk.1 hdisj
  have hndm : ∀ d ∈ nd, s.next ≤ d.idx ∧ d.idx < n' ∧
      ∃ ty name, d.sym = mkSym scfg.pre d.idx ty name := fun d hd =>
    let h := DefsCreated.mem hc hd; ⟨h.1, h.2.1, h.2.2.1⟩
  have hmd : ∀ d ∈ m.st.defs, d ∈ nd ∨ d ∈ a.st.defs ∨ d ∈ b.st.defs := by
    intro d hd
    rw [hnd] at hd
    rcases List.mem_append.1 hd with h | h
    · exact .inl h
    · exact .inr (mem_mergeDefs h)
  let γ' : SGhost := { G := γ.G, Dg := fun p => γ.Dg p ∨ DefVars nd p,
                       S := extendSym scfg.pre γ.S s.next nd [],
                       own := fun k => if s.next ≤ k then r else γ.own k }
  have hEx : SGhost.Ext scfg.pre s.next γ γ' :=
    ⟨fun _ h => h, fun _ h => .inl h, fun _ h => .inl h, hE, fun i hi => by
      show (if s.next ≤ i then r else γ.own i) = γ.own i
      simp only [show ¬ s.next ≤ i by omega, ↓reduceIte]⟩
  have hPm : LiveScoped scfg.pre X n' γ' m.cfg m.st m.joins := {
    pin := hmP
    cin := hmIn
    ch := fun x ⟨e', he', hv⟩ => by
      rw [hch] at he'
      rcases choiceHas_mergeChoices he' with h | h
      · exact hPa.ch x ⟨e', h, hv⟩
      · exact hPb.ch x ⟨e', h, hv⟩
    nx := Nat.le_of_eq hmn
    df := by rw [hmn]; exact hdf
    dg := fun d hd => by
      rcases hmd d hd with h | h | h
      · intro ⟨x, name, hx, hxe⟩
        obtain ⟨k, hk, name', he⟩ := hG.gLow x hx
        have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans he)
        have := (hndm d h).1
        omega
      · exact hPa.dg d h
      · exact hPb.dg d h
    dd := fun d hd p hp => by
      rcases hmd d hd with h | h | h
      · exact .inr ⟨d, h, hp⟩
      · exact .inl (hPa.dd d h p hp)
      · exact .inl (hPb.dd d h p hp)
    pc := hfr.2.1
    sb := hfr.2.2
    tab := hat
    cf := hmCF
    pg := hmPG
    ow := fun d hd J hJ hle => by
      rw [hja, ha] at hJ
      simp only [List.drop_one, List.tail_cons] at hJ
      show J ∈ (if s.next ≤ d.idx then r else γ.own d.idx)
      rcases hmd d hd with h | h | h
      · simp only [(hndm d h).1, ↓reduceIte]; exact hJ
      · have hlt : d.idx < s.next := Nat.lt_of_lt_of_le (hPa.df.1 d h).1 hPa.nx
        simp only [show ¬ s.next ≤ d.idx by omega, ↓reduceIte]
        exact hPa.ow d h J (by rw [ha]; exact List.mem_cons_of_mem _ hJ) hle
      · have hlt : d.idx < s.next := Nat.lt_of_lt_of_le (hPb.df.1 d h).1 hPb.nx
        simp only [show ¬ s.next ≤ d.idx by omega, ↓reduceIte]
        exact hPb.ow d h J (by rw [hb]; exact List.mem_cons_of_mem _ hJ) hle }
  -- The fork node is a node of the tree.
  have hjl : jp.node < s.nodes.size := by
    have hjn := hJ.jnodes a.joins (by
      simp only [List.map_append, List.mem_append, List.map_map, DState.items]
      exact .inl (.inl (List.mem_map.2 ⟨a, hla, rfl⟩))) ja (by simp [ha])
    rw [hjpb.2]; exact hjn.1
  -- A name of `G` or `Dg` is at an index below the counter.
  have hlow : ∀ q, (γ.G q ∨ γ.Dg q) → ∃ k < s.next, ∃ nm, q.1 = symIdent scfg.pre k nm := by
    intro q hq
    rcases hq with hq | hq
    · exact hG.gLow q hq
    · exact hG.dLow q hq
  -- A name of `G` or the new `Dg` is one of `G` or `Dg`, or one the merged path knows at an
  -- index from the counter on.
  have hnew : ∀ q, (γ.G q ∨ γ'.Dg q) → (γ.G q ∨ γ.Dg q) ∨ PathKnown X.B m.st q ∧
      ∃ k, s.next ≤ k ∧ ∃ nm, q.1 = symIdent scfg.pre k nm := by
    intro q hq
    rcases hq with hq | hq | ⟨d, hd, hq⟩
    · exact .inl (.inl hq)
    · exact .inl (.inr hq)
    · obtain ⟨h1, -, ty, nm, hsy⟩ := hndm d hd
      have hmem : d ∈ m.st.defs := by rw [hnd]; exact List.mem_append_left _ hd
      refine .inr ⟨Or.inr (Or.inr ⟨d, hmem, hq⟩), d.idx, h1, nm, ?_⟩
      rw [hsy] at hq
      exact freeVars_mkSym hq
  refine ⟨γ', hEx, hnn, ⟨{
    bG := hG.bG
    gLow := fun x hx => by
      obtain ⟨k, hk, nm, h⟩ := hG.gLow x hx
      exact ⟨k, Nat.lt_of_lt_of_le hk hnn, nm, h⟩
    dLow := fun p hp => by
      rcases hp with hp | ⟨d, hd, hp⟩
      · obtain ⟨k, hk, nm, h⟩ := hG.dLow p hp
        exact ⟨k, Nat.lt_of_lt_of_le hk hnn, nm, h⟩
      · obtain ⟨-, h2, ty, nm, hsy⟩ := hndm d hd
        rw [hsy] at hp
        exact ⟨d.idx, h2, nm, freeVars_mkSym hp⟩
    kf := by
      refine ⟨fun x t t' h1 h2 => ?_, fun q hq => ?_⟩
      · rcases hnew _ h1 with h1 | ⟨k1, n1, hk1, nm1, he1⟩ <;>
          rcases hnew _ h2 with h2 | ⟨k2, n2, hk2, nm2, he2⟩
        · exact hG.kf.1 x t t' h1 h2
        · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h1
          have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he2)
          omega
        · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h2
          have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he1)
          omega
        · exact hmP.kfun.1 x t t' k1 k2
      · rcases hnew _ hq with h | ⟨h, -⟩
        · exact hG.kf.2 q h
        · exact hmP.kfun.2 q h
    dead := hG.dead
    nodes := fun i n hi => by
      rcases joined_node hjl hi with ⟨n0, hn0, hs0, ho0⟩ | ⟨hs0, ho0⟩
      · obtain ⟨q1, q2⟩ := hG.nodes i n0 hn0
        rw [hs0, ho0]
        exact ⟨q1.mono (fun _ h => h) hnn, fun o ho => (q2 o ho).mono (fun _ h => h) hnn⟩
      · rw [hs0, ho0]
        exact ⟨hPm.pointScoped hG.bG, fun o ho => by simp at ho⟩
    tdG := fun d ⟨i, n, hi, hdn⟩ => by
      rcases joined_node hjl hi with ⟨n0, hn0, hs0, ho0⟩ | ⟨hs0, ho0⟩
      · have h2 : n.startDefs = n0.startDefs := congrArg Prod.snd hs0
        rw [h2, ho0] at hdn
        exact hG.tdG d ⟨i, n0, hn0, hdn⟩
      · have h2 : n.startDefs = m.st.defs := congrArg Prod.snd hs0
        rw [h2, ho0] at hdn
        rcases hdn with hdn | ⟨o, ho, -⟩
        · exact hPm.dg d hdn
        · simp at ho
    tdD := fun d ⟨i, n, hi, hdn⟩ => by
      rcases joined_node hjl hi with ⟨n0, hn0, hs0, ho0⟩ | ⟨hs0, ho0⟩
      · have h2 : n.startDefs = n0.startDefs := congrArg Prod.snd hs0
        rw [h2, ho0] at hdn
        exact fun p hp => .inl (hG.tdD d ⟨i, n0, hn0, hdn⟩ p hp)
      · have h2 : n.startDefs = m.st.defs := congrArg Prod.snd hs0
        rw [h2, ho0] at hdn
        rcases hdn with hdn | ⟨o, ho, -⟩
        · exact hPm.dd d hdn
        · simp at ho
    swf := hwf
    own := fun k => by
      show ((if s.next ≤ k then r else γ.own k).map (·.fork)).Nodup
      split
      · have h := jw_nodup_live hJ hla
        rw [ha, List.map_cons] at h
        exact (List.nodup_cons.1 h).2
      · exact hG.own k }, fun x hx => (hL x (live_of_clearFork s f 0 x hx)).mono hnn hEx⟩, hPm⟩

/-! ## Placing paths -/

/-- **Placing a path keeps the invariant** (`SKept`), for a path with `LiveScoped`, and so does
    letting a fork's paths continue, merged or not. -/
private theorem loopKeeps_sc {R : Run scfg C σ} {X : ScopeFix C} (H : Hyp R X) :
    LoopKeeps R (fun s e t => ∀ L Gs γ, JW s (e.item :: L) Gs → Inv scfg.pre X s γ →
        LiveScoped scfg.pre X s.next γ e.cfg e.st e.joins → SKept scfg.pre X s t γ)
      (fun s t => ∀ L Gs γ, JW s L Gs → Inv scfg.pre X s γ → SKept scfg.pre X s t γ) where
  push _ _ _ _ _ _ _ hI he := .of_inv (hI.push he) rfl
  pushNoJoins _ e _ _ _ _ hI he :=
    .of_inv (Inv.push (e := { e with joins := [] }) hI (he.joins fun _ h => by simp at h)) rfl
  wait s e j js t hj _ hJn L Gs γ hJ hI he := by
    have hjf : j.fork < s.waiting.size :=
      hJ.forks e.joins (by simp [Entry.item]) j (by simp [hj])
    have hI1 : Inv scfg.pre X
        { s with waiting := s.waiting.modify j.fork (· ++ [e]),
                 waitingCount := s.waitingCount + 1 } γ := by
      refine ⟨Glob.transfer (s := s) (Strip.refl _) rfl rfl hI.1, fun x hx => ?_⟩
      simp only [DState.live, List.mem_append, Array.toList_modify] at hx
      rw [List.mem_flatten_modify_append (by simpa using hjf)] at hx
      rcases hx with hx | hx | rfl
      · exact hI.2 x (by simp [DState.live, hx])
      · exact hI.2 x (by simp [DState.live, hx])
      · exact he
    exact hJn L Gs γ (jw_wait hJ hjf hj rfl) hI1
  pass s e j js n u hj _ _ hJn hP L Gs γ hJ hI he := by
    have hJ1 := jw_pass hj hJ
    have hI0 : Inv scfg.pre X { s with inBranches := s.inBranches.modify j.fork (· - 1) } γ :=
      ⟨Glob.transfer (s := s) (Strip.refl _) rfl rfl hI.1, hI.2⟩
    have hJ2 := (joinBranchesF_jw (R := R) (n + 1) _ j.fork _ Gs hJ1).1
    exact (hJn _ Gs γ hJ1 hI0).trans fun γ' hE hn hI' =>
      hP L Gs γ' hJ2 hI' ((he.joins fun J hJm => by rw [hj]; exact List.mem_cons_of_mem _ hJm).mono
        hn hE)
  stay _ _ _ _ _ hI := .refl hI
  release s f n r hlen hP L Gs γ hJ hI := by
    have hJ1 := jw_release (s.waitingCount - (s.waiting[f]?.getD []).length) hJ hlen
    have hI1 : Inv scfg.pre X
        { s with waiting := s.waiting.set! f [],
                 waitingCount := s.waitingCount - (s.waiting[f]?.getD []).length,
                 inBranches := s.inBranches.set! f 0, mergesRefused := r } γ :=
      Inv.transfer (s := s) (Strip.refl _) rfl rfl (fun x hx =>
        ⟨x, live_of_clearFork s f 0 x hx, rfl, rfl, fun _ h => h⟩) hI
    refine foldl_kept (gf := fun t p => placeF R n t { p with joins := p.joins.drop 1 })
      (fun t e L G γ h hI' he' => hP t { e with joins := e.joins.drop 1 } L G γ h hI' he')
      (fun t e L G h => placeF_jw n t { e with joins := e.joins.drop 1 } L G h) _ _ L Gs γ ?_ hI1
      (fun p hp => (hI.2 p (mem_live_of_waiting hp)).joins fun J hJm => List.mem_of_mem_drop hJm)
    exact hJ1
  merge s f n jp a b m d u n' hlen hab2 hjp' hsd _ hmb hP L Gs γ hJ hI := by
    obtain ⟨γ', hEx, hnn, hI1, hPm⟩ := merge_inv (Gs := Gs) H hJ hI hab2 hjp' hsd hmb
    have hja := mergeBranches_joins hmb
    have hJm : JW (joinedState s f jp a b m u n') ((joinedEntry R s jp a b m).item :: L) Gs := by
      show JW _ ((m.joins, s.nodes.size) :: L) Gs
      rw [hja]
      exact jw_merge (k := 0) hJ hlen hab2 hjp' _ rfl rfl _ rfl rfl rfl
        (by simp only [joinedState, hja])
    obtain ⟨γ'', e2, n2, i2⟩ := hP _ _ L Gs γ' hJm hI1 hPm
    exact ⟨γ'', hEx.trans hnn e2, Nat.le_trans hnn n2, i2⟩

/-! ## The loop's invariant -/

/-- The scoping as an invariant of the explorer's loop, with the ghost `SGhost`: `Inv`, the
    unfolded `SKept`, and `LiveScoped` at the state's counter. -/
private def scInv (pre : String) (X : ScopeFix C) : LoopInv C σ SGhost where
  I γ s := Inv pre X s γ
  K γ s γ' t := SGhost.Ext pre s.next γ γ' ∧ s.next ≤ t.next ∧ Inv pre X t γ'
  Pe γ s _ c st js := LiveScoped pre X s.next γ c st js
  refl h := ⟨.refl _ _ _, Nat.le_refl _, h⟩
  trans h₁ h₂ := ⟨SGhost.Ext.trans h₁.2.1 h₁.1 h₂.1, Nat.le_trans h₁.2.1 h₂.2.1, h₂.2.2⟩
  inv h := h.2.2
  pe_mono h hp := LiveScoped.mono hp h.2.1 h.1
  transfer h hn hx hd hl := ⟨.refl _ _ _, Nat.le_of_eq hx.symm,
    Inv.transfer hn hx hd (fun x hm => ⟨x, hl x hm, rfl, rfl, fun _ h => h⟩) h⟩

/-- Placing a path with `LiveScoped`, and letting a fork's paths continue, are `SKept`. -/
private theorem scInv_keeps {R : Run scfg C σ} {X : ScopeFix C} (H : Hyp R X) :
    (scInv (σ := σ) scfg.pre X).Keeps R :=
  ⟨fun n s e L Gs γ hJ hI he => placeF_keeps (loopKeeps_sc H) n s e L Gs γ hJ hI he,
    fun n s f L Gs γ hJ hI => joinBranchesF_keeps (loopKeeps_sc H) n s f L Gs γ hJ hI⟩

/-! ## A step -/

/-- **Advancing a path keeps the invariant** (`SKept`), for a path being placed (`JW`) with
    `LiveScoped`. -/
private theorem stepPath_sc {R : Run scfg C σ} {X : ScopeFix C} (H : Hyp R X) (s : DState C σ)
    (e : Entry C σ) (L : List (List Join × Nat)) (Gs : List (List Join)) (γ : SGhost)
    (hJ : JW s (e.item :: L) Gs) (hI : Inv scfg.pre X s γ)
    (he : LiveScoped scfg.pre X s.next γ e.cfg e.st e.joins) :
    SKept scfg.pre X s (stepPath R s e) γ := by
  obtain ⟨hG, hL⟩ := hI
  cases hend : R.sh.ended e.cfg with
  | some status =>
    unfold stepPath
    rw [hend]
    exact (scInv scfg.pre X).endPath (scInv_keeps H) s e _ L Gs γ hJ ⟨hG, hL⟩
  | none =>
  unfold stepPath
  rw [hend]
  dsimp only
  split
  · exact (scInv scfg.pre X).endPath (scInv_keeps H) s e _ L Gs γ hJ ⟨hG, hL⟩
  rename_i b _
  -- The table of symbols, kept by the step.
  have hX := symTableProps_stepClosed (scfg := scfg) (C := C) (σ := σ) (pol := R.pol)
    (hJ := fun _ => H.jf) (n0 := X.n0)
    (hBm := fun n n' c st hnn h => ⟨X.pcm _ _ _ hnn h.1, h.2.mono hnn⟩)
    (hBf := fun _ _ _ h => h) (hWl := fun _ _ _ _ _ _ _ _ _ _ w => w)
    (hmerge := fun _ _ _ _ _ _ _ _ _ _ _ _ h _ ha hb _ _ =>
      ⟨(mergeBranches_fresh X.pcm H.jf h ha hb).2, fun _ hw => by
        rcases hw with hw | hw <;> exact hw.elim⟩) H.fs H.sem
  obtain ⟨g', hEg, hQ, -⟩ := hX s.next ⟨γ.S, hG.swf⟩ e.cfg e.st ⟨⟨he.pc, he.sb⟩, he.tab⟩ hend
    (b + 1)
  generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next) = outs
    at hQ ⊢
  split
  · exact (scInv scfg.pre X).endPath (scInv_keeps H) s e _ L Gs γ hJ ⟨hG, hL⟩
  rename_i hne
  have hne' : outs ≠ [] := fun h => hne (by rw [h]; rfl)
  -- The step's facts, from a start with the path's choices, definitions and condition.
  have hrel : ∀ (Rl : PathState → PathState → Prop) [StepRel scfg Rl],
      ∀ o ∈ outs, Rl (stepInput R.sh e.cfg e.st s.next) o.2 := by
    intro Rl _
    rw [← houts]
    exact (H.rels (b + 1) e.cfg _).1 Rl
  have hagree : ∀ o ∈ outs, ∀ o' ∈ outs,
      o.2.choices = o'.2.choices ∧ o.2.defs = o'.2.defs := by
    rw [← houts]
    exact (H.rels (b + 1) e.cfg _).2
  have hK : ∀ o ∈ outs, PathIn scfg.pre X.B o.2 ∧
      (∀ k', o.1 = .ok k' → X.In X.F (PathKnown X.B o.2) k') := by
    intro o ho
    rw [← houts] at ho
    exact H.kn X.F X.B (b + 1) e.cfg e.st s.next he.nx he.cin he.pin o ho
  have hgr : ∀ o ∈ outs, ChoicesFrom scfg.pre X.n0 o.2.choices ∧ PcGround X.F o.2.pc := by
    intro o ho
    rw [← houts] at ho
    exact H.gr (b + 1) e.cfg e.st s.next he.pin he.cin he.tab.2.1.1 he.cf he.pg o ho
  have hfs : outs.length = 1 ∨ ∀ o ∈ outs, o.2.defs = e.st.defs := by
    have := H.fs (b + 1) e.cfg (stepInput R.sh e.cfg e.st s.next)
    rw [houts] at this
    exact this.imp id And.left
  have hsn : (stepInput R.sh e.cfg e.st s.next).next = s.next := rfl
  have hCr := hrel (CounterGrows scfg.pre)
  have hGr := hrel Grows
  have hCS := hrel ChSuf
  have hD0 : DefForm scfg.pre s.next e.st.defs := he.df.mono he.nx
  have hcr : ∀ o ∈ outs, _ := fun o ho => cr_facts (hCr o ho) hD0
  -- The obligations a step records.
  have hob : ∀ o ∈ outs, ∀ ob ∈ o.2.segment, OblIn scfg.pre X.B ob ∧
      ob.choices <:+ o.2.choices ∧ ob.defs <:+ o.2.defs := by
    intro o ho ob hob
    refine ⟨(hK o ho).1.segment ob hob, (hCS o ho).1 (fun _ h => by cases h) ob hob, ?_⟩
    obtain ⟨new, h1, h2⟩ := hGr o ho
    have : o.2.segment = new := by rw [h1]; exact List.append_nil _
    rw [this] at hob
    exact (h2.mem_ext ob hob).2
  let G' : NameSet := fun x => γ.G x ∨ ∃ o ∈ outs, ChVars o.2.choices x
  have hGG : NameSubset γ.G G' := fun x h => Or.inl h
  -- A havoc name of `G'` is one of `G`, or a symbol a step's outcome drew.
  have hGo : ∀ x, G' x → γ.G x ∨ ∃ o ∈ outs, ∃ k name, s.next ≤ k ∧ k < o.2.next ∧
      x.1 = symIdent scfg.pre k name ∧ ∀ d ∈ o.2.defs, d.idx ≠ k := by
    intro x hx
    rcases hx with hx | ⟨o, ho, hx⟩
    · exact Or.inl hx
    · rcases (hcr o ho).2.2 x hx with h | ⟨k, name, h1, h2, h3, h4⟩
      · exact Or.inl (he.ch x h)
      · exact Or.inr ⟨o, ho, k, name, h1, h2, h3, h4⟩
  -- An index below the counter not that of a symbol in `G` is not that of one in `G'`.
  have hold : ∀ k, k < s.next → ¬ SymIndexIn scfg.pre γ.G k → ¬ SymIndexIn scfg.pre G' k := by
    intro k hk hng ⟨x, name, hx, hxe⟩
    rcases hGo x hx with h | ⟨o, ho, k', name', h1, -, h3, -⟩
    · exact hng ⟨x, name, h, hxe⟩
    · have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h3)
      omega
  -- No definition of an outcome has the index of a symbol in `G'`.
  have hdisj : ∀ o ∈ outs, ∀ d ∈ o.2.defs, ¬ SymIndexIn scfg.pre G' d.idx := by
    intro o ho d hd
    rcases (hcr o ho).2.1 d hd with hd0 | hge
    · exact hold _ (Nat.lt_of_lt_of_le (he.df.1 d hd0).1 he.nx) (he.dg d hd0)
    · intro ⟨x, name, hx, hxe⟩
      rcases hGo x hx with h | ⟨o', ho', k, name', h1, -, h3, h4⟩
      · obtain ⟨k', hk', name'', h'⟩ := hG.gLow x h
        have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h')
        omega
      · have hk := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h3)
        exact h4 d (by rw [← (hagree o ho o' ho').2]; exact hd) hk
  have hN := recordStep_next R s e outs
  obtain ⟨hon, hoj⟩ := openJoin_pts R.sh (recordStep R s e outs) e outs
  obtain ⟨hn3, -, hl3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
  have hd3 : (openJoin R.sh (recordStep R s e outs) e outs).1.dead =
      s.dead ++ R.sh.skippedObls e.cfg outs := by
    rw [openJoin_dead]
    rfl
  have hJ2 := jw_step R.sh (s := recordStep R s e outs) outs hne' hJ
  generalize openJoin R.sh (recordStep R s e outs) e outs = oj at hJ2 hon hoj hn3 hl3 hd3
  obtain ⟨s3, mkJoin⟩ := oj
  dsimp only at hJ2 hon hoj hn3 hl3 hd3 ⊢
  have hn3' : s3.nodes = s.nodes := hn3
  have hl3' : s3.live = s.live := hl3
  have hN3 : s.next ≤ s3.next ∧ ∀ x ∈ outs, x.2.next ≤ s3.next := by rw [hon]; exact hN
  obtain ⟨pc1, pc2⟩ := placeInTree_content s.nodes e outs
  rw [hn3'] at hJ2 ⊢
  generalize placeInTree s.nodes e outs = pt at pc1 pc2 hJ2
  obtain ⟨nodes, targets⟩ := pt
  dsimp only at pc1 pc2 hJ2 ⊢
  -- The names an outcome knows are in `G'` or its definitions'.
  have hkn : ∀ o ∈ outs, ∀ (chs : List Choice) (defs : List Def), chs <:+ o.2.choices →
      NameSubset (KnownNames X.B chs defs) (fun x => G' x ∨ DefVars defs x) := by
    intro o ho chs defs hc x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (Or.inl (hG.bG x hx))
    · obtain ⟨e', ⟨c', he', hce'⟩, hv⟩ := hx
      exact Or.inl (Or.inr ⟨o, ho, e', ⟨c', hc.subset he', hce'⟩, hv⟩)
    · exact Or.inr hx
  -- A new obligation is `OblScoped`.
  have hoblG : ∀ o ∈ outs, ∀ ob ∈ o.2.segment, OblScoped scfg.pre G' s3.next ob := by
    intro o ho ob hob'
    obtain ⟨⟨h1, h2, h3⟩, hc, hd⟩ := hob o ho ob hob'
    have hsub := hkn o ho ob.choices ob.defs hc
    exact ⟨⟨fun p hp => (h1 p hp).mono hsub,
      fun newer d older he' => ((h3 newer d older he').1).mono
        (hkn o ho ob.choices older hc),
      ((hcr o ho).1.suffix hd).mono (hN3.2 o ho)⟩, h2.mono hsub⟩
  -- An outcome's point is `PointScoped`.
  have hptG : ∀ o ∈ outs, PointScoped scfg.pre G' s3.next o.2.snap := by
    intro o ho
    have hp := (hK o ho).1
    exact ⟨fun p hp' => (hp.pc p hp').mono (hkn o ho _ _ (List.suffix_refl _)),
      fun newer d older he' => ((hp.defs newer d older he').1).mono
        (hkn o ho _ older (List.suffix_refl _)),
      (hcr o ho).1.mono (hN3.2 o ho)⟩
  let Dg' : NameSet := fun p => γ.Dg p ∨ ∃ o ∈ outs, DefVars o.2.defs p
  -- A name of `G'` or `Dg'` is one of `G` or `Dg`, or one an outcome knows at an index from
  -- the counter on.
  have hnew : ∀ q, (G' q ∨ Dg' q) → (γ.G q ∨ γ.Dg q) ∨ ∃ o ∈ outs, PathKnown X.B o.2 q ∧
      ∃ k, s.next ≤ k ∧ ∃ nm, q.1 = symIdent scfg.pre k nm := by
    intro q hq
    rcases hq with (hq | ⟨o, ho, hq⟩) | (hq | ⟨o, ho, ⟨d, hd, hq⟩⟩)
    · exact Or.inl (Or.inl hq)
    · rcases (hcr o ho).2.2 q hq with h | ⟨k, nm, h1, -, h3, -⟩
      · exact Or.inl (Or.inl (he.ch q h))
      · exact Or.inr ⟨o, ho, Or.inr (Or.inl hq), k, h1, nm, h3⟩
    · exact Or.inl (Or.inr hq)
    · rcases (hcr o ho).2.1 d hd with hd0 | hge
      · exact Or.inl (Or.inr (he.dd d hd0 q hq))
      · obtain ⟨ty, nm, hsy⟩ := ((hcr o ho).1.1 d hd).2
        rw [hsy] at hq
        exact Or.inr ⟨o, ho, Or.inr (Or.inr ⟨d, hd, hsy ▸ hq⟩), d.idx, hge, nm,
          freeVars_mkSym hq⟩
  -- A name of `G` or `Dg` is at an index below the counter.
  have hlow : ∀ q, (γ.G q ∨ γ.Dg q) → ∃ k < s.next, ∃ nm, q.1 = symIdent scfg.pre k nm := by
    intro q hq
    rcases hq with hq | hq
    · exact hG.gLow q hq
    · exact hG.dLow q hq
  let γ' : SGhost := ⟨G', Dg', g'.1, fun k => if s.next ≤ k then e.joins else γ.own k⟩
  have hEx : SGhost.Ext scfg.pre s.next γ γ' := by
    refine ⟨hGG, fun x hx => ?_, fun _ h => .inl h, hEg, fun i hi => ?_⟩
    · rcases hGo x hx with h | ⟨o, -, k, name, h1, -, h3, -⟩
      · exact .inl h
      · exact .inr ⟨k, name, h1, h3⟩
    · show (if s.next ≤ i then e.joins else γ.own i) = γ.own i
      simp only [show ¬ s.next ≤ i by omega, ↓reduceIte]
  have hud : ({ s3 with nodes } : DState C σ).dead = s.dead ++ R.sh.skippedObls e.cfg outs := hd3
  have hglob : Glob scfg.pre X ({ s3 with nodes } : DState C σ) γ' := {
    bG := fun x h => hGG x (hG.bG x h)
    gLow := fun x hx => by
      show ∃ k < s3.next, _
      rcases hGo x hx with h | ⟨o, ho, k, name, -, h2, h3, -⟩
      · obtain ⟨k, hk, name, h'⟩ := hG.gLow x h
        exact ⟨k, Nat.lt_of_lt_of_le hk hN3.1, name, h'⟩
      · exact ⟨k, Nat.lt_of_lt_of_le h2 (hN3.2 o ho), name, h3⟩
    dLow := fun q hq => by
      show ∃ k < s3.next, _
      rcases hq with hq | ⟨o, ho, d, hd, hq⟩
      · obtain ⟨k, hk, nm, h⟩ := hG.dLow q hq
        exact ⟨k, Nat.lt_of_lt_of_le hk hN3.1, nm, h⟩
      · obtain ⟨hlt, ty, nm, hsy⟩ := (hcr o ho).1.1 d hd
        rw [hsy] at hq
        exact ⟨d.idx, Nat.lt_of_lt_of_le hlt (hN3.2 o ho), nm, freeVars_mkSym hq⟩
    kf := by
      refine ⟨fun x t t' h1 h2 => ?_, fun q hq => ?_⟩
      · rcases hnew _ h1 with h1 | ⟨o, ho, k1, n1, hk1, nm1, he1⟩ <;>
          rcases hnew _ h2 with h2 | ⟨o', ho', k2, n2, hk2, nm2, he2⟩
        · exact hG.kf.1 x t t' h1 h2
        · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h1
          have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he2)
          omega
        · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h2
          have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he1)
          omega
        · have k1' : PathKnown X.B o'.2 (x, t) := by
            show KnownNames X.B o'.2.choices o'.2.defs (x, t)
            rw [← (hagree o ho o' ho').1, ← (hagree o ho o' ho').2]
            exact k1
          exact (hK o' ho').1.kfun.1 x t t' k1' k2
      · rcases hnew _ hq with h | ⟨o, ho, h, -⟩
        · exact hG.kf.2 q h
        · exact (hK o ho).1.kfun.2 q h
    dead := fun o ho => by
      rw [hud, ← Array.mem_toList_iff, Array.toList_appendList, List.mem_append,
        Array.mem_toList_iff] at ho
      rcases ho with ho | ho
      · exact hG.dead o ho
      · exact H.sk e.cfg outs o ho
    nodes := fun i m hm => by
      show PointScoped scfg.pre G' s3.next m.startSnap ∧ _
      rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
      · obtain ⟨q1, q2⟩ := hG.nodes i n0 hn0
        refine ⟨hs0 ▸ q1.mono hGG hN3.1, fun ob hob' => ?_⟩
        rcases ho0 ob hob' with h | ⟨o, ho, h⟩
        · exact (q2 ob h).mono hGG hN3.1
        · exact hoblG o ho ob h
      · exact ⟨hs0 ▸ hptG o ho, fun ob hob' => hoblG o ho ob (ho0 ob hob')⟩
    tdG := fun d ⟨i, m, hm, hdm⟩ => by
      rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
      · have hold' : ∀ d', TreeDef s.nodes d' → ¬ SymIndexIn scfg.pre G' d'.idx := by
          intro d' ⟨i', n', hn', hd'⟩
          have hlt : d'.idx < s.next := by
            obtain ⟨q1, q2⟩ := hG.nodes i' n' hn'
            rcases hd' with hd' | ⟨o', ho', hd'⟩
            · exact (q1.2.2.1 d' hd').1
            · exact ((q2 o' ho').1.2.2.1 d' hd').1
          exact hold _ hlt (hG.tdG d' ⟨i', n', hn', hd'⟩)
        rcases hdm with hdm | ⟨ob, hob', hdm⟩
        · have : m.startDefs = n0.startDefs := congrArg Prod.snd hs0
          exact hold' d ⟨i, n0, hn0, Or.inl (this ▸ hdm)⟩
        · rcases ho0 ob hob' with h | ⟨o, ho, h⟩
          · exact hold' d ⟨i, n0, hn0, Or.inr ⟨ob, h, hdm⟩⟩
          · exact hdisj o ho d ((hob o ho ob h).2.2.subset hdm)
      · rcases hdm with hdm | ⟨ob, hob', hdm⟩
        · have : m.startDefs = o.2.defs := congrArg Prod.snd hs0
          exact hdisj o ho d (this ▸ hdm)
        · exact hdisj o ho d ((hob o ho ob (ho0 ob hob')).2.2.subset hdm)
    tdD := fun d ⟨i, m, hm, hdm⟩ q hq => by
      rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
      · rcases hdm with hdm | ⟨ob, hob', hdm⟩
        · have : m.startDefs = n0.startDefs := congrArg Prod.snd hs0
          exact Or.inl (hG.tdD d ⟨i, n0, hn0, Or.inl (this ▸ hdm)⟩ q hq)
        · rcases ho0 ob hob' with h | ⟨o, ho, h⟩
          · exact Or.inl (hG.tdD d ⟨i, n0, hn0, Or.inr ⟨ob, h, hdm⟩⟩ q hq)
          · exact Or.inr ⟨o, ho, d, (hob o ho ob h).2.2.subset hdm, hq⟩
      · rcases hdm with hdm | ⟨ob, hob', hdm⟩
        · have : m.startDefs = o.2.defs := congrArg Prod.snd hs0
          exact Or.inr ⟨o, ho, d, this ▸ hdm, hq⟩
        · exact Or.inr ⟨o, ho, d, (hob o ho ob (ho0 ob hob')).2.2.subset hdm, hq⟩
    swf := g'.2
    own := fun k => by
      show ((if s.next ≤ k then e.joins else γ.own k).map (·.fork)).Nodup
      split
      · exact hJ.nodup e.joins (by simp [Entry.item])
      · exact hG.own k }
  have hI3 : Inv scfg.pre X ({ s3 with nodes } : DState C σ) γ' :=
    ⟨hglob, fun x hx => (hL x (hl3' ▸ hx)).mono hN3.1 hEx⟩
  -- Every continuing target keeps `LiveScoped`.
  have hT : ∀ t ∈ targets, ∀ c', t.1 = .ok c' →
      LiveScoped scfg.pre X s3.next γ' c' { t.2.1 with segment := [] } (mkJoin t.2.2.2) := by
    intro t ht c' hc'
    have hto : (t.1, t.2.1) ∈ outs := pc2 t ht
    have hpk := hK _ hto
    obtain ⟨hQb, hQt⟩ := hQ _ hto c' hc'
    exact {
      pin := ⟨hpk.1.pc, (fun _ h => by cases h), hpk.1.defs, hpk.1.memo, hpk.1.kfun,
        hpk.1.below, hpk.1.types, hpk.1.defFv⟩
      cin := hpk.2 c' hc'
      ch := fun x hx => Or.inr ⟨_, hto, hx⟩
      nx := hN3.2 _ hto
      df := (hcr _ hto).1
      dg := hdisj _ hto
      dd := fun d hd q hq => Or.inr ⟨_, hto, d, hd, hq⟩
      pc := X.pcm _ _ _ (hN3.2 _ hto) hQb.1
      sb := hQb.2.mono (hN3.2 _ hto)
      tab := hQt.mono (hN3.2 _ hto) (fun _ _ => ⟨rfl, rfl⟩)
      cf := (hgr _ hto).1
      pg := (hgr _ hto).2
      ow := fun d hd J hJm hle => by
        show J ∈ (if s.next ≤ d.idx then e.joins else γ.own d.idx)
        have hd' : d ∈ (t.1, t.2.1).2.defs := hd
        have hcase := (hcr _ hto).2.1 d hd'
        have hJo : J ∈ e.joins ∨ (J.baseNext = e.st.next ∧ outs.length = 2) := by
          rcases hoj with hA | ⟨J0, -, -, hJx, hmk, hlen2, -⟩
          · rw [hA] at hJm
            exact .inl hJm
          · rw [hmk] at hJm
            rcases List.mem_cons.1 hJm with h | h
            · rw [h]
              exact .inr ⟨hJx, hlen2⟩
            · exact .inl h
        rcases hJo with hJe | ⟨hJx, hlen2⟩
        · rcases hcase with hd0 | hge
          · have hlt : d.idx < s.next := Nat.lt_of_lt_of_le (he.df.1 d hd0).1 he.nx
            simp only [show ¬ s.next ≤ d.idx by omega, ↓reduceIte]
            exact he.ow d hd0 J hJe hle
          · simp only [show s.next ≤ d.idx from hge, ↓reduceIte]
            exact hJe
        · exfalso
          have hd0 : d ∈ e.st.defs := by
            rcases hfs with h1 | h2
            · omega
            · rw [h2 _ hto] at hd'
              exact hd'
          have := (he.df.1 d hd0).1
          omega }
  obtain ⟨γ'', e2, n2, i2⟩ := (scInv scfg.pre X).foldr (scInv_keeps H) e b outs mkJoin
    s.nextRegion targets { s3 with nodes } L Gs γ' hJ2 hI3 hT
  exact ⟨γ'', hEx.trans hN3.1 e2, Nat.le_trans hN3.1 n2, i2⟩

/-! ## The explorer's loop -/

/-- The result of a state `u` with the tree of a state `s` with `Glob`, up to status, whose
    dead-branch obligations are `s`'s, is `RunTyped`. -/
private theorem runTyped_of_glob {pre : String} {X : ScopeFix C} {s u : DState C σ} {γ : SGhost}
    (hG : Glob pre X s γ) (hn : Strip u.nodes s.nodes) (hd : u.dead = s.dead) :
    RunTyped pre (done u).nodes (done u).unreached := by
  refine RunTyped.strip hn ⟨γ.G, γ.Dg, s.next, hG.nodes, hG.tdG, hG.tdD, hG.kf, fun o ho => ?_⟩
  simp only [done] at ho
  exact hG.dead o (Array.mem_toList_iff.1 (hd ▸ mem_of_mem_firstPerCheck ho))

/-- Putting every waiting path back on the worklist keeps the invariant. -/
private theorem Inv.releaseWaiting {pre : String} {X : ScopeFix C} {s : DState C σ} {γ : SGhost}
    (hI : Inv pre X s γ) : Inv pre X (releaseWaiting s) γ := by
  obtain ⟨hn, hx, hl⟩ := releaseWaiting_facts s
  refine Inv.transfer (s := s) (by rw [hn]; exact Strip.refl _) hx (releaseWaiting_dead s)
    (fun x hm => ?_) hI
  rcases hl x hm with h | ⟨y, hy, rfl⟩
  · exact ⟨x, h, rfl, rfl, fun _ h => h⟩
  · exact ⟨y, hy, rfl, rfl, fun _ h => by simp at h⟩

/-- The explorer's loop keeps the invariant to its end, where the run is `RunTyped`. -/
private theorem go_sc {R : Run scfg C σ} {X : ScopeFix C} (H : Hyp R X) (hcol : R.collect = true)
    (fuel : Nat) (s : DState C σ) (γ : SGhost) (hJ : JW s [] []) (hI : Inv scfg.pre X s γ) :
    RunTyped scfg.pre (exploreWith.go R.sh R finT fuel s).result.nodes
      (exploreWith.go R.sh R finT fuel s).result.unreached :=
  (scInv scfg.pre X).go (Out := fun _ r => RunTyped scfg.pre r.nodes r.unreached) hcol
    (fun _ _ hI => hI.2)
    (fun γ s e hJ hI he =>
      let ⟨γ', _, _, hI'⟩ := stepPath_sc H s e [] [] γ hJ hI he
      ⟨γ', hI', fun _ h => h⟩)
    (fun _ _ hI => ⟨Inv.releaseWaiting hI, fun _ h => h⟩)
    (fun _ s status hI =>
      runTyped_of_glob hI.1 (markUnfinished_strip R.sh s status) (markUnfinished_dead _ _ _))
    (fun _ _ hI => runTyped_of_glob hI.1 (Strip.refl _) rfl)
    (fun _ _ _ _ _ _ h => h) fuel s γ hJ hI

/-- The explorer's start state keeps the invariant for some ghost, from a start with no
    choices, definitions, path condition or obligations, a memo sound for no definitions
    (`MemoSound`), ground declared types, at the start's counter `X.n0`, with `Pc`, and a
    configuration `In` a set `X.B` of annotated names that gives each name one annotation, each
    a symbol's name below the start's counter. -/
private theorem start_inv {start : Entry C σ} {X : ScopeFix C}
    (hpc : start.st.pc = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional X.B)
    (hBb : ∀ p, X.B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (hk : X.In X.F (PathKnown X.B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hn0 : X.n0 = start.st.next) (hPc : X.Pc start.cfg start.st.next) :
    ∃ γ, Inv scfg.pre X
      ({ work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
         next := start.st.next } : DState C σ) γ := by
  have hroot : ∀ (k : Nat) (n : Node),
      (#[{ parent := none, cond := none }] : Array Node)[k]? = some n →
      k = 0 ∧ n = { parent := none, cond := none } := by
    intro k n hk
    cases k with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | succ k => simp at hk
  let s0 : DState C σ :=
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
  let γ0 : SGhost := ⟨X.B, fun _ => False, SymTable.empty, fun _ => []⟩
  have hS0 : SymTable.empty.WF scfg.pre := by
    unfold SymTable.WF
    refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ => Or.inl rfl⟩
    · simp [SymTable.empty] at h
    · simp [SymTable.empty] at h
  have hglob : Glob scfg.pre X s0 γ0 := {
    bG := fun _ h => h
    gLow := hBb
    dLow := fun _ h => h.elim
    kf := ⟨fun x t t' h1 h2 => hB.1 x t t' (h1.resolve_right id) (h2.resolve_right id),
      fun p hp => hB.2 p (hp.resolve_right id)⟩
    dead := fun o ho => by simp [s0] at ho
    nodes := fun i n hi => by
      obtain ⟨-, rfl⟩ := hroot i n hi
      exact ⟨⟨(fun p hp => by simp [Node.startSnap] at hp),
        (fun newer d older he => by simp [Node.startSnap] at he),
        ⟨(fun d hd => by simp [Node.startSnap] at hd), by simp [Node.startSnap]⟩⟩,
        (fun o ho => by simp at ho)⟩
    tdG := fun d ⟨i, n, hi, hd⟩ => by
      obtain ⟨-, rfl⟩ := hroot i n hi
      simp at hd
    tdD := fun d ⟨i, n, hi, hd⟩ => by
      obtain ⟨-, rfl⟩ := hroot i n hi
      simp at hd
    swf := hS0
    own := fun _ => List.nodup_nil }
  have hPL : LiveScoped scfg.pre X start.st.next γ0 start.cfg start.st start.joins := {
    pin := PathIn.start hpc hseg hch hdefs hmemo hB hBb htypes
    cin := hk
    ch := fun x hx => by
      obtain ⟨e, ⟨c, hc, -⟩, -⟩ := hx
      simp [hch] at hc
    nx := Nat.le_refl _
    df := ⟨(fun d hd => by simp [hdefs] at hd), by simp [hdefs]⟩
    dg := fun d hd => by simp [hdefs] at hd
    dd := fun d hd => by simp [hdefs] at hd
    pc := hPc
    sb := ⟨fun p hp => by simp [hpc] at hp, fun d hd => by simp [hdefs] at hd, hmemo⟩
    tab := ⟨(fun d hd => by simp [hdefs] at hd),
      ⟨Nat.le_of_eq hn0, (fun k hk => by
        obtain ⟨c, hc, -⟩ := hk
        simp [hch] at hc),
        (fun d hd => by simp [hdefs] at hd), fun _ _ _ h => by simp [γ0, SymTable.empty] at h⟩,
      fun k x hk hk0 => by
        obtain ⟨c, hc, -⟩ := hk
        simp [hch] at hc⟩
    cf := fun e c hc _ => by simp [hch] at hc
    pg := fun p hp => by simp [hpc] at hp
    ow := fun d hd => by simp [hdefs] at hd }
  exact ⟨γ0, hglob, fun x hx => by
    simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    subst hx
    exact hPL⟩

/-- Under any merge policy, the explorer's run of a body is `RunTyped`, for a body that gives
    what the scoping needs (`Hyp`), from a start with no open joins, no choices, definitions,
    path condition or obligations, a memo sound for no definitions (`MemoSound`), ground
    declared types, at the start's counter `X.n0`, with `Pc`, and a configuration `In` a set
    `X.B` of annotated names that gives each name one annotation, each a symbol's name below the
    start's counter. -/
private theorem exploreWith_scoped {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {pol : MergePolicy} {proc : String}
    {X : ScopeFix C} (H : Hyp ({ sh, cl, pol, proc } : Run scfg C σ) X)
    (hj : start.joins = []) (hpc : start.st.pc = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional X.B)
    (hBb : ∀ p, X.B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (hk : X.In X.F (PathKnown X.B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hn0 : X.n0 = start.st.next) (hPc : X.Pc start.cfg start.st.next) :
    RunTyped scfg.pre
      (exploreWith sh maxSteps start cl pol proc).result.nodes
      (exploreWith sh maxSteps start cl pol proc).result.unreached := by
  obtain ⟨γ0, hI⟩ := start_inv (scfg := scfg) hpc hch hdefs hseg hmemo hB hBb hk htypes hn0 hPc
  have hm := go_sc (R := { sh, cl, pol, proc }) H rfl maxSteps _ γ0 (jw_start start hj) hI
  unfold exploreWith
  exact hm

end

/-! ## Structured bodies -/

/-- What a run over a structured body fixes for its scoping: `CfgIn` under the factory `F`,
    `CfgBelow`, the annotated names `B` and the start's counter `n0`. -/
private def structuredFix {scfg : ExploreCfg} (F : Lambda.Factory CoreLParams) (B : NameSet)
    (n0 : Nat) : ScopeFix (StmtConfig scfg) :=
  ⟨CfgIn scfg, F, fun k n => CfgBelow scfg n k, fun _ _ _ h hk => CfgBelow.mono h hk, B, n0⟩

/-- A structured body gives what the scoping needs (`Hyp`). -/
private theorem structured_hyp {scfg : ExploreCfg} {σ : Type} {cl : ExplorerClient σ}
    {pol : MergePolicy} {proc : String} (F : Lambda.Factory CoreLParams) (B : NameSet)
    (n0 : Nat) :
    Hyp ({ sh := structuredShape scfg, cl, pol, proc } : Run scfg _ σ)
      (structuredFix F B n0) where
  rels := structured_stepRels
  kn := structured_stepKnown
  sk := deadBranchObls_form
  fs := structuredShape_stepForkShared scfg
  jf := structuredShape_joinFresh scfg
  sem := fun n c st hb _ fuel =>
    ⟨fun x hx => structured_step_seed_defs fuel n c st hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 x hx,
      fun _ _ => ⟨fun x hx c' hc' =>
        let h := structuredShape_stepFresh scfg fuel n c st hb.1 hb.2 x hx
        ⟨h.2.2 c' hc', h.2.1.stateBelow⟩, fun _ hw => hw.elim⟩⟩
  gr := fun fuel k st seed hs hk hseed hf hg =>
    structured_step_choicesFrom_pcGround fuel k st seed hs hk hseed hf hg
  mg := fun _ _ _ _ _ _ _ _ _ h hS ha hb hca hcb hna hnb hfa hfb hga hgb =>
    structured_mergeBranches_pathIn h hS ha hb hca hcb hna hnb hfa hfb hga hgb

/-- **The explorer's tree over a structured body is scoped and typed** (`RunTyped`): under any
    merge policy, from a start with no open joins, no choices, definitions, path condition or
    obligations, a memo sound for no definitions (`MemoSound`), ground declared types, a
    configuration below the start's counter (`CfgBelow`) and `CfgIn` a set `B` of annotated
    names that gives each name one annotation, each a symbol's name below the start's
    counter. -/
public theorem exploreWith_structured_scoped {scfg : ExploreCfg} {σ : Type} {maxSteps : Nat}
    {start : Entry (StmtConfig scfg) σ} {cl : ExplorerClient σ} {pol : MergePolicy}
    {proc : String} {B : NameSet}
    (hj : start.joins = []) (hpc : start.st.pc = [])
    (hch : start.st.choices = []) (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    {F : Lambda.Factory CoreLParams} (hk : CfgIn scfg F (PathKnown B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hbelow : CfgBelow scfg start.st.next start.cfg) :
    RunTyped scfg.pre
      (exploreWith (structuredShape scfg) maxSteps start cl pol proc).result.nodes
      (exploreWith (structuredShape scfg) maxSteps start cl pol proc).result.unreached := by
  exact exploreWith_scoped (X := structuredFix F B start.st.next) (structured_hyp F B _) hj
    hpc hch hdefs hseg hmemo hB hBb hk htypes rfl hbelow

/-- **The run of a structured procedure is typed** (`RunTyped`, for the run's symbol prefix):
    under any merge policy, for a factory meeting `ExplorerFactoryOK`, a
    procedure none of whose names the run's symbols could take (`ProcNamesFree`), with formals
    of ground types, and statements that are `BlockOKA` for the run's prefix. -/
public theorem exploreProcWith_structured_typed {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) (pol : MergePolicy) {body : List Statement} {opq : Bool}
    (hb : p.body = .structured body opq) (hF : ExplorerFactoryOK F)
    (hfree : ProcNamesFree free p) (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body)) :
    RunTyped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := pol) (procNamesFree := free)).result.nodes
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := pol) (procNamesFree := free)).result.unreached := by
  rw [contractWrapped_eq] at htext
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  unfold exploreProcWith
  simp only [hb]
  refine addUnreached_typed ?_ (stmtCheckObls_closed _)
  exact exploreWith_structured_scoped (B := B) rfl rfl rfl rfl rfl (MemoSound.empty _) hB hBb
    ⟨htext, hE⟩ (procTypes_ground p hsig)
    (procStart_structured_below cfg F p extraNames tag hb hF.wf free hfree)

/-- The tree of a structured procedure's per-path run is scoped; use
    `exploreProcWith_structured_typed`. -/
@[deprecated exploreProcWith_structured_typed +typeChanged (since := "2026-12-29")]
public theorem exploreProcWith_structured_scoped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body)) :
    TreeScoped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes :=
  (exploreProcWith_structured_typed cfg maxSteps runFuel F p cl start? extraNames tag free .never
    hb hF hfree hsig htext).treeScoped

/-! ## CFG bodies -/

/-- What a run over a CFG body fixes for its scoping: `BlockCfgIn` under the factory `F`,
    `BlockCfgBelow`, the annotated names `B` and the start's counter `n0`. -/
private def cfgFix {scfg : ExploreCfg} (F : Lambda.Factory CoreLParams) (B : NameSet)
    (n0 : Nat) : ScopeFix (BlockConfig scfg) :=
  ⟨BlockCfgIn scfg, F, fun k n => BlockCfgBelow scfg n k,
    fun _ _ _ h hk => BlockCfgBelow.mono h hk, B, n0⟩

/-- A CFG body `g` gives what the scoping needs (`Hyp`). -/
private theorem cfg_hyp {scfg : ExploreCfg} {σ : Type} {cl : ExplorerClient σ}
    {pol : MergePolicy} {proc : String} (g : Core.DetCFG) (F : Lambda.Factory CoreLParams)
    (B : NameSet) (n0 : Nat) :
    Hyp ({ sh := cfgShape scfg g, cl, pol, proc } : Run scfg _ σ) (cfgFix F B n0) where
  rels := cfg_stepRels g
  kn := cfg_stepKnown g
  sk := fun _ _ _ h => absurd h List.not_mem_nil
  fs := cfgShape_stepForkShared scfg g
  jf := cfgShape_joinFresh scfg g
  sem := fun n c st hb _ fuel =>
    ⟨fun x hx => cfg_step_seed_defs g fuel n c st hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 x hx,
      fun _ _ => ⟨fun x hx c' hc' =>
        let h := cfgShape_stepFresh scfg g fuel n c st hb.1 hb.2 x hx
        ⟨h.2.2 c' hc', h.2.1.stateBelow⟩, fun _ hw => hw.elim⟩⟩
  gr := fun fuel k st seed hs hk hseed hf hg =>
    cfg_step_choicesFrom_pcGround g fuel k st seed hs hk hseed hf hg
  mg := fun _ _ _ _ _ _ _ _ _ h hS ha hb hca hcb hna hnb hfa hfb hga hgb =>
    cfg_mergeBranches_pathIn h hS ha hb hca hcb hna hnb hfa hfb hga hgb

/-- **The explorer's tree over a CFG body is scoped and typed** (`RunTyped`): under any merge
    policy, as `exploreWith_structured_scoped`, for a configuration below the start's counter
    (`BlockCfgBelow`) and `BlockCfgIn` a set `B` of annotated names. -/
public theorem exploreWith_cfg_scoped {scfg : ExploreCfg} {σ : Type} {maxSteps : Nat}
    {g : Core.DetCFG} {start : Entry (BlockConfig scfg) σ} {cl : ExplorerClient σ}
    {pol : MergePolicy} {proc : String} {B : NameSet}
    (hj : start.joins = []) (hpc : start.st.pc = [])
    (hch : start.st.choices = []) (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    {F : Lambda.Factory CoreLParams} (hk : BlockCfgIn scfg F (PathKnown B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hbelow : BlockCfgBelow scfg start.st.next start.cfg) :
    RunTyped scfg.pre
      (exploreWith (cfgShape scfg g) maxSteps start cl pol proc).result.nodes
      (exploreWith (cfgShape scfg g) maxSteps start cl pol proc).result.unreached := by
  exact exploreWith_scoped (X := cfgFix F B start.st.next) (cfg_hyp g F B _) hj
    hpc hch hdefs hseg hmemo hB hBb hk htypes rfl hbelow

/-- **The run of a CFG procedure is typed** (`RunTyped`, for the run's symbol prefix): under any
    merge policy, for a factory meeting `ExplorerFactoryOK`, a procedure none
    of whose names the run's symbols could take (`ProcNamesFree`), with formals of ground types,
    and a wrapped CFG (`wrapCFG`) that is `CfgTextOKA` for the run's prefix. -/
public theorem exploreProcWith_cfg_typed {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) (pol : MergePolicy) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : CfgTextOKA (procCfg cfg p extraNames tag free).pre F
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))) :
    RunTyped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := pol) (procNamesFree := free)).result.nodes
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := pol) (procNamesFree := free)).result.unreached := by
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  unfold exploreProcWith
  simp only [hb]
  refine addUnreached_typed ?_ (blockCheckObls_closed _)
  exact exploreWith_cfg_scoped (B := B) rfl rfl rfl rfl rfl (MemoSound.empty _) hB hBb
    ⟨htext, hE⟩ (procTypes_ground p hsig)
    (procStart_cfg_below cfg F p extraNames tag hb hF.wf free hfree)

/-- The tree of a CFG procedure's per-path run is scoped; use `exploreProcWith_cfg_typed`. -/
@[deprecated exploreProcWith_cfg_typed +typeChanged (since := "2026-12-29")]
public theorem exploreProcWith_cfg_scoped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : CfgTextOKA (procCfg cfg p extraNames tag free).pre F
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))) :
    TreeScoped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes :=
  (exploreProcWith_cfg_typed cfg maxSteps runFuel F p cl start? extraNames tag free .never hb hF
    hfree hsig htext).treeScoped

end Core.SymExec
