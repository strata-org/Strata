/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Names
public import Strata.Languages.Core.PathExplorer.TreeRun.Tree
public import Strata.Languages.Core.PathExplorerFresh
public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.Triple
public import Strata.Languages.Core.Interpreter
public import Strata.Transform.DefInlineRewriteCorrect
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.StateMProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! # The scoping of the path explorer's runs

Every point and obligation of the tree mentions only names of a set `G` of annotated names (the
havocs' symbols) or of its definitions' symbols (`PointScoped`, `OblScoped`), and no definition
has the index of a symbol in `G` (`SymIndexIn`); a tree with this for some `G` is `TreeScoped`,
which gives the scoping of every point (`PtScoped`, `treeScoped_ptScoped`). With `G` and the
definitions' symbols giving each name one annotation and every check no path reached closed
(`ClosedObl`), the run is `RunTyped`. Under the policy that never merges, a run of a body whose
steps meet `StepRels` and `StepKnown` and skip only closed checks is `RunTyped`
(`exploreWith_scoped`).
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## Scoping in the run -/

/-- Definitions each of a symbol at its own index, below `N`, at distinct indices. -/
@[expose] public def DefForm (pre : String) (N : Nat) (defs : List Def) : Prop :=
  (∀ d ∈ defs, d.idx < N ∧ ∃ ty name, d.sym = mkSym pre d.idx ty name) ∧
    (defs.map (·.idx)).Nodup

/-- `DefForm` holds below every larger bound. -/
private theorem DefForm.mono {pre : String} {N M : Nat} {defs : List Def}
    (h : DefForm pre N defs) (hNM : N ≤ M) : DefForm pre M defs :=
  ⟨fun d hd => ⟨Nat.lt_of_lt_of_le (h.1 d hd).1 hNM, (h.1 d hd).2⟩, h.2⟩

/-- `DefForm` holds of a suffix. -/
private theorem DefForm.suffix {pre : String} {N : Nat} {defs defs' : List Def}
    (h : DefForm pre N defs) (hs : defs' <:+ defs) : DefForm pre N defs' :=
  ⟨fun d hd => h.1 d (hs.subset hd), (hs.sublist.map _).nodup h.2⟩

/-- The names of the symbol `mkSym pre k ty name`. -/
private theorem freeVars_mkSym {pre : String} {k : Nat} {ty : LMonoTy} {name : String}
    {p : CoreIdent × Option LMonoTy} (h : p ∈ LExpr.freeVars (mkSym pre k ty name)) :
    p.1 = symIdent pre k name := by
  simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at h
  subst h; rfl

/-- What a step creates, from `st` with definitions `DefForm` its counter: the definitions of
    the outcome `st'` are `DefForm` its counter, each one of `st`'s or at `st`'s counter or
    above; a name of its choices is of `st`'s choices, or the symbol at an index from `st`'s
    counter up to below `st'`'s that no definition of `st'` has. -/
private theorem cr_facts {pre : String} {st st' : PathState} (hc : CounterGrows pre st st')
    (hd : DefForm pre st.next st.defs) :
    DefForm pre st'.next st'.defs ∧ (∀ d ∈ st'.defs, d ∈ st.defs ∨ st.next ≤ d.idx) ∧
      ∀ x, ChVars st'.choices x → ChVars st.choices x ∨
        ∃ k name, st.next ≤ k ∧ k < st'.next ∧ x.1 = symIdent pre k name ∧
          ∀ d ∈ st'.defs, d.idx ≠ k := by
  obtain ⟨hle, nc, nd, hch, hdefs, hnd, hr, hs⟩ := hc
  rw [hdefs]
  have hnd' : (nd.map (·.idx)).Nodup := (List.nodup_append.1 hnd).2.1
  refine ⟨⟨fun d hd' => ?_, ?_⟩, fun d hd' => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 hd' with h | h
    · exact ⟨(hs d h).2.1, (hs d h).2.2⟩
    · exact ⟨Nat.lt_of_lt_of_le (hd.1 d h).1 hle, (hd.1 d h).2⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hnd', hd.2, fun a ha b hb hab => ?_⟩
    obtain ⟨d1, h1, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d2, h2, rfl⟩ := List.mem_map.1 hb
    have := (hs d1 h1).1
    have := (hd.1 d2 h2).1
    omega
  · rcases List.mem_append.1 hd' with h | h
    · exact Or.inr (hs d h).1
    · exact Or.inl h
  · obtain ⟨e, he, hv⟩ := hx
    rw [hch] at he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨t, ht, hte⟩ := List.mem_map.1 h
      cases hte
      refine Or.inr ⟨t.1, t.2.2, (hr t ht).1, (hr t ht).2, freeVars_mkSym hv, fun d hd' => ?_⟩
      rcases List.mem_append.1 hd' with h' | h'
      · intro heq
        exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨t, ht, rfl⟩) _
          (List.mem_map.2 ⟨d, h', rfl⟩) heq.symm
      · have := (hd.1 d h').1
        have := (hr t ht).1
        omega
    · exact Or.inl ⟨e, h, hv⟩

/-- Every obligation of a chain lies at a point the chain's end extends. -/
private theorem SegChain.mem_ext : ∀ {a b : Snap} {os : List Obl}, SegChain a os b →
    ∀ o ∈ os, SnapExt o.snap b
  | _, _, [], _, o, h => by cases h
  | _, _, _ :: _, h, o, ho => by
    rcases List.mem_cons.1 ho with rfl | ho
    · exact h.2
    · exact (SegChain.mem_ext h.1 o ho).trans h.2

section Loop

variable {scfg : ExploreCfg} {C σ : Type}

/-- A definition at a point of the tree. -/
@[expose] public def TreeDef (nodes : Array Node) (d : Def) : Prop :=
  ∃ (i : Nat) (n : Node), nodes[i]? = some n ∧
    (d ∈ n.startDefs ∨ ∃ o ∈ n.obls.toList, d ∈ o.defs)

/-- `k` is the index of a symbol in `G`. -/
@[expose] public def SymIndexIn (pre : String) (G : NameSet) (k : Nat) : Prop :=
  ∃ x name, G x ∧ x.1 = symIdent pre k name

/-- Each definition's value mentions only names in `G` or older definitions' symbols. -/
@[expose] public def DefsScoped (pre : String) (G : NameSet) (defs : List Def) : Prop :=
  ∀ newer d older, defs = newer ++ d :: older →
    VarsIn pre (fun x => G x ∨ DefVars older x) d.value

/-- A point whose path condition mentions only names in `G` or its definitions' symbols, whose
    definitions are `DefsScoped` and `DefForm` below `N`. -/
@[expose] public def PointScoped (pre : String) (G : NameSet) (N : Nat) (Y : Snap) : Prop :=
  (∀ p ∈ Y.1, VarsIn pre (fun x => G x ∨ DefVars Y.2 x) p.2.1) ∧ DefsScoped pre G Y.2 ∧
    DefForm pre N Y.2

/-- An obligation at a point `PointScoped`, whose condition mentions only names in `G` or its
    definitions' symbols. -/
@[expose] public def OblScoped (pre : String) (G : NameSet) (N : Nat) (o : Obl) : Prop :=
  PointScoped pre G N o.snap ∧ VarsIn pre (fun x => G x ∨ DefVars o.defs x) o.cond

/-- `PointScoped` for a larger set and bound. -/
private theorem PointScoped.mono {pre : String} {G G' : NameSet} {N M : Nat} {Y : Snap}
    (h : PointScoped pre G N Y)
    (hG : NameSubset G G') (hNM : N ≤ M) : PointScoped pre G' M Y :=
  ⟨fun p hp => (h.1 p hp).mono fun x hx => hx.imp_left (hG x),
   fun newer d older he => (h.2.1 newer d older he).mono fun x hx => hx.imp_left (hG x),
   h.2.2.mono hNM⟩

/-- `OblScoped` for a larger set and bound. -/
private theorem OblScoped.mono {pre : String} {G G' : NameSet} {N M : Nat} {o : Obl}
    (h : OblScoped pre G N o)
    (hG : NameSubset G G') (hNM : N ≤ M) : OblScoped pre G' M o :=
  ⟨h.1.mono hG hNM, h.2.mono fun x hx => hx.imp_left (hG x)⟩

/-- What a live path of the run keeps, for the symbol prefix `pre`, a property `In` of
    configurations, the havoc names `G` and the run's counter `N`: it is `PathIn` and `In` the
    names it knows, its choices are in `G`, its counter is at most `N`, its definitions are
    `DefForm` its counter, and none has the index of a symbol in `G`. -/
private def LiveG {C : Type} (pre : String) (In : Lambda.Factory CoreLParams → NameSet → C → Prop)
    (B G : NameSet) (N : Nat) (k : C × PathState) : Prop :=
  PathIn pre B k.2 ∧ (∃ F, In F (PathKnown B k.2) k.1) ∧ NameSubset (ChVars k.2.choices) G ∧
    k.2.next ≤ N ∧ DefForm pre k.2.next k.2.defs ∧ ∀ d ∈ k.2.defs, ¬ SymIndexIn pre G d.idx

/-- The explorer's state keeps the tree scoped, for havoc names `G`: `G` holds `B` and only
    symbols below the counter; every path still to run is `LiveG`; every point and obligation
    of the tree is `PointScoped`/`OblScoped`; and no definition of the tree has the index of a
    symbol in `G`. -/
private def ScopeInvG {C σ : Type} (pre : String)
    (In : Lambda.Factory CoreLParams → NameSet → C → Prop) (B G : NameSet) (s : DState C σ) :
    Prop :=
  NameSubset B G ∧ (∀ x, G x → ∃ k < s.next, ∃ name, x.1 = symIdent pre k name) ∧
    (∀ k ∈ s.liveKeys, LiveG pre In B G s.next (k.1, k.2.1)) ∧
    (∀ (i : Nat) n, s.nodes[i]? = some n → PointScoped pre G s.next n.startSnap ∧
      ∀ o ∈ n.obls.toList, OblScoped pre G s.next o) ∧
    (∀ d, TreeDef s.nodes d → ¬ SymIndexIn pre G d.idx)

/-- `TreeDef` depends only on the nodes' parts. -/
private theorem TreeDef.strip {a b : Array Node} (h : Strip a b) {d : Def} (hd : TreeDef a d) :
    TreeDef b d := by
  obtain ⟨i, n, hn, hdn⟩ := hd
  obtain ⟨m, hm, he⟩ := h.get hn
  obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
  refine ⟨i, m, hm, ?_⟩
  have h2' : m.startDefs = n.startDefs := congrArg Prod.snd h2
  rw [h2', h3]; exact hdn

/-- `ScopeInvG` carries over to a state with the same tree up to status, the same paths still
    to run up to order and the same counter. -/
private theorem ScopeInvG.transfer {C σ : Type} {pre : String}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} {B G : NameSet}
    {s u : DState C σ} (hn : Strip u.nodes s.nodes)
    (hk : u.liveKeys.Perm s.liveKeys) (hx : u.next = s.next) (h : ScopeInvG pre In B G s) :
    ScopeInvG pre In B G u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, hx ▸ h2, fun k hk' => hx ▸ h3 k (hk.mem_iff.1 hk'), fun i n hi => ?_,
    fun d hd => h5 d (hd.strip hn)⟩
  obtain ⟨m, hm, he⟩ := hn.get hi
  obtain ⟨-, h2', h3', -, -⟩ := strip_eq he
  rw [hx, ← h2', ← h3']
  exact h4 i m hm

/-- The keys a continuing outcome is placed with are its configuration and path state, without
    its obligations. -/
private theorem mem_outKeys {C : Type} {pc : List PCEntry} {o : Out C} {st : PathState} {i : Nat}
    {k : C × PathState × Nat} (h : k ∈ outKeys pc o st i) :
    ∃ c', o = .ok c' ∧ k = (c', { st with segment := [] }, i) := by
  unfold outKeys at h
  cases o with
  | ok c' =>
    cases hi : infeasibleStatus pc st with
    | none =>
      rw [hi] at h
      exact ⟨c', rfl, List.mem_singleton.1 h⟩
    | some _ =>
      rw [hi] at h
      cases h
  | stop _ => cases h

/-- A key placed for the targets `T` is a continuing target's configuration, path state without
    obligations and node. -/
private theorem mem_outKeys_flatMap {pc : List PCEntry}
    {T : List (Out C × PathState × Nat × Bool)} {k : C × PathState × Nat}
    (hk : k ∈ T.flatMap fun t => outKeys pc t.1 t.2.1 t.2.2.1) :
    ∃ t ∈ T, ∃ c', t.1 = .ok c' ∧ k = (c', { t.2.1 with segment := [] }, t.2.2.1) := by
  obtain ⟨t, ht, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨c', hc, rfl⟩ := mem_outKeys hk
  exact ⟨t, ht, c', hc, rfl⟩

/-! ### Placing paths keeps the dead-branch obligations -/

/-- A placement that keeps the dead-branch obligations. -/
private def FrameD (g : DState C σ → Entry C σ → DState C σ) : Prop :=
  ∀ s e, (g s e).dead = s.dead

/-- Folding a placement that keeps the dead-branch obligations keeps them. -/
private theorem foldl_frameD {g : DState C σ → Entry C σ → DState C σ} (hg : FrameD g) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ), (ps.foldl g s).dead = s.dead
  | [], _ => rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    exact (foldl_frameD hg ps (g s p)).trans (hg s p)

/-- Under the policy that never merges, letting the paths waiting at a fork continue keeps the
    dead-branch obligations, given that placing with fuel below `n` does. -/
private theorem joinBranchesF_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (n : Nat) (hplace : ∀ m < n, FrameD (placeF R m)) (s : DState C σ) (f : Nat) :
    (joinBranchesF R n s f).dead = s.dead := by
  have hpush : FrameD (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := p.joins.drop 1 } :: s.work }) := fun _ _ => rfl
  rw [joinBranchesF]
  dsimp only
  split
  · rfl
  · match n with
    | 0 => exact foldl_frameD hpush _ _
    | n + 1 =>
      have hp : FrameD (fun s (p : Entry C σ) =>
          placeF R n s { p with joins := p.joins.drop 1 }) :=
        fun s p => hplace n (by omega) s _
      dsimp only
      split
      · split
        · split
          · exact foldl_frameD hp _ _
          · simp only [hpol, MergePolicy.never, Bool.not_false, ↓reduceIte]
            exact foldl_frameD hp _ _
        · exact foldl_frameD hp _ _
      · exact foldl_frameD hp _ _

/-- Under the policy that never merges, placing a path keeps the dead-branch obligations. -/
private theorem placeF_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never) :
    ∀ n, FrameD (placeF R n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s e
  unfold placeF
  split
  · rfl
  · rfl
  · rename_i j js m hj
    have hjoin := joinBranchesF_dead (R := R) hpol (m + 1) (fun k hk => ih k hk)
    split
    · exact hjoin _ _
    · split
      · exact (ih m (by omega) _ { e with joins := js }).trans (hjoin _ _)
      · rfl

/-- Under the policy that never merges, ending a path keeps the dead-branch obligations. -/
private theorem endPath_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) :
    (endPath R s e status).dead = s.dead := by
  have h : ∀ (js : List Join) (m : Nat) (t : DState C σ),
      (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) t).dead =
        t.dead := by
    intro js m
    induction js with
    | nil => intro t; rfl
    | cons j js ih =>
      intro t
      simp only [List.foldl_cons]
      exact (ih _).trans (joinBranchesF_dead (R := R) hpol m (fun k _ => placeF_dead hpol k)
        { t with inBranches := t.inBranches.modify j.fork (· - 1) } j.fork)
  unfold endPath
  exact h _ _ _

/-- Under the policy that never merges, placing a target keeps the dead-branch obligations. -/
private theorem placeTarget_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) :
    (placeTarget R e b outs mkJoin rid t u).dead = u.dead := by
  obtain ⟨o, st, i, side⟩ := t
  have key : ∀ (u' : DState C σ) client regions, u'.dead = u.dead →
      (placeOutcome R u' e b (mkJoin side) o st i client regions).dead = u.dead := by
    intro u' client regions hu
    unfold placeOutcome
    cases o with
    | ok c' =>
      cases infeasibleStatus e.st.pc st with
      | none => exact (placeF_dead hpol _ _ _).trans hu
      | some status => exact (endPath_dead hpol _ _ _).trans hu
    | stop r => exact (endPath_dead hpol _ _ _).trans hu
  unfold placeTarget
  dsimp only
  split <;> exact key _ _ _ (by split <;> rfl)

/-- Under the policy that never merges, placing the targets of a step keeps the dead-branch
    obligations. -/
private theorem foldr_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ),
      (T.foldr (placeTarget R e b outs mkJoin rid) u).dead = u.dead
  | [], _ => rfl
  | t :: T, u => by
    simp only [List.foldr_cons]
    exact (placeTarget_dead hpol e b outs mkJoin rid t _).trans
      (foldr_dead hpol e b outs mkJoin rid T u)

/-! ### One annotation per name across the run -/

/-- An obligation that mentions no name and has no definitions. -/
@[expose] public def ClosedObl (o : Obl) : Prop :=
  (∀ q ∈ o.pc, LExpr.freeVars q.2.1 = []) ∧ LExpr.freeVars o.cond = [] ∧ o.defs = []

/-- A dead-branch obligation whose path condition and condition mention only names of `G` or
    `Dg`, and which has no definitions. -/
@[expose] public def DeadOblScoped (G Dg : NameSet) (o : Obl) : Prop :=
  (∀ q ∈ o.pc, ∀ p ∈ LExpr.freeVars q.2.1, G p ∨ Dg p) ∧
    (∀ p ∈ LExpr.freeVars o.cond, G p ∨ Dg p) ∧ o.defs = []

/-- A closed obligation is `DeadOblScoped` for every `G` and `Dg`. -/
public theorem ClosedObl.deadG {o : Obl} (h : ClosedObl o) (G Dg : NameSet) :
    DeadOblScoped G Dg o :=
  ⟨fun q hq p hp => (by rw [h.1 q hq] at hp; cases hp),
    fun p hp => (by rw [h.2.1] at hp; cases hp), h.2.2⟩

/-- What the run keeps of annotations, for the havoc names `G` and the definitions' symbols
    `Dg`: every definition of a path still to run or of the tree has its symbol's names in `Dg`;
    `Dg` holds only symbols below the counter; `G` and `Dg` together give each name one
    annotation; and every dead-branch obligation is closed (`ClosedObl`). -/
private def TypG {C σ : Type} (pre : String) (G Dg : NameSet) (s : DState C σ) : Prop :=
  (∀ k ∈ s.liveKeys, ∀ d ∈ k.2.1.defs, ∀ p ∈ LExpr.freeVars d.sym, Dg p) ∧
    (∀ d, TreeDef s.nodes d → ∀ p ∈ LExpr.freeVars d.sym, Dg p) ∧
    (∀ p, Dg p → ∃ k < s.next, ∃ nm, p.1 = symIdent pre k nm) ∧
    KnownFunctional (fun p => G p ∨ Dg p) ∧ ∀ o ∈ s.dead, ClosedObl o

/-- `TypG` carries over to a state with the same tree up to status, the same paths still to run
    up to order, the same counter and the same dead-branch obligations. -/
private theorem TypG.transfer {C σ : Type} {pre : String} {G Dg : NameSet}
    {s u : DState C σ} (hn : Strip u.nodes s.nodes)
    (hk : u.liveKeys.Perm s.liveKeys) (hx : u.next = s.next) (hd : u.dead = s.dead)
    (h : TypG pre G Dg s) : TypG pre G Dg u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun k hk' => h1 k (hk.mem_iff.1 hk'), fun d hd' => h2 d (hd'.strip hn), hx ▸ h3, h4,
    hd ▸ h5⟩

/-- Opening a join keeps the dead-branch obligations. -/
private theorem openJoin_dead {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (s : DState C σ) (e : Entry C σ) (outs : Outcomes C) :
    (openJoin sh s e outs).1.dead = s.dead := by
  unfold openJoin
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- From `st` to `st'`: if every obligation of `st` keeps a suffix of `st`'s choices, every
    obligation of `st'` keeps one of `st'`'s, and `st'` extends `st`'s choices. -/
private def ChSuf (st st' : PathState) : Prop :=
  ((∀ o ∈ st.segment, o.choices <:+ st.choices) →
    ∀ o ∈ st'.segment, o.choices <:+ st'.choices) ∧ st.choices <:+ st'.choices

/-- `ChSuf` is a `StepRel`. -/
private instance (c : ExploreCfg) : StepRel c ChSuf where
  refl _ := ⟨id, List.suffix_refl _⟩
  trans h₁ h₂ := ⟨fun h => h₂.1 (h₁.1 h), h₁.2.trans h₂.2⟩
  choose _ _ _ := ⟨fun h o ho => (h o ho).trans (List.suffix_cons _ _), List.suffix_cons _ _⟩
  pc _ _ := ⟨id, List.suffix_refl _⟩
  record st o _ _ hc := ⟨fun h o' ho' => by
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact hc ▸ List.suffix_refl _
    · exact h o' ho', List.suffix_refl _⟩
  name _ _ _ _ := ⟨id, List.suffix_refl _⟩

/-- Under the policy that never merges, a step of a path still to run, of a body whose steps
    meet `StepRels` and `StepKnown` for `In` and skip only closed checks, keeps the scoping
    invariant, for the havoc names grown by the symbols the step draws. -/
private theorem stepPath_scope {scfg : ExploreCfg} {C σ : Type} {R : Run scfg C σ}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} (hrels : StepRels R.sh)
    (hkn : StepKnown R.sh In) (hsk : ∀ k outs, ∀ o ∈ R.sh.skippedObls k outs, ClosedObl o)
    (hpol : R.pol = MergePolicy.never) (hcol : R.collect = true) {B G : NameSet}
    (s : DState C σ) (e : Entry C σ) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hI : ScopeInvG scfg.pre In B G s)
    {Dg : NameSet} (hT : TypG scfg.pre G Dg s) (hE : LiveG scfg.pre In B G s.next (e.cfg, e.st))
    (hE7 : ∀ d ∈ e.st.defs, ∀ p ∈ LExpr.freeVars d.sym, Dg p) :
    s.next ≤ (stepPath R s e).next ∧ ∃ G' Dg', NameSubset G G' ∧
      ScopeInvG scfg.pre In B G' (stepPath R s e) ∧ TypG scfg.pre G' Dg' (stepPath R s e) := by
  have hend : ∀ status, s.next ≤ (endPath R s e status).next ∧
      ∃ G' Dg', NameSubset G G' ∧ ScopeInvG scfg.pre In B G' (endPath R s e status) ∧
        TypG scfg.pre G' Dg' (endPath R s e status) := fun status => by
    obtain ⟨hn, -, hl⟩ := endPath_keys hpol hcol s e status hs
    have hx := (endPath_frame (R := R) hpol s e status).2
    exact ⟨Nat.le_of_eq hx.symm, G, Dg, nsub_refl _,
      hI.transfer (hn ▸ strip_setStatus _ _ _) hl hx,
      hT.transfer (hn ▸ strip_setStatus _ _ _) hl hx (endPath_dead hpol s e status)⟩
  obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩ := hE
  unfold stepPath
  split
  · exact hend _
  · split
    · exact hend _
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact hend _
      -- The step's facts, from a start with the path's choices, definitions and condition.
      have hrel : ∀ (Rl : PathState → PathState → Prop) [StepRel scfg Rl],
          ∀ o ∈ outs, Rl (stepInput R.sh e.cfg e.st s.next) o.2 := by
        intro Rl _
        rw [← houts]
        exact (hrels (b + 1) e.cfg _).1 Rl
      have hagree : ∀ o ∈ outs, ∀ o' ∈ outs,
          o.2.choices = o'.2.choices ∧ o.2.defs = o'.2.defs := by
        rw [← houts]
        exact (hrels (b + 1) e.cfg _).2
      obtain ⟨F, hE2⟩ := hE2
      have hK : ∀ o ∈ outs, PathIn scfg.pre B o.2 ∧
          (∀ k', o.1 = .ok k' → In F (PathKnown B o.2) k') := by
        intro o ho
        rw [← houts] at ho
        exact hkn F B (b + 1) e.cfg e.st s.next hE4 hE2 hE1 o ho
      have hsn : (stepInput R.sh e.cfg e.st s.next).next = s.next := rfl
      have hCr := hrel (CounterGrows scfg.pre)
      have hGr := hrel Grows
      have hCS := hrel ChSuf
      have hD0 : DefForm scfg.pre s.next e.st.defs := hE5.mono hE4
      have hcr : ∀ o ∈ outs, _ := fun o ho => cr_facts (hCr o ho) hD0
      -- The obligations a step records.
      have hob : ∀ o ∈ outs, ∀ ob ∈ o.2.segment, OblIn scfg.pre B ob ∧
          ob.choices <:+ o.2.choices ∧ ob.defs <:+ o.2.defs := by
        intro o ho ob hob
        refine ⟨(hK o ho).1.segment ob hob, (hCS o ho).1 (fun _ h => by cases h) ob hob, ?_⟩
        obtain ⟨new, h1, h2⟩ := hGr o ho
        have : o.2.segment = new := by rw [h1]; exact List.append_nil _
        rw [this] at hob
        exact (h2.mem_ext ob hob).2
      have hN : s.next ≤ (recordStep R s e outs).next ∧
          ∀ x ∈ outs, x.2.next ≤ (recordStep R s e outs).next := by
        unfold recordStep
        exact foldl_max_le _ (fun n x => ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩) outs _
      let G' : NameSet := fun x => G x ∨ ∃ o ∈ outs, ChVars o.2.choices x
      have hGG : NameSubset G G' := fun x h => Or.inl h
      -- A havoc name of `G'` is one of `G`, or a symbol a step's outcome drew.
      have hGo : ∀ x, G' x → G x ∨ ∃ o ∈ outs, ∃ k name, s.next ≤ k ∧ k < o.2.next ∧
          x.1 = symIdent scfg.pre k name ∧ ∀ d ∈ o.2.defs, d.idx ≠ k := by
        intro x hx
        rcases hx with hx | ⟨o, ho, hx⟩
        · exact Or.inl hx
        · rcases (hcr o ho).2.2 x hx with h | ⟨k, name, h1, h2, h3, h4⟩
          · exact Or.inl (hE3 x h)
          · exact Or.inr ⟨o, ho, k, name, h1, h2, h3, h4⟩
      -- An index below the counter not that of a symbol in `G` is not that of one in `G'`.
      have hold : ∀ k, k < s.next → ¬ SymIndexIn scfg.pre G k → ¬ SymIndexIn scfg.pre G' k := by
        intro k hk hng ⟨x, name, hx, hxe⟩
        rcases hGo x hx with h | ⟨o, ho, k', name', h1, -, h3, -⟩
        · exact hng ⟨x, name, h, hxe⟩
        · have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h3)
          omega
      -- No definition of an outcome has the index of a symbol in `G'`.
      have hdisj : ∀ o ∈ outs, ∀ d ∈ o.2.defs, ¬ SymIndexIn scfg.pre G' d.idx := by
        intro o ho d hd
        rcases (hcr o ho).2.1 d hd with hd0 | hge
        · exact hold _ (Nat.lt_of_lt_of_le (hE5.1 d hd0).1 hE4) (hE6 d hd0)
        · intro ⟨x, name, hx, hxe⟩
          rcases hGo x hx with h | ⟨o', ho', k, name', h1, -, h3, h4⟩
          · obtain ⟨k', hk', name'', h'⟩ := hI.2.1 x h
            have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h')
            omega
          · have hk := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h3)
            exact h4 d (by rw [← (hagree o ho o' ho').2]; exact hd) hk
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      have hf3 := openJoin_frame R.sh (recordStep R s e outs) e outs
      have hd3 : (openJoin R.sh (recordStep R s e outs) e outs).1.dead =
          s.dead ++ R.sh.skippedObls e.cfg outs := by
        rw [openJoin_dead]
        rfl
      generalize (recordStep R s e outs).next = N at hN hf3
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 hk3 hf3 hd3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 hk3 hf3 hd3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      have hx3' : s3.next = N := hf3.2
      obtain ⟨pc1, pc2⟩ := placeInTree_content s.nodes e outs
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at pc1 pc2
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at pc1 pc2 ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      obtain ⟨-, -, -, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      obtain ⟨g1, -, -⟩ := foldr_fresh hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f5 := foldr_dead hpol e b outs mkJoin s.nextRegion targets { s3 with nodes }
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f4 g1 f5 ⊢
      have hu : u.next = N := g1.trans hx3'
      have hud : u.dead = s.dead ++ R.sh.skippedObls e.cfg outs := f5.trans hd3
      have hk4 : u.liveKeys.Perm
          (targets.flatMap (fun t => outKeys e.st.pc t.1 t.2.1 t.2.2.1) ++ s.liveKeys) := by
        have : ({ s3 with nodes } : DState C σ).liveKeys = s3.liveKeys := rfl
        rw [this, hk3'] at f4
        exact f4
      -- The names an outcome knows are in `G'` or its definitions'.
      have hkn : ∀ o ∈ outs, ∀ (chs : List Choice) (defs : List Def), chs <:+ o.2.choices →
          NameSubset (KnownNames B chs defs) (fun x => G' x ∨ DefVars defs x) := by
        intro o ho chs defs hc x hx
        rcases hx with hx | hx | hx
        · exact Or.inl (Or.inl (hI.1 x hx))
        · obtain ⟨e', he', hv⟩ := hx
          exact Or.inl (Or.inr ⟨o, ho, e', hc.subset he', hv⟩)
        · exact Or.inr hx
      -- A new obligation is `OblScoped`.
      have hoblG : ∀ o ∈ outs, ∀ ob ∈ o.2.segment, OblScoped scfg.pre G' N ob := by
        intro o ho ob hob'
        obtain ⟨⟨h1, h2, h3⟩, hc, hd⟩ := hob o ho ob hob'
        have hsub := hkn o ho ob.choices ob.defs hc
        exact ⟨⟨fun p hp => (h1 p hp).mono hsub,
          fun newer d older he' => ((h3 newer d older he').1).mono
            (hkn o ho ob.choices older hc),
          ((hcr o ho).1.suffix hd).mono (hN.2 o ho)⟩, h2.mono hsub⟩
      -- An outcome's point is `PointScoped`.
      have hptG : ∀ o ∈ outs, PointScoped scfg.pre G' N o.2.snap := by
        intro o ho
        have hp := (hK o ho).1
        exact ⟨fun p hp' => (hp.pc p hp').mono (hkn o ho _ _ (List.suffix_refl _)),
          fun newer d older he' => ((hp.defs newer d older he').1).mono
            (hkn o ho _ older (List.suffix_refl _)),
          (hcr o ho).1.mono (hN.2 o ho)⟩
      let Dg' : NameSet := fun p => Dg p ∨ ∃ o ∈ outs, DefVars o.2.defs p
      -- The names of the path the step starts from are in `G` or `Dg`.
      have hKe : ∀ q, PathKnown B e.st q → G q ∨ Dg q := by
        intro q hq
        rcases hq with hq | hq | ⟨d, hd, hq⟩
        · exact Or.inl (hI.1 q hq)
        · exact Or.inl (hE3 q hq)
        · exact Or.inr (hE7 d hd q hq)
      -- A name of `G'` or `Dg'` is one of `G` or `Dg`, or one an outcome knows at an index from
      -- the counter on.
      have hnew : ∀ q, (G' q ∨ Dg' q) → (G q ∨ Dg q) ∨ ∃ o ∈ outs, PathKnown B o.2 q ∧
          ∃ k, s.next ≤ k ∧ ∃ nm, q.1 = symIdent scfg.pre k nm := by
        intro q hq
        rcases hq with (hq | ⟨o, ho, hq⟩) | (hq | ⟨o, ho, ⟨d, hd, hq⟩⟩)
        · exact Or.inl (Or.inl hq)
        · rcases (hcr o ho).2.2 q hq with h | ⟨k, nm, h1, -, h3, -⟩
          · exact Or.inl (Or.inl (hE3 q h))
          · exact Or.inr ⟨o, ho, Or.inr (Or.inl hq), k, h1, nm, h3⟩
        · exact Or.inl (Or.inr hq)
        · rcases (hcr o ho).2.1 d hd with hd0 | hge
          · exact Or.inl (Or.inr (hE7 d hd0 q hq))
          · obtain ⟨ty, nm, hsy⟩ := ((hcr o ho).1.1 d hd).2
            rw [hsy] at hq
            exact Or.inr ⟨o, ho, Or.inr (Or.inr ⟨d, hd, hsy ▸ hq⟩), d.idx, hge, nm,
              freeVars_mkSym hq⟩
      -- A name of `G` or `Dg` is at an index below the counter.
      have hlow : ∀ q, (G q ∨ Dg q) → ∃ k < s.next, ∃ nm, q.1 = symIdent scfg.pre k nm := by
        intro q hq
        rcases hq with hq | hq
        · exact hI.2.1 q hq
        · exact hT.2.2.1 q hq
      refine ⟨hu ▸ hN.1, G', Dg', hGG, ⟨fun x hx => Or.inl (hI.1 x hx), ?_, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [hu]
        rcases hGo x hx with h | ⟨o, ho, k, name, -, h2, h3, -⟩
        · obtain ⟨k, hk, name, h'⟩ := hI.2.1 x h
          exact ⟨k, by omega, name, h'⟩
        · exact ⟨k, Nat.lt_of_lt_of_le h2 (hN.2 o ho), name, h3⟩
      · intro k hk
        rw [hu]
        rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
        · obtain ⟨t, ht, c', hc', rfl⟩ := mem_outKeys_flatMap h
          have hto : (t.1, t.2.1) ∈ outs := pc2 t ht
          have hpk := hK _ hto
          refine ⟨⟨hpk.1.pc, (fun _ h => by cases h), hpk.1.defs, hpk.1.memo, hpk.1.kfun,
            hpk.1.below, hpk.1.types, hpk.1.defFv⟩,
            ⟨F, hpk.2 c' hc'⟩, fun x hx => Or.inr ⟨_, hto, hx⟩, hN.2 _ hto, (hcr _ hto).1,
            hdisj _ hto⟩
        · obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hI.2.2.1 k h
          exact ⟨l1, l2, fun x hx => hGG x (l3 x hx), Nat.le_trans l4 hN.1, l5,
            fun d hd => hold _ (Nat.lt_of_lt_of_le (l5.1 d hd).1 l4) (l6 d hd)⟩
      · intro i n hn
        obtain ⟨m, hm, hem⟩ := f1.get hn
        obtain ⟨-, h2, h3, -, -⟩ := strip_eq hem
        rw [hu, ← h2, ← h3]
        rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
        · obtain ⟨q1, q2⟩ := hI.2.2.2.1 i n0 hn0
          refine ⟨hs0 ▸ q1.mono hGG (by omega), fun ob hob' => ?_⟩
          rcases ho0 ob hob' with h | ⟨o, ho, h⟩
          · exact (q2 ob h).mono hGG (by omega)
          · exact hoblG o ho ob h
        · exact ⟨hs0 ▸ hptG o ho, fun ob hob' => hoblG o ho ob (ho0 ob hob')⟩
      · intro d hd
        obtain ⟨i, m, hm, hdm⟩ := hd.strip f1
        rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
        · have hold' : ∀ d', TreeDef s.nodes d' → ¬ SymIndexIn scfg.pre G' d'.idx := by
            intro d' ⟨i', n', hn', hd'⟩
            have hlt : d'.idx < s.next := by
              obtain ⟨q1, q2⟩ := hI.2.2.2.1 i' n' hn'
              rcases hd' with hd' | ⟨o', ho', hd'⟩
              · exact (q1.2.2.1 d' hd').1
              · exact ((q2 o' ho').1.2.2.1 d' hd').1
            exact hold _ hlt (hI.2.2.2.2 d' ⟨i', n', hn', hd'⟩)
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

      · -- Every path still to run has its definitions' symbols in `Dg'`.
        intro k hk d hd q hq
        rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
        · obtain ⟨t, ht, c', -, rfl⟩ := mem_outKeys_flatMap h
          exact Or.inr ⟨_, pc2 t ht, d, hd, hq⟩
        · exact Or.inl (hT.1 k h d hd q hq)
      · -- So does every definition of the tree.
        intro d hd q hq
        obtain ⟨i, m, hm, hdm⟩ := hd.strip f1
        rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
        · rcases hdm with hdm | ⟨ob, hob', hdm⟩
          · have : m.startDefs = n0.startDefs := congrArg Prod.snd hs0
            exact Or.inl (hT.2.1 d ⟨i, n0, hn0, Or.inl (this ▸ hdm)⟩ q hq)
          · rcases ho0 ob hob' with h | ⟨o, ho, h⟩
            · exact Or.inl (hT.2.1 d ⟨i, n0, hn0, Or.inr ⟨ob, h, hdm⟩⟩ q hq)
            · exact Or.inr ⟨o, ho, d, (hob o ho ob h).2.2.subset hdm, hq⟩
        · rcases hdm with hdm | ⟨ob, hob', hdm⟩
          · have : m.startDefs = o.2.defs := congrArg Prod.snd hs0
            exact Or.inr ⟨o, ho, d, this ▸ hdm, hq⟩
          · exact Or.inr ⟨o, ho, d, (hob o ho ob (ho0 ob hob')).2.2.subset hdm, hq⟩
      · -- `Dg'` holds only symbols below the counter.
        intro q hq
        rw [hu]
        rcases hq with hq | ⟨o, ho, d, hd, hq⟩
        · obtain ⟨k, hk, nm, h⟩ := hT.2.2.1 q hq
          exact ⟨k, by omega, nm, h⟩
        · obtain ⟨hlt, ty, nm, hsy⟩ := (hcr o ho).1.1 d hd
          rw [hsy] at hq
          exact ⟨d.idx, Nat.lt_of_lt_of_le hlt (hN.2 o ho), nm, freeVars_mkSym hq⟩
      · -- `G'` and `Dg'` give each name one annotation.
        refine ⟨fun x t t' h1 h2 => ?_, fun q hq => ?_⟩
        · rcases hnew _ h1 with h1 | ⟨o, ho, k1, n1, hk1, nm1, he1⟩ <;>
            rcases hnew _ h2 with h2 | ⟨o', ho', k2, n2, hk2, nm2, he2⟩
          · exact hT.2.2.2.1.1 x t t' h1 h2
          · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h1
            have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he2)
            omega
          · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h2
            have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he1)
            omega
          · have k1' : PathKnown B o'.2 (x, t) := by
              show KnownNames B o'.2.choices o'.2.defs (x, t)
              rw [← (hagree o ho o' ho').1, ← (hagree o ho o' ho').2]
              exact k1
            exact (hK o' ho').1.kfun.1 x t t' k1' k2
        · rcases hnew _ hq with h | ⟨o, ho, h, -⟩
          · exact hT.2.2.2.1.2 q h
          · exact (hK o ho).1.kfun.2 q h
      · -- Every dead-branch obligation is closed.
        intro o ho
        rw [hud, ← Array.mem_toList_iff, Array.toList_appendList, List.mem_append,
          Array.mem_toList_iff] at ho
        rcases ho with ho | ho
        · exact hT.2.2.2.2 o ho
        · exact hsk e.cfg outs o ho

/-- The tree is scoped for some havoc names `G` and bound `N`: every point and obligation is
    `PointScoped`/`OblScoped`, and no definition of the tree has the index of a symbol in `G`. -/
@[expose] public def TreeScoped (pre : String) (nodes : Array Node) : Prop :=
  ∃ (G : NameSet) (N : Nat),
    (∀ (i : Nat) n, nodes[i]? = some n → PointScoped pre G N n.startSnap ∧
      ∀ o ∈ n.obls.toList, OblScoped pre G N o) ∧
    ∀ d, TreeDef nodes d → ¬ SymIndexIn pre G d.idx

/-- `TreeScoped` depends only on the nodes' parts. -/
private theorem TreeScoped.strip {pre : String} {a b : Array Node} (h : Strip a b)
    (hb : TreeScoped pre b) : TreeScoped pre a := by
  obtain ⟨G, N, h1, h2⟩ := hb
  refine ⟨G, N, fun i n hi => ?_, fun d hd => h2 d (hd.strip h)⟩
  obtain ⟨m, hm, he⟩ := h.get hi
  obtain ⟨-, e2, e3, -, -⟩ := strip_eq he
  rw [← e2, ← e3]
  exact h1 i m hm

/-- The tree and the checks no path reached are typed for some havoc names `G` and
    definitions' symbols `Dg`: the tree is scoped (as `TreeScoped`), its definitions' symbols are
    in `Dg`, `G` and `Dg` together give each name one annotation, and every check no path
    reached is closed (`ClosedObl`). -/
@[expose] public def RunTyped (pre : String) (nodes : Array Node) (unreached : List Obl) :
    Prop :=
  ∃ (G Dg : NameSet) (N : Nat),
    (∀ (i : Nat) n, nodes[i]? = some n → PointScoped pre G N n.startSnap ∧
      ∀ o ∈ n.obls.toList, OblScoped pre G N o) ∧
    (∀ d, TreeDef nodes d → ¬ SymIndexIn pre G d.idx) ∧
    (∀ d, TreeDef nodes d → ∀ p ∈ LExpr.freeVars d.sym, Dg p) ∧
    KnownFunctional (fun p => G p ∨ Dg p) ∧ ∀ o ∈ unreached, ClosedObl o

/-- Every check of a typed run that no path reached is closed. -/
public theorem RunTyped.unreached_closed {pre : String} {nodes : Array Node} {unreached : List Obl}
    (h : RunTyped pre nodes unreached) : ∀ o ∈ unreached, ClosedObl o := by
  obtain ⟨_, _, _, -, -, -, -, h5⟩ := h
  exact h5

/-- A typed run's tree is scoped. -/
private theorem RunTyped.treeScoped {pre : String} {nodes : Array Node} {unreached : List Obl}
    (h : RunTyped pre nodes unreached) : TreeScoped pre nodes := by
  obtain ⟨G, -, N, h1, h2, -⟩ := h
  exact ⟨G, N, h1, h2⟩

/-- `RunTyped` depends only on the nodes' parts. -/
private theorem RunTyped.strip {pre : String} {a b : Array Node} {un : List Obl}
    (h : Strip a b) (hb : RunTyped pre b un) : RunTyped pre a un := by
  obtain ⟨G, Dg, N, h1, h2, h3, h4, h5⟩ := hb
  refine ⟨G, Dg, N, fun i n hi => ?_, fun d hd => h2 d (hd.strip h),
    fun d hd => h3 d (hd.strip h), h4, h5⟩
  obtain ⟨m, hm, he⟩ := h.get hi
  obtain ⟨-, e2, e3, -, -⟩ := strip_eq he
  rw [← e2, ← e3]
  exact h1 i m hm

/-- Recording the paths still to run when the run stops early keeps the dead-branch
    obligations. -/
private theorem markUnfinished_dead {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (s : DState C σ) (status : NodeStatus) :
    (markUnfinished sh s status true).dead = s.dead := by
  have key : ∀ (l : List (Entry C σ)) (t : DState C σ),
      (l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := if true then s.ended.push (Ended.ofEntry sh e status)
                   else s.ended }) t).dead = t.dead := by
    intro l
    induction l with
    | nil => intro t; rfl
    | cons y l ih => intro t; simp only [List.foldl_cons]; exact ih _
  exact key _ s

/-- Putting every waiting path back on the worklist keeps the dead-branch obligations. -/
private theorem releaseWaiting_dead {C σ : Type} (s : DState C σ) :
    (releaseWaiting s).dead = s.dead := by
  unfold releaseWaiting
  exact foldl_frameD (g := fun (s : DState C σ) (p : Entry C σ) =>
    { s with work := { p with joins := [] } :: s.work }) (fun _ _ => rfl) _ _

/-- An obligation `firstPerCheck` keeps is one of its input. -/
private theorem mem_of_mem_firstPerCheck {o : Obl}
    {seen : Std.HashMap String (Array (MetaData Expression))} {os : List Obl}
    (h : o ∈ firstPerCheck seen os) : o ∈ os := by
  have key : ∀ (os : List Obl) (p : Std.HashMap String (Array (MetaData Expression)) × List Obl),
      o ∈ (os.foldl (fun p o' => if checkReached p.1 (checkOf o') then p
        else (addCheck p.1 (checkOf o'), o' :: p.2)) p).2 → o ∈ p.2 ∨ o ∈ os := by
    intro os
    induction os with
    | nil => intro p h; exact .inl h
    | cons o' os ih =>
      intro p h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | h
      · split at h
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr List.mem_cons_self
          · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  unfold firstPerCheck at h
  rcases key os _ (List.mem_reverse.1 h) with h | h
  · simp at h
  · exact h

/-- The result of a state `u` with the tree of a state `s` that keeps both invariants, up to
    status, whose unreached checks are dead-branch obligations of `s`, is `RunTyped`. -/
private theorem runTyped_of {C σ : Type} {pre : String}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} {B G Dg : NameSet}
    {s u : DState C σ} (hI : ScopeInvG pre In B G s) (hT : TypG pre G Dg s)
    (hn : Strip u.nodes s.nodes) (hd : u.dead = s.dead) :
    RunTyped pre (done u).nodes (done u).unreached := by
  refine RunTyped.strip hn ⟨G, Dg, s.next, hI.2.2.2.1, hI.2.2.2.2, hT.2.1, hT.2.2.2.1,
    fun o ho => ?_⟩
  simp only [done] at ho
  exact hT.2.2.2.2 o (Array.mem_toList_iff.1 (hd ▸ mem_of_mem_firstPerCheck ho))

/-- Under the policy that never merges, the explorer's loop over a body whose steps meet
    `StepRels` and `StepKnown` for `In` and skip only closed checks keeps the scoping and
    annotation invariants to its end, where the run is `RunTyped`. -/
private theorem go_scope {scfg : ExploreCfg} {C σ : Type} {R : Run scfg C σ}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} (hrels : StepRels R.sh)
    (hkn : StepKnown R.sh In) (hsk : ∀ k outs, ∀ o ∈ R.sh.skippedObls k outs, ClosedObl o)
    (hpol : R.pol = MergePolicy.never) (hcol : R.collect = true) {B : NameSet} :
    ∀ (fuel : Nat) (s : DState C σ), s.WF →
      (∃ G Dg, ScopeInvG scfg.pre In B G s ∧ TypG scfg.pre G Dg s) →
      RunTyped scfg.pre (exploreWith.go R.sh R finT fuel s).result.nodes
        (exploreWith.go R.sh R finT fuel s).result.unreached := by
  have hfin : ∀ (s : DState C σ) status,
      (∃ G Dg, ScopeInvG scfg.pre In B G s ∧ TypG scfg.pre G Dg s) →
      RunTyped scfg.pre (done (markUnfinished R.sh s status true)).nodes
        (done (markUnfinished R.sh s status true)).unreached := by
    intro s status ⟨G, Dg, hI, hT⟩
    exact runTyped_of hI hT (markUnfinished_strip R.sh s status) (markUnfinished_dead _ _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hI
    simp only [exploreWith.go, hcol]
    exact hfin s _ hI
  | succ fuel ih =>
    intro s hs hI
    simp only [exploreWith.go, hcol]
    split
    · exact hfin s _ hI
    · split
      · rename_i hwork
        split
        · obtain ⟨G, Dg, hI, hT⟩ := hI
          exact runTyped_of hI hT (Strip.refl _) rfl
        · obtain ⟨G, Dg, hI, hT⟩ := hI
          obtain ⟨hn, -, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2
            ⟨G, Dg, hI.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2,
              hT.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2
                (releaseWaiting_dead s)⟩
      · rename_i e rest hwork
        obtain ⟨G, Dg, hI, hT⟩ := hI
        let s0 : DState C σ := { s with work := rest }
        have hls : s.liveKeys = e.key :: s0.liveKeys := by
          simp [DState.liveKeys, DState.live, hwork, s0]
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        obtain ⟨h1, h2, h3, h4, h5⟩ := hI
        have hI0 : ScopeInvG scfg.pre In B G s0 :=
          ⟨h1, h2, fun k hk => h3 k (hls ▸ List.mem_cons_of_mem _ hk), h4, h5⟩
        obtain ⟨t1, t2, t3, t4, t5⟩ := hT
        have hT0 : TypG scfg.pre G Dg s0 :=
          ⟨fun k hk => t1 k (hls ▸ List.mem_cons_of_mem _ hk), t2, t3, t4, t5⟩
        have hE := h3 e.key (hls ▸ List.mem_cons_self ..)
        have hE7 := t1 e.key (hls ▸ List.mem_cons_self ..)
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        obtain ⟨-, G', Dg', -, hI', hT'⟩ :=
          stepPath_scope hrels hkn hsk hpol hcol s0 e hs0 he hI0 hT0 hE hE7
        exact ih _ hw1 ⟨G', Dg', hI', hT'⟩

/-- **The explorer's tree is scoped** (`RunTyped`): under the policy that never merges, for a
    body whose steps meet `StepRels` and `StepKnown` for `In` and skip only closed checks, from a
    start with no open joins, no choices, definitions, path condition or obligations, an empty
    memo, and a configuration `In` a set `B` of annotated names that gives each name one
    annotation, below the start's counter. -/
public theorem exploreWith_scoped {scfg : ExploreCfg} {C σ : Type} {sh : ProcBodyShape scfg C}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} (hrels : StepRels sh)
    (hkn : StepKnown sh In) (hsk : ∀ k outs, ∀ o ∈ sh.skippedObls k outs, ClosedObl o)
    {maxSteps : Nat} {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} {B : NameSet}
    (hj : start.joins = []) (hpc : start.st.pc = [])
    (hch : start.st.choices = []) (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    {F : Lambda.Factory CoreLParams} (hk : In F (PathKnown B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround) :
    RunTyped scfg.pre
      (exploreWith sh maxSteps start cl .never proc).result.nodes
      (exploreWith sh maxSteps start cl .never proc).result.unreached := by
  have hKB : ∀ p, PathKnown B start.st p → B p := by
    intro p hp
    rcases hp with hp | ⟨e, he, -⟩ | ⟨d, hd, -⟩
    · exact hp
    · rw [hch] at he; cases he
    · rw [hdefs] at hd; cases hd
  have hroot : ∀ (k : Nat) (n : Node),
      (#[{ parent := none, cond := none }] : Array Node)[k]? = some n →
      k = 0 ∧ n = { parent := none, cond := none } := by
    intro k n hk
    cases k with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | succ k => simp at hk
  have hm := go_scope (R := { sh, cl, pol := .never, proc }) hrels hkn hsk rfl rfl
    (B := B) maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨B, fun _ => False, ⟨nsub_refl _, hBb, fun k hk => ?_, fun i n hi => ?_, fun d hd => ?_⟩,
      ⟨fun k hk d hd => ?_, fun d hd => ?_, fun p hp => hp.elim,
        ⟨fun x t t' h1 h2 => hB.1 x t t' (h1.resolve_right id) (h2.resolve_right id),
          fun p hp => hB.2 p (hp.resolve_right id)⟩, fun o ho => by simp at ho⟩⟩
  · unfold exploreWith
    exact hm
  · simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    refine ⟨⟨(fun p hp => by simp [Entry.key, hpc] at hp),
      (fun o ho => by simp [Entry.key, hseg] at ho),
      (fun newer d older he => by
        simp only [Entry.key, hdefs] at he
        cases newer <;> simp at he), hmemo,
      ⟨fun x t t' h1 h2 => hB.1 x t t' (hKB _ h1) (hKB _ h2), fun p hp => hB.2 p (hKB _ hp)⟩,
      fun p hp => hBb p (hKB _ hp), htypes, fun d hd => by simp [Entry.key, hdefs] at hd⟩,
      ⟨F, hk⟩, fun x hx => ?_, Nat.le_refl _,
      ⟨(fun d hd => by simp [Entry.key, hdefs] at hd), by simp [Entry.key, hdefs]⟩,
      (fun d hd => by simp [Entry.key, hdefs] at hd)⟩
    obtain ⟨e, he, -⟩ := hx
    simp [Entry.key, hch] at he
  · obtain ⟨-, rfl⟩ := hroot i n hi
    refine ⟨⟨(fun p hp => by simp [Node.startSnap] at hp),
      (fun newer d older he => by simp [Node.startSnap] at he),
      ⟨(fun d hd => by simp [Node.startSnap] at hd), by simp [Node.startSnap]⟩⟩,
      (fun o ho => by simp at ho)⟩
  · obtain ⟨i, n, hi, hd⟩ := hd
    obtain ⟨-, rfl⟩ := hroot i n hi
    simp at hd
  · simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    simp [Entry.key, hdefs] at hd
  · obtain ⟨i, n, hi, hd⟩ := hd
    obtain ⟨-, rfl⟩ := hroot i n hi
    simp at hd

end Loop

/-! ## Procedures -/

/-- Adding closed checks no path reached keeps a run `RunTyped`. -/
private theorem addUnreached_typed {pre : String} {r : Result} {checks : List Obl}
    (h : RunTyped pre r.nodes r.unreached) (hc : ∀ o ∈ checks, ClosedObl o) :
    RunTyped pre (r.addUnreached checks).nodes (r.addUnreached checks).unreached := by
  rw [addUnreached_nodes]
  obtain ⟨G, Dg, N, h1, h2, h3, h4, h5⟩ := h
  refine ⟨G, Dg, N, h1, h2, h3, h4, fun o ho => ?_⟩
  unfold Result.addUnreached at ho
  split at ho
  · rcases List.mem_append.1 ho with ho | ho
    · exact h5 o ho
    · exact hc o (List.mem_filter.1 ho).1
  · exact h5 o ho

/-! ## The scoping the obligation program relies on -/

/-- The names of the symbols of the tree's definitions. -/
@[expose] public def TreeD (nodes : Array Node) : CoreIdent → Prop :=
  fun x => ∃ d, TreeDef nodes d ∧ d.symName? = some x

/-- A definition of the symbol at its index has that symbol's name. -/
private theorem symName_of_form {pre : String} {d : Def} {ty : LMonoTy} {name : String}
    (h : d.sym = mkSym pre d.idx ty name) : d.symName? = some (symIdent pre d.idx name) := by
  simp only [Def.symName?, h, mkSym_eq]

/-- A name of the symbols of definitions `DefForm` is one of their names. -/
private theorem mem_symNames {pre : String} {N : Nat} {defs : List Def}
    (hd : DefForm pre N defs) {x : CoreIdent} {t : Option LMonoTy} (hx : DefVars defs (x, t)) :
    x ∈ defs.filterMap Def.symName? := by
  obtain ⟨d, hdm, hv⟩ := hx
  obtain ⟨ty', name, hs⟩ := (hd.1 d hdm).2
  rw [hs] at hv
  have := freeVars_mkSym hv
  exact List.mem_filterMap.2 ⟨d, hdm, by rw [symName_of_form hs]; exact congrArg some this.symm⟩

/-- The names of definitions `DefForm` are distinct. -/
private theorem symNames_nodup {pre : String} {N : Nat} :
    ∀ {defs : List Def}, DefForm pre N defs → (defs.filterMap Def.symName?).Nodup
  | [], _ => List.nodup_nil
  | d :: defs, hd => by
    have hrest : DefForm pre N defs :=
      ⟨fun d' h => hd.1 d' (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hd.2).2⟩
    obtain ⟨ty, name, hs⟩ := (hd.1 d (List.mem_cons_self ..)).2
    rw [List.filterMap_cons, symName_of_form hs]
    refine List.nodup_cons.2 ⟨fun hm => ?_, symNames_nodup hrest⟩
    obtain ⟨d', hd', he⟩ := List.mem_filterMap.1 hm
    obtain ⟨ty', name', hs'⟩ := (hrest.1 d' hd').2
    rw [symName_of_form hs'] at he
    have hidx := symIdent_index_inj _ _ _ _ _ (Option.some.inj he)
    exact (List.nodup_cons.1 hd.2).1 (List.mem_map.2 ⟨d', hd', hidx⟩)

/-- A name of `TreeD` is not one of the havoc names `G`. -/
private theorem treeD_not_G {pre : String} {nodes : Array Node} {G : NameSet}
    (hdis : ∀ d, TreeDef nodes d → ¬ SymIndexIn pre G d.idx)
    (hform : ∀ d, TreeDef nodes d → ∃ ty name, d.sym = mkSym pre d.idx ty name)
    {x : CoreIdent} (hD : TreeD nodes x) (t : Option LMonoTy) : ¬ G (x, t) := by
  intro hG
  obtain ⟨d, hd, hn⟩ := hD
  obtain ⟨ty, name, hs⟩ := hform d hd
  rw [symName_of_form hs] at hn
  exact hdis d hd ⟨(x, t), name, hG, (Option.some.inj hn).symm⟩

/-- **A scoped tree gives the scoping the obligation program relies on**, for the names `D`
    of its definitions' symbols: every point is `PtScoped`, and every obligation's condition
    mentions a name of `D` only if its definitions define it. -/
public theorem treeScoped_ptScoped {pre : String} {nodes : Array Node}
    (h : TreeScoped pre nodes) :
    (∀ Y, IsTreePoint nodes Y → PtScoped (TreeD nodes) Y) ∧
    (∀ (i : Nat) (n : Node), nodes[i]? = some n → ∀ o ∈ n.obls.toList, ∀ x ty,
      (x, ty) ∈ o.cond.freeVars → TreeD nodes x → x ∈ o.defs.filterMap Def.symName?) := by
  obtain ⟨G, N, hpts, hdis⟩ := h
  have hform : ∀ d, TreeDef nodes d → ∃ ty name, d.sym = mkSym pre d.idx ty name := by
    intro d ⟨i, n, hi, hd⟩
    obtain ⟨q1, q2⟩ := hpts i n hi
    rcases hd with hd | ⟨o, ho, hd⟩
    · exact (q1.2.2.1 d hd).2
    · exact ((q2 o ho).1.2.2.1 d hd).2
  have hnG := fun {x} (hD : TreeD nodes x) => treeD_not_G hdis hform hD
  -- A name of `D` among those of `G` or of definitions `DefForm` is one of their names.
  have hsc : ∀ {defs : List Def}, DefForm pre N defs → ∀ {x : CoreIdent} {t : Option LMonoTy},
      (G (x, t) ∨ DefVars defs (x, t)) → TreeD nodes x → x ∈ defs.filterMap Def.symName? := by
    intro defs hf x t hx hD
    rcases hx with hx | hx
    · exact absurd hx (hnG hD t)
    · exact mem_symNames hf hx
  -- A point of the tree that is `PointScoped` and whose definitions are the tree's is `PtScoped`.
  have hpt : ∀ Y : Snap, PointScoped pre G N Y → (∀ d ∈ Y.2, TreeDef nodes d) →
      PtScoped (TreeD nodes) Y := by
    intro Y hY hT
    obtain ⟨y1, y2, y3⟩ := hY
    refine ⟨fun d hd => ?_, symNames_nodup y3, fun newer older d he x ty hx hD => ?_,
      fun p hp x ty hx hD => ?_⟩
    · obtain ⟨ty, name, hs⟩ := (y3.1 d hd).2
      exact ⟨symExecLoc, symIdent pre d.idx name, ty, by rw [hs, mkSym_eq],
        ⟨d, hT d hd, symName_of_form hs⟩⟩
    · have hold : DefForm pre N older :=
        y3.suffix (by rw [he]; exact (List.suffix_cons d older).trans (List.suffix_append _ _))
      exact hsc hold ((y2 newer d older he) (x, ty) hx).1 hD
    · exact hsc y3 ((y1 p hp) (x, ty) hx).1 hD
  refine ⟨fun Y ⟨i, n, hi, hY⟩ => ?_, fun i n hi o ho x ty hx hD => ?_⟩
  · obtain ⟨q1, q2⟩ := hpts i n hi
    rcases hY with rfl | ⟨o, ho, rfl⟩
    · exact hpt _ q1 fun d hd => ⟨i, n, hi, Or.inl hd⟩
    · exact hpt _ (q2 o ho).1 fun d hd => ⟨i, n, hi, Or.inr ⟨o, ho, hd⟩⟩
  · obtain ⟨-, q2⟩ := hpts i n hi
    exact hsc (q2 o ho).1.2.2 ((q2 o ho).2 (x, ty) hx).1 hD

/-- `TreeScoped` survives replacing each obligation by one at the same point with the same
    condition. -/
public theorem treeScoped_map_obls {pre : String} {nodes : Array Node} (f : Obl → Obl)
    (hf : ∀ o, (f o).pc = o.pc ∧ (f o).defs = o.defs ∧ (f o).cond = o.cond)
    (h : TreeScoped pre nodes) :
    TreeScoped pre (nodes.map fun n => { n with obls := n.obls.map f }) := by
  obtain ⟨G, N, hpts, hdis⟩ := h
  have hget : ∀ (k : Nat) n, (nodes.map fun n => { n with obls := n.obls.map f })[k]? = some n →
      ∃ m, nodes[k]? = some m ∧ n = { m with obls := m.obls.map f } := by
    intro k n hk
    rw [Array.getElem?_map] at hk
    cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; exact ⟨m, rfl, (Option.some.inj hk).symm⟩
  have hsnap : ∀ o, (f o).snap = o.snap := fun o => by
    simp only [Obl.snap, (hf o).1, (hf o).2.1]
  refine ⟨G, N, fun i n hi => ?_, fun d ⟨i, n, hi, hd⟩ => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hget i n hi
    obtain ⟨q1, q2⟩ := hpts i m hm
    refine ⟨q1, fun o ho => ?_⟩
    simp only [Array.toList_map, List.mem_map] at ho
    obtain ⟨o0, ho0, rfl⟩ := ho
    have := q2 o0 ho0
    exact ⟨hsnap o0 ▸ this.1, by rw [(hf o0).2.2, (hf o0).2.1]; exact this.2⟩
  · obtain ⟨m, hm, rfl⟩ := hget i n hi
    refine hdis d ⟨i, m, hm, ?_⟩
    rcases hd with hd | ⟨o, ho, hd⟩
    · exact Or.inl hd
    · simp only [Array.toList_map, List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      exact Or.inr ⟨o0, ho0, (hf o0).2.1 ▸ hd⟩

/-! ## The start of a procedure's run -/

/-- Every term the store holds is the symbol `mkSym pre k ty name` for some `k < n`, and the
    store holds no other symbol at that index. -/
private def StoreSyms (pre : String) (n : Nat) (σ : RStore Expression) : Prop :=
  ∀ x v, σ x = some v → ∃ k < n, ∃ ty name, v = mkSym pre k ty name ∧
    ∀ x' v' ty' name', σ x' = some v' → v' = mkSym pre k ty' name' → ty' = ty

/-- Symbols at equal indices with equal annotations are equal, and an equality of symbols gives
    equal indices and types. -/
private theorem mkSym_inj {pre : String} {k k' : Nat} {ty ty' : LMonoTy} {name name' : String}
    (h : mkSym pre k ty name = mkSym pre k' ty' name') : k = k' ∧ ty = ty' := by
  simp only [mkSym_eq, LExpr.read.injEq, Option.some.injEq, true_and] at h
  exact ⟨symIdent_index_inj _ _ _ _ _ h.1, h.2⟩

/-- Binding a name to the symbol at the counter keeps `StoreSyms` past it. -/
private theorem storeSyms_fresh {pre : String} {n : Nat} {σ : RStore Expression}
    (h : StoreSyms pre n σ) (x : CoreIdent) (ty : LMonoTy) (name : String) :
    StoreSyms pre (n + 1) (RStore.update σ x (mkSym pre n ty name)) := by
  have hold : ∀ y w, σ y = some w → ∀ ty' name', w ≠ mkSym pre n ty' name' := by
    intro y w hy ty' name' hw
    obtain ⟨k, hk, ty'', name'', rfl, -⟩ := h y w hy
    have := (mkSym_inj hw).1
    omega
  intro y v hy
  unfold RStore.update at hy
  split at hy
  · cases hy
    refine ⟨n, Nat.lt_succ_self _, ty, name, rfl, fun x' v' ty' name' hx' hv' => ?_⟩
    unfold RStore.update at hx'
    split at hx'
    · cases hx'; exact ((mkSym_inj hv').2).symm
    · exact absurd hv' (hold _ _ hx' _ _)
  · obtain ⟨k, hk, ty0, name0, rfl, huniq⟩ := h y v hy
    refine ⟨k, by omega, ty0, name0, rfl, fun x' v' ty' name' hx' hv' => ?_⟩
    unfold RStore.update at hx'
    split at hx'
    · cases hx'
      have := (mkSym_inj hv').1
      omega
    · exact huniq x' v' ty' name' hx' hv'

/-- Binding a name to a term the store already holds keeps `StoreSyms`. -/
private theorem storeSyms_copy {pre : String} {n : Nat} {σ : RStore Expression}
    (h : StoreSyms pre n σ) (x y : CoreIdent) {v : Expression.Expr} (hv : σ y = some v) :
    StoreSyms pre n (RStore.update σ x v) := by
  obtain ⟨k0, hk0, ty0, name0, rfl, hu0⟩ := h y _ hv
  intro z w hz
  have hw : ∃ z', σ z' = some w := by
    unfold RStore.update at hz
    split at hz
    · cases hz; exact ⟨y, hv⟩
    · exact ⟨z, hz⟩
  obtain ⟨z', hz'⟩ := hw
  obtain ⟨k, hk, ty, name, rfl, huniq⟩ := h z' _ hz'
  refine ⟨k, hk, ty, name, rfl, fun x' v' ty' name' hx' hv' => ?_⟩
  unfold RStore.update at hx'
  split at hx'
  · cases hx'
    exact huniq y _ ty' name' hv hv'
  · exact huniq x' v' ty' name' hx' hv'

/-- The store a run of a procedure starts from holds only symbols, each the only one at its
    index, below the start's counter. -/
private theorem procStartStore_syms (cfg : ExploreCfg) (p : Procedure) :
    StoreSyms cfg.pre (procStartStore cfg p).2
      (@IStore.get _ (symLang cfg) _ (procStartStore cfg p).1) := by
  letI := symLang cfg
  unfold procStartStore
  have hf : ∀ (formals : List (CoreIdent × LMonoTy)) (σ0 : IStore Expression) (n0 : Nat),
      StoreSyms cfg.pre n0 σ0.get →
      StoreSyms cfg.pre (formals.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2
          y.1.name), x.2 + 1)) (σ0, n0)).2
        (formals.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1))
          (σ0, n0)).1.get := by
    intro formals
    induction formals with
    | nil => intro _ _ h; exact h
    | cons y ys ih =>
      intro σ0 n0 h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      rw [IStore.get_update]
      exact storeSyms_fresh h _ _ _
  have h0 : StoreSyms cfg.pre 0 (IStore.ofStore (fun _ => none) : IStore Expression).get :=
    fun _ _ h => by simp at h
  have h1 := hf (procFormals p) _ 0 h0
  generalize (procFormals p).foldl _ _ = r at h1
  obtain ⟨σ1, n1⟩ := r
  dsimp only at h1 ⊢
  have hc : ∀ (keys : List CoreIdent) (σ : IStore Expression), StoreSyms cfg.pre n1 σ.get →
      StoreSyms cfg.pre n1 (keys.foldl (fun σ x =>
        if p.header.outputs.keys.contains x then
          match σ.get x with
          | some v => σ.update (CoreIdent.mkOld x.name) v
          | none => σ
        else σ) σ).get := by
    intro keys
    induction keys with
    | nil => intro _ h; exact h
    | cons x xs ih =>
      intro σ h
      simp only [List.foldl_cons]
      refine ih _ ?_
      split
      · split
        · rename_i v hv
          rw [IStore.get_update]
          exact storeSyms_copy h _ x hv
        · exact h
      · exact h
  exact hc _ _ h1

/-- Every term of a run's start store is a symbol of a ground type, when the formals' types
    are ground. -/
private theorem procStartStore_ground (cfg : ExploreCfg) (p : Procedure)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround) :
    ∀ x v, @IStore.get _ (symLang cfg) _ (procStartStore cfg p).1 x = some v →
      ∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround := by
  letI := symLang cfg
  let GS : RStore Expression → Prop := fun σ =>
    ∀ x v, σ x = some v → ∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround
  have hupd : ∀ σ x v, GS σ → (∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround) →
      GS (RStore.update σ x v) := by
    intro σ x v h hv y w hy
    unfold RStore.update at hy
    split at hy
    · cases hy; exact hv
    · exact h y w hy
  unfold procStartStore
  have hf : ∀ (formals : List (CoreIdent × LMonoTy)), (∀ xt ∈ formals, xt.2.IsGround) →
      ∀ (σ0 : IStore Expression) (n0 : Nat), GS σ0.get →
      GS (formals.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2
          y.1.name), x.2 + 1)) (σ0, n0)).1.get := by
    intro formals
    induction formals with
    | nil => intro _ _ _ h; exact h
    | cons y ys ih =>
      intro hg σ0 n0 h
      simp only [List.foldl_cons]
      refine ih (fun xt hxt => hg xt (List.mem_cons_of_mem _ hxt)) _ _ ?_
      rw [IStore.get_update]
      exact hupd _ _ _ h ⟨_, _, _, rfl, hg y List.mem_cons_self⟩
  have h0 : GS (IStore.ofStore (fun _ => none) : IStore Expression).get :=
    fun _ _ h => by simp at h
  have h1 := hf (procFormals p) hsig _ 0 h0
  generalize (procFormals p).foldl _ _ = r at h1
  obtain ⟨σ1, n1⟩ := r
  dsimp only at h1 ⊢
  have hc : ∀ (keys : List CoreIdent) (σ : IStore Expression), GS σ.get →
      GS (keys.foldl (fun σ x =>
        if p.header.outputs.keys.contains x then
          match σ.get x with
          | some v => σ.update (CoreIdent.mkOld x.name) v
          | none => σ
        else σ) σ).get := by
    intro keys
    induction keys with
    | nil => intro _ h; exact h
    | cons x xs ih =>
      intro σ h
      simp only [List.foldl_cons]
      refine ih _ ?_
      split
      · split
        · rename_i v hv
          rw [IStore.get_update]
          exact hupd _ _ _ h (h x v hv)
        · exact h
      · exact h
  exact hc _ _ h1

/-- The declared types a run of a procedure starts with are ground, when the formals' types
    are. -/
private theorem procTypes_ground (p : Procedure) (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround) :
    ∀ (y : CoreIdent) (τ : LMonoTy), (procTypes p)[y]? = some τ → τ.IsGround := by
  unfold procTypes
  have hins : ∀ (tm : Std.TreeMap CoreIdent LMonoTy identCmp) (x : CoreIdent) (ty : LMonoTy),
      (∀ (y : CoreIdent) (τ : LMonoTy), tm[y]? = some τ → τ.IsGround) → ty.IsGround →
      ∀ (y : CoreIdent) (τ : LMonoTy), (tm.insert x ty)[y]? = some τ → τ.IsGround := by
    intro tm x ty ht hty y τ hy
    rw [Std.TreeMap.getElem?_insert] at hy
    split at hy
    · cases hy; exact hty
    · exact ht y τ hy
  have hf : ∀ (formals : List (CoreIdent × LMonoTy)), (∀ xt ∈ formals, xt.2.IsGround) →
      ∀ (tm : Std.TreeMap CoreIdent LMonoTy identCmp),
      (∀ (y : CoreIdent) (τ : LMonoTy), tm[y]? = some τ → τ.IsGround) →
      ∀ (y : CoreIdent) (τ : LMonoTy), (formals.foldl (fun tm (x, ty) =>
        (tm.insert x ty).insert (CoreIdent.mkOld x.name) ty) tm)[y]? = some τ → τ.IsGround := by
    intro formals
    induction formals with
    | nil => intro _ _ h; exact h
    | cons xt ys ih =>
      intro hg tm ht
      simp only [List.foldl_cons]
      have hx := hg xt List.mem_cons_self
      exact ih (fun xt hxt => hg xt (List.mem_cons_of_mem _ hxt)) _
        (hins _ _ _ (hins _ _ _ ht hx) hx)
  exact hf _ hsig _ fun _ _ h => by simp at h

/-- **What a procedure's run starts knowing.** For a factory meeting `ExplorerFactoryOK`, a
    procedure none of whose names the run's symbols could take (`ProcNamesFree`) and whose formals
    have ground types: the names `B` the terms of the start store mention give each name one
    annotation, are symbols below the start's counter, and the start store under `F` is `EnvIn`
    the names the start knows. -/
private theorem procStart_known (cfg : ExploreCfg) (p : Procedure) (extraNames : List String)
    (tag : String) {free : Bool} (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround) {F : Lambda.Factory CoreLParams}
    (hF : ExplorerFactoryOK F) :
    ∃ B : NameSet, KnownFunctional B ∧
      (∀ q, B q → ∃ k < (procStartStore (procCfg cfg p extraNames tag free) p).2, ∃ nm,
        q.1 = symIdent (procCfg cfg p extraNames tag free).pre k nm) ∧
      EnvIn (procCfg cfg p extraNames tag free) F (KnownNames B [] [])
        (@IEnv.mk Expression (symLang (procCfg cfg p extraNames tag free))
          (procStartStore (procCfg cfg p extraNames tag free) p).1 F) := by
  let c := procCfg cfg p extraNames tag free
  letI := symLang c
  have hss := procStartStore_syms c p
  have hbel := procStartStore_below cfg p extraNames tag free hfree
  let σ0 := @IStore.get _ (symLang c) _ (procStartStore c p).1
  let B : NameSet := fun q => ∃ x v, σ0 x = some v ∧ q ∈ LExpr.freeVars v
  have hBv : ∀ q, B q → ∃ k < (procStartStore c p).2, ∃ ty name,
      q = (symIdent c.pre k name, some ty) ∧
      ∀ x' v' ty' name', σ0 x' = some v' → v' = mkSym c.pre k ty' name' → ty' = ty := by
    intro q ⟨x, v, hv, hq⟩
    obtain ⟨k, hk, ty, name, rfl, hu⟩ := hss x v hv
    simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hq
    exact ⟨k, hk, ty, name, hq, hu⟩
  have hB : KnownFunctional B := by
    refine ⟨fun x t t' h1 h2 => ?_, fun q hq => ?_⟩
    · obtain ⟨k, -, ty, name, he, hu⟩ := hBv _ h1
      obtain ⟨x2, v2, hv2, hq2⟩ := h2
      obtain ⟨k2, -, ty2, name2, rfl, -⟩ := hss x2 v2 hv2
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hq2
      simp only [Prod.mk.injEq] at he
      have hkk := symIdent_index_inj _ _ _ _ _ (he.1.symm.trans hq2.1)
      subst hkk
      rw [he.2, hq2.2, hu x2 _ ty2 name2 hv2 rfl]
    · obtain ⟨x, v, hv, hq'⟩ := hq
      obtain ⟨k, ty, name, rfl, hg⟩ := procStartStore_ground c p hsig x v hv
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hq'
      subst hq'
      exact ⟨ty, rfl, hg⟩
  have hKB : ∀ q, KnownNames B [] [] q → B q := by
    intro q hq
    rcases hq with hq | ⟨e, he, -⟩ | ⟨d, hd, -⟩
    · exact hq
    · cases he
    · cases hd
  refine ⟨B, hB, fun q hq => ?_, fun x v hv => ⟨(hbel x v hv).1, fun q hq =>
    ⟨Or.inl ⟨x, v, hv, hq⟩, ((hbel x v hv).2 q hq).isSymName⟩⟩, hF,
    ⟨fun x t t' h1 h2 => hB.1 x t t' (hKB _ h1) (hKB _ h2), fun q hq => hB.2 q (hKB _ hq)⟩,
    rfl, fun x v hv => ?_⟩
  · obtain ⟨k, hk, _, name, rfl, _⟩ := hBv q hq
    exact ⟨k, hk, name, rfl⟩
  · obtain ⟨k, ty, name, rfl, -⟩ := procStartStore_ground c p hsig x v hv
    exact ⟨trivial, trivial⟩

/-- `RunTyped` survives replacing each obligation, in the tree and among the checks no path
    reached, by one at the same point with the same condition. -/
public theorem runTyped_map_obls {pre : String} {nodes : Array Node} {un : List Obl}
    (f : Obl → Obl) (hf : ∀ o, (f o).pc = o.pc ∧ (f o).defs = o.defs ∧ (f o).cond = o.cond)
    (h : RunTyped pre nodes un) :
    RunTyped pre (nodes.map fun n => { n with obls := n.obls.map f }) (un.map f) := by
  obtain ⟨G, Dg, N, h1, h2, h3, h4, h5⟩ := h
  have hget : ∀ (k : Nat) n, (nodes.map fun n => { n with obls := n.obls.map f })[k]? = some n →
      ∃ m, nodes[k]? = some m ∧ n = { m with obls := m.obls.map f } := by
    intro k n hk
    rw [Array.getElem?_map] at hk
    cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; exact ⟨m, rfl, (Option.some.inj hk).symm⟩
  have hsnap : ∀ o, (f o).snap = o.snap := fun o => by
    simp only [Obl.snap, (hf o).1, (hf o).2.1]
  have htd : ∀ d, TreeDef (nodes.map fun n => { n with obls := n.obls.map f }) d →
      TreeDef nodes d := by
    intro d ⟨i, n, hi, hd⟩
    obtain ⟨m, hm, rfl⟩ := hget i n hi
    refine ⟨i, m, hm, ?_⟩
    rcases hd with hd | ⟨o, ho, hd⟩
    · exact Or.inl hd
    · simp only [Array.toList_map, List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      exact Or.inr ⟨o0, ho0, (hf o0).2.1 ▸ hd⟩
  refine ⟨G, Dg, N, fun i n hi => ?_, fun d hd => h2 d (htd d hd), fun d hd => h3 d (htd d hd),
    h4, fun o ho => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hget i n hi
    obtain ⟨q1, q2⟩ := h1 i m hm
    refine ⟨q1, fun o ho => ?_⟩
    simp only [Array.toList_map, List.mem_map] at ho
    obtain ⟨o0, ho0, rfl⟩ := ho
    have := q2 o0 ho0
    exact ⟨hsnap o0 ▸ this.1, by rw [(hf o0).2.2, (hf o0).2.1]; exact this.2⟩
  · obtain ⟨o0, ho0, rfl⟩ := List.mem_map.1 ho
    obtain ⟨d1, d2, d3⟩ := h5 o0 ho0
    exact ⟨(hf o0).1 ▸ d1, (hf o0).2.2 ▸ d2, (hf o0).2.1 ▸ d3⟩

end Core.SymExec
