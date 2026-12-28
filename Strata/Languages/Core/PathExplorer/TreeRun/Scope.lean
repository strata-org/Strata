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
(`ClosedObl`), the run is `RunTyped`. `TreeRun.ScopeAny` shows the run of a structured or CFG
procedure `RunTyped` under any merge policy (`exploreProcWith_structured_typed`,
`exploreProcWith_cfg_typed`).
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
  · obtain ⟨e, ⟨c0, he, hce⟩, hv⟩ := hx
    rw [hch] at he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨t, ht, hte⟩ := List.mem_map.1 h
      subst hte
      cases hce
      refine Or.inr ⟨t.1, t.2.2, (hr t ht).1, (hr t ht).2, freeVars_mkSym hv, fun d hd' => ?_⟩
      rcases List.mem_append.1 hd' with h' | h'
      · intro heq
        exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨t, ht, rfl⟩) _
          (List.mem_map.2 ⟨d, h', rfl⟩) heq.symm
      · have := (hd.1 d h').1
        have := (hr t ht).1
        omega
    · exact Or.inl ⟨e, ⟨c0, h, hce⟩, hv⟩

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

/-- `TreeDef` depends only on the nodes' parts. -/
private theorem TreeDef.strip {a b : Array Node} (h : Strip a b) {d : Def} (hd : TreeDef a d) :
    TreeDef b d := by
  obtain ⟨i, n, hn, hdn⟩ := hd
  obtain ⟨m, hm, he⟩ := h.get hn
  obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
  refine ⟨i, m, hm, ?_⟩
  have h2' : m.startDefs = n.startDefs := congrArg Prod.snd h2
  rw [h2', h3]; exact hdn

/-! ### What keeps the dead-branch obligations -/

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

/-- The tree is scoped for some havoc names `G` and bound `N`: every point and obligation is
    `PointScoped`/`OblScoped`, and no definition of the tree has the index of a symbol in `G`. -/
@[expose] public def TreeScoped (pre : String) (nodes : Array Node) : Prop :=
  ∃ (G : NameSet) (N : Nat),
    (∀ (i : Nat) n, nodes[i]? = some n → PointScoped pre G N n.startSnap ∧
      ∀ o ∈ n.obls.toList, OblScoped pre G N o) ∧
    ∀ d, TreeDef nodes d → ¬ SymIndexIn pre G d.idx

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

/-- The store a run of a procedure starts from holds only symbols, each the only one at its
    index, below the start's counter. -/
private theorem procStartStore_syms (cfg : ExploreCfg) (p : Procedure) :
    StoreSyms cfg.pre (procStartStore cfg p).2
      (@IStore.get _ (symLang cfg) _ (procStartStore cfg p).1) := by
  letI := symLang cfg
  have hI : ∀ x v, (procStartStore cfg p).1.get x = some v →
      ∃ k xt, (procFormals p)[k]? = some xt ∧ v = mkSym cfg.pre k xt.2 xt.1.name :=
    fun _ _ h => procStartStore_inv cfg p (fun _ v => ∃ k, ∃ xt : CoreIdent × LMonoTy,
      (procFormals p)[k]? = some xt ∧ v = mkSym cfg.pre k xt.2 xt.1.name)
      (fun k xt hk => ⟨k, xt, hk, rfl⟩)
      (fun _ _ _ _ h => h) h
  intro x v hv
  obtain ⟨k, xt, hk, rfl⟩ := hI x v hv
  refine ⟨k, ?_, xt.2, xt.1.name, rfl, fun x' v' ty' name' hx' hv' => ?_⟩
  · rw [procStartStore_counter]
    exact (List.getElem?_eq_some_iff.1 hk).1
  · obtain ⟨k', xt', hk', rfl⟩ := hI x' v' hx'
    obtain ⟨rfl, hty⟩ := mkSym_index_ty_inj hv'
    rw [hk] at hk'
    cases hk'
    exact hty.symm

/-- Every term of a run's start store is a symbol of a ground type, when the formals' types
    are ground. -/
private theorem procStartStore_ground (cfg : ExploreCfg) (p : Procedure)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround) :
    ∀ x v, @IStore.get _ (symLang cfg) _ (procStartStore cfg p).1 x = some v →
      ∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround :=
  fun _ _ h => procStartStore_inv cfg p
    (fun _ v => ∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround)
    (fun k xt hk => ⟨k, xt.2, xt.1.name, rfl, hsig xt (List.mem_of_getElem? hk)⟩)
    (fun _ _ _ _ h => h) h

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
  refine ⟨B, hB, fun q hq => ?_, fun x v hv => ⟨(hbel x v hv).1, fun q hq =>
    ⟨Or.inl ⟨x, v, hv, hq⟩, ((hbel x v hv).2 q hq).isSymName⟩⟩, hF,
    ⟨fun x t t' h1 h2 => hB.1 x t t' (KnownNames.nil h1) (KnownNames.nil h2),
      fun q hq => hB.2 q (KnownNames.nil hq)⟩,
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
