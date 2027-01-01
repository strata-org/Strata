/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Structured
public import Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.Typing.Structured
import all Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer.Typing.Merge
import all Strata.Languages.Core.PathExplorer.Typing.MergeCFG
import all Strata.Languages.Core.PathExplorer.TreeRun.ScopeAny
import all Strata.Languages.Core.PathExplorer.TreeRun.TreeAny
import all Strata.Languages.Core.PathExplorer.TreeRun.LoopInv
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.PathExplorerFresh
import Strata.Util.ListUtilsProps

/-! # The path explorer's runs keep the tree's definitions typed under any merge policy

For every merge policy, every definition at a point of the tree of a structured procedure's run
(`exploreProcWith_structured_nodesT`) and of a CFG procedure's run (`exploreProcWith_cfg_nodesT`)
is `DefTy` (`NodesT`). The loop keeps every path still to run `LiveT` and the tree `NodesT`
(`TypedInv`), alongside the scoping invariant of `TreeRun.ScopeAny`, which gives the
configuration of the path a step starts from the property `In` the body's steps need. A merge's
path is `LiveT` by the body's merge lemma (`structured_mergeBranches_liveT`,
`cfg_mergeBranches_liveT`), and its node starts at its definitions, which `PathT` makes
`DefTy`. The loop's induction is
`LoopInv`'s, for `TypedInv` (`tyInv`) together with the scoping's invariant (`scInv`).
-/

namespace Core.SymExec

open Imperative Lambda

section

variable {scfg : ExploreCfg} {C σ : Type}

/-! ## The invariant -/

/-- The explorer's state keeps every path still to run `LiveT`, for the symbol prefix `pre` and
    a typing `Ty` of configurations by declared types, and the tree `NodesT`. -/
private def TypedInv (pre : String) (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop)
    (s : DState C σ) : Prop :=
  (∀ x ∈ s.live, LiveT pre Ty (x.cfg, x.st)) ∧ NodesT s.nodes

/-- What the typing needs of a body's merges, for a typing `Ty`: the merge of two `LiveT` paths
    is `LiveT`. -/
private def MergeTyped (sh : ProcBodyShape scfg C)
    (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop) : Prop :=
  ∀ (j : Join) (n : Nat) (a b m : Entry C σ) (d u n' : Nat),
    mergeBranches sh j n a b = some (m, d, u, n') → LiveT scfg.pre Ty (a.cfg, a.st) →
    LiveT scfg.pre Ty (b.cfg, b.st) → LiveT scfg.pre Ty (m.cfg, m.st)

variable {pre : String} {Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop}

/-- `TypedInv` carries over to a state with the same tree up to status and some of the paths
    still to run. -/
private theorem TypedInv.of_live {s t : DState C σ} (h : TypedInv pre Ty s)
    (hn : Strip t.nodes s.nodes) (hl : ∀ x ∈ t.live, x ∈ s.live) : TypedInv pre Ty t :=
  ⟨fun x hx => h.1 x (hl x hx), h.2.strip hn⟩

/-- Adding a `LiveT` path to the worklist keeps `TypedInv`. -/
private theorem TypedInv.push {s : DState C σ} {e : Entry C σ} (h : TypedInv pre Ty s)
    (he : LiveT pre Ty (e.cfg, e.st)) : TypedInv pre Ty { s with work := e :: s.work } := by
  refine ⟨fun x hx => ?_, h.2⟩
  simp only [DState.live, List.mem_append, List.mem_cons] at hx
  rcases hx with (rfl | hx) | hx
  · exact he
  · exact h.1 x (by simp [DState.live, hx])
  · exact h.1 x (by simp [DState.live, hx])

/-- Making a `LiveT` path wait at fork `f` keeps `TypedInv`. -/
private theorem TypedInv.wait {s : DState C σ} {e : Entry C σ} (h : TypedInv pre Ty s)
    (he : LiveT pre Ty (e.cfg, e.st)) (f : Nat) :
    TypedInv pre Ty { s with waiting := s.waiting.modify f (· ++ [e]),
                             waitingCount := s.waitingCount + 1 } := by
  refine ⟨fun x hx => ?_, h.2⟩
  simp only [DState.live, List.mem_append, Array.toList_modify] at hx
  rcases hx with hx | hx
  · exact h.1 x (by simp [DState.live, hx])
  · rcases List.mem_flatten_modify_append_of hx with hx | rfl
    · exact h.1 x (by simp [DState.live, hx])
    · exact he

/-- Adding a node whose start definitions are `DefTy`, with no obligations, keeps `NodesT`. -/
private theorem NodesT.push {nodes : Array Node} {nd : Node} (h : NodesT nodes)
    (hd : ∀ d ∈ nd.startDefs, DefTy d) (ho : nd.obls = #[]) : NodesT (nodes.push nd) := by
  intro i n hi
  rw [Array.getElem?_push] at hi
  split at hi
  · cases hi
    exact ⟨hd, fun o h => by simp [ho] at h⟩
  · exact h i n hi

/-- Setting a node's merged continuation keeps `NodesT`. -/
private theorem NodesT.modify_cont {nodes : Array Node} (h : NodesT nodes) (f c : Nat) :
    NodesT (nodes.modify f fun n => { n with cont := some c }) := by
  intro i n hi
  rw [Array.getElem?_modify] at hi
  split at hi
  · cases hm : nodes[i]? with
    | none => rw [hm] at hi; cases hi
    | some m =>
      rw [hm, Option.map_some, Option.some.injEq] at hi
      subst hi
      exact h i m hm
  · exact h i n hi

/-! ## Placing paths -/

/-- **Placing a `LiveT` path keeps `TypedInv`**, and so does letting a fork's paths continue, merged
    or not, when the body's merges are `MergeTyped`. -/
private theorem loopKeeps_ty (R : Run scfg C σ) (hmg : MergeTyped (σ := σ) R.sh Ty) :
    LoopKeeps R
      (fun s e t => TypedInv scfg.pre Ty s → LiveT scfg.pre Ty (e.cfg, e.st) →
        TypedInv scfg.pre Ty t)
      (fun s t => TypedInv scfg.pre Ty s → TypedInv scfg.pre Ty t) where
  push _ _ _ hI he := hI.push he
  pushNoJoins _ e hI he := hI.push (e := { e with joins := [] }) he
  wait _ e j _ _ _ _ hJn hI he := hJn (hI.wait he j.fork)
  pass _ _ _ _ _ _ _ _ _ hJn hP hI he := hP (hJn hI) he
  stay _ h := h
  release s f n _ _ hP hI :=
    List.foldl_inv (TypedInv scfg.pre Ty) _ _ _
      (by exact hI.of_live (Strip.refl _) (fun x hx => live_of_clearFork s f 0 x hx))
      (by exact fun t p hp h => hP t _ h (hI.1 p (mem_live_of_waiting hp)))
  merge s f n jp a b m d u n' _ hab2 _ _ _ hmb hP hI := by
    have hwa : a ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
    have hwb : b ∈ s.waiting[f]?.getD [] := by rcases hab2 with h | h <;> simp [h]
    have hm := hmg jp s.next a b m d u n' hmb (hI.1 a (mem_live_of_waiting hwa))
      (hI.1 b (mem_live_of_waiting hwb))
    let nd : Node := { parent := none, cond := none, startPc := m.st.pc, startDefs := m.st.defs }
    have hS : Strip (joinedState s f jp a b m u n').nodes
        ((s.nodes.push nd).modify jp.node fun n => { n with cont := some s.nodes.size }) :=
      Strip.modify_cont ((strip_setJoined _ _ _).trans (strip_setJoined _ _ _)) _ _
    refine hP _ _ ⟨fun x hx => hI.1 x (live_of_clearFork s f 0 x hx), NodesT.strip hS ?_⟩ hm
    exact (hI.2.push (nd := nd) hm.2.1.defs rfl).modify_cont _ _

/-- Putting every waiting path back on the worklist keeps `TypedInv`. -/
private theorem TypedInv.releaseWaiting {s : DState C σ} (h : TypedInv pre Ty s) :
    TypedInv pre Ty (releaseWaiting s) := by
  obtain ⟨hn, -, hl⟩ := releaseWaiting_facts s
  refine ⟨fun x hm => ?_, h.2.strip (by rw [hn]; exact Strip.refl _)⟩
  rcases hl x hm with h' | ⟨y, hy, rfl⟩
  · exact h.1 x h'
  · exact h.1 y hy

/-! ## The loop's invariant -/

/-- The typing as an invariant of the explorer's loop, with no ghost: `TypedInv`, kept to the later
    state, and `LiveT` of the paths still to run. -/
private def tyInv (pre : String) (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop) :
    LoopInv C σ Unit where
  I _ s := TypedInv pre Ty s
  K _ _ _ t := TypedInv pre Ty t
  Pe _ _ _ c st _ := LiveT pre Ty (c, st)
  refl h := h
  trans _ h := h
  inv h := h
  pe_mono _ hp := hp
  transfer h hn _ _ hl := TypedInv.of_live h hn hl

/-- Placing a `LiveT` path, and letting a fork's paths continue, keep `TypedInv`, when the body's
    merges are `MergeTyped`. -/
private theorem tyInv_keeps (R : Run scfg C σ) (hmg : MergeTyped (σ := σ) R.sh Ty) :
    (tyInv (σ := σ) scfg.pre Ty).Keeps R :=
  ⟨fun n s e _ _ _ _ hI he => ⟨(), placeF_keeps (loopKeeps_ty R hmg) n s e hI he⟩,
    fun n s f _ _ _ _ hI => ⟨(), joinBranchesF_keeps (loopKeeps_ty R hmg) n s f hI⟩⟩

/-! ## A step -/

/-- **Advancing a `LiveT` path keeps `TypedInv`**, for a path being placed (`JW`) whose
    configuration is `In` some names, of a body whose steps meet `StepTyped` for `Ty` and `In` and
    whose merges are `MergeTyped`. -/
private theorem stepPath_ty {R : Run scfg C σ}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} (hty : StepTyped R.sh Ty In)
    (hmg : MergeTyped (σ := σ) R.sh Ty) (s : DState C σ) (e : Entry C σ)
    (L : List (List Join × Nat)) (G : List (List Join)) (hJ : JW s (e.item :: L) G)
    (hI : TypedInv scfg.pre Ty s) (hE : LiveT scfg.pre Ty (e.cfg, e.st))
    {F : Lambda.Factory CoreLParams} {N : NameSet} (hin : In F N e.cfg) :
    TypedInv scfg.pre Ty (stepPath R s e) := by
  have hend : ∀ status, TypedInv scfg.pre Ty (endPath R s e status) := fun status =>
    ((tyInv scfg.pre Ty).endPath (tyInv_keeps R hmg) s e status L G () hJ hI).elim fun _ h => h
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
      rename_i hne
      have hne' : outs ≠ [] := fun h => hne (by rw [h]; rfl)
      have hJ2 := jw_step R.sh (s := recordStep R s e outs) outs hne' hJ
      have hO : ∀ x ∈ outs, PathT x.2 ∧
          ∀ k', x.1 = .ok k' → LiveT scfg.pre Ty (k', { x.2 with segment := [] }) := by
        intro x hx
        rw [← houts] at hx
        exact hty F N (b + 1) e.cfg e.st s.next hE hin x hx
      obtain ⟨hn3, -, hl3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize openJoin R.sh (recordStep R s e outs) e outs = oj at hJ2 hn3 hl3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hJ2 hn3 hl3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hl3' : s3.live = s.live := hl3
      obtain ⟨c1, c2⟩ := placeInTree_content s.nodes e outs
      rw [hn3'] at hJ2 ⊢
      generalize placeInTree s.nodes e outs = pt at c1 c2 hJ2
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at c1 c2 hJ2 ⊢
      suffices hI3 : TypedInv scfg.pre Ty { s3 with nodes } from
        ((tyInv scfg.pre Ty).foldr (tyInv_keeps R hmg) e b outs mkJoin s.nextRegion targets
          { s3 with nodes } L G () hJ2 hI3
          (fun t ht c' hc => (hO (t.1, t.2.1) (c2 t ht)).2 c' hc)).elim fun _ h => h
      refine ⟨fun x hx => hI.1 x (hl3' ▸ hx), fun j n' hj => ?_⟩
      rcases c1 j n' hj with ⟨n0, hn, hst, hob⟩ | ⟨t, ht, hst, hob⟩
      · have hst' : n'.startDefs = n0.startDefs := congrArg Prod.snd hst
        refine ⟨hst' ▸ (hI.2 j n0 hn).1, fun o ho d hd => ?_⟩
        rcases hob o ho with h | ⟨t, ht, h⟩
        · exact (hI.2 j n0 hn).2 o h d hd
        · exact (hO t ht).1.segment o h d hd
      · have hst' : n'.startDefs = t.2.defs := congrArg Prod.snd hst
        exact ⟨fun d hd => (hO t ht).1.defs d (hst' ▸ hd),
          fun o ho d hd => (hO t ht).1.segment o (hob o ho) d hd⟩

/-! ## The explorer's loop -/

/-- The explorer's loop keeps `TypedInv` to its end, alongside the scoping invariant, for a body
    that gives what the scoping needs (`Hyp`), whose steps meet `StepTyped` for `Ty` and the
    scoping's `In`, and whose merges are `MergeTyped`. -/
private theorem go_ty {R : Run scfg C σ} {X : ScopeFix C} (H : Hyp R X)
    (hty : StepTyped R.sh Ty X.In) (hmg : MergeTyped (σ := σ) R.sh Ty)
    (hcol : R.collect = true) (fuel : Nat) (s : DState C σ) (γ : SGhost) (hJ : JW s [] [])
    (hI : Inv scfg.pre X s γ) (hT : TypedInv scfg.pre Ty s) :
    NodesT (exploreWith.go R.sh R finT fuel s).result.nodes :=
  ((scInv scfg.pre X).and (tyInv scfg.pre Ty)).go (Out := fun _ r => NodesT r.nodes) hcol
    (fun _ _ hI x hx => ⟨hI.1.2 x hx, hI.2.1 x hx⟩)
    (fun γ s e hJ hI he =>
      let ⟨γ', _, _, hI'⟩ := stepPath_sc H s e [] [] γ hJ hI.1 he.1
      ⟨γ', ⟨hI', stepPath_ty hty hmg s e [] [] hJ hI.2 he.2 (LiveScoped.cin he.1)⟩, fun _ h => h⟩)
    (fun _ _ hI => ⟨⟨Inv.releaseWaiting hI.1, TypedInv.releaseWaiting hI.2⟩, fun _ h => h⟩)
    (fun _ _ _ hI => NodesT.strip (markUnfinished_strip _ _ _) hI.2.2)
    (fun _ _ hI => hI.2.2)
    (fun _ _ _ _ _ _ h => h) fuel s γ hJ ⟨hI, hT⟩

/-- **Under any merge policy, the explorer's tree has typed definitions** (`NodesT`), for a body
    that gives what the scoping needs (`Hyp`), whose steps meet `StepTyped` for `Ty` and the
    scoping's `In`, and whose merges are `MergeTyped`, from a start as in `exploreWith_scoped`
    that is `LiveT`. -/
private theorem exploreWith_nodesT {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {pol : MergePolicy} {proc : String}
    {X : ScopeFix C} (H : Hyp ({ sh, cl, pol, proc } : Run scfg C σ) X)
    (hty : StepTyped sh Ty X.In) (hmg : MergeTyped (σ := σ) sh Ty)
    (hj : start.joins = []) (hpc : start.st.pc = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional X.B)
    (hBb : ∀ p, X.B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (hk : X.In X.F (PathKnown X.B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hn0 : X.n0 = start.st.next) (hPc : X.Pc start.cfg start.st.next)
    (hT : LiveT scfg.pre Ty (start.cfg, start.st)) :
    NodesT (exploreWith sh maxSteps start cl pol proc).result.nodes := by
  obtain ⟨γ0, hI⟩ := start_inv (scfg := scfg) hpc hch hdefs hseg hmemo hB hBb hk htypes hn0 hPc
  have hm := go_ty (R := { sh, cl, pol, proc }) H hty hmg rfl maxSteps _ γ0
    (jw_start start hj) hI
    ⟨fun x hx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      subst hx
      exact hT, fun i n hi => ?_⟩
  · unfold exploreWith
    exact hm
  · cases i with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨fun d hd => by simp at hd, fun o ho => by simp at ho⟩
    | succ i => simp at hi

end

/-! ## Structured and CFG procedures -/

/-- **The tree of a structured procedure's run has typed definitions** (`NodesT`): under any
    merge policy, for a factory meeting `ExplorerFactoryOK`, a procedure whose formals have
    ground types and none of whose names the run's symbols could take (`ProcNamesFree`),
    statements that are `BlockOKA` for the run's prefix and typed under a typing `Γ0` of the
    procedure's entry (`StmtsTyped`) that its declared types (`procTypes`) are compatible with,
    from a start store typed by them, and with no declared type a symbol's. -/
public theorem exploreProcWith_structured_nodesT {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) (pol : MergePolicy) {body : List Statement} {opq : Bool}
    (hb : p.body = .structured body opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body))
    {Γ0 : VarTyping Expression} {D : List Expression.Ident}
    (hl : StmtsTyped Γ0 D (p.contractWrapped body))
    (hc : TypingCompat (procTypes p) Γ0)
    (hst : StoreT (procTypes p) (@IStore.get _ (symLang (procCfg cfg p extraNames tag free)) _
      (procStartStore (procCfg cfg p extraNames tag free) p).1))
    (hTK : TKeys (procCfg cfg p extraNames tag free).pre (procTypes p)) :
    NodesT (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := pol) (procNamesFree := free)).result.nodes := by
  rw [contractWrapped_eq] at htext hl
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_nodesT (X := structuredFix F B _) (structured_hyp F B _)
    (structured_stepTyped (Γ0 := Γ0))
    (fun _ _ _ _ _ _ _ _ h ha hb => structured_mergeBranches_liveT h ha hb)
    rfl rfl rfl rfl rfl (MemoSound.empty _) hB hBb ⟨htext, hE⟩ (procTypes_ground p hsig) rfl
    (procStart_structured_below cfg F p extraNames tag hb hF.wf free hfree)
    ⟨⟨Γ0, D, fun _ _ h => h, hc, hl, hst⟩, PathT.start rfl rfl rfl rfl, hTK⟩

variable {C : LContext CoreLParams} {P : Program} {Ok : String → Prop}
  {Sc : String → TypeSpec.TypeScopes}

/-- **The tree of a CFG procedure's run has typed definitions** (`NodesT`): under any merge
    policy, under the conditions of `exploreProcWith_cfg_typed`, for a wrapped CFG (`wrapCFG`)
    that is `CFGScoped` with an `Ok` entry `e` with `ScopeT (Sc e) (procTypes p)` (the
    procedure's declared types), from a start store typed by them, and with no declared type a
    symbol's. -/
public theorem exploreProcWith_cfg_nodesT {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) (pol : MergePolicy) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : CfgTextOKA (procCfg cfg p extraNames tag free).pre F
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)))
    (hW : CFGScoped C P
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)) Ok Sc)
    (hok : Ok (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry)
    (hsc : ScopeT
      (Sc (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry)
      (procTypes p))
    (hst : StoreT (procTypes p) (@IStore.get _ (symLang (procCfg cfg p extraNames tag free)) _
      (procStartStore (procCfg cfg p extraNames tag free) p).1))
    (hTK : TKeys (procCfg cfg p extraNames tag free).pre (procTypes p)) :
    NodesT (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := pol) (procNamesFree := free)).result.nodes := by
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_nodesT (X := cfgFix F B _) (cfg_hyp _ F B _) (cfg_stepTyped hW)
    (fun _ _ _ _ _ _ _ _ h ha hb => cfg_mergeBranches_liveT h ha hb)
    rfl rfl rfl rfl rfl (MemoSound.empty _) hB hBb ⟨htext, hE⟩ (procTypes_ground p hsig) rfl
    (procStart_cfg_below cfg F p extraNames tag hb hF.wf free hfree)
    ⟨⟨rfl, hok, hsc, hst⟩, PathT.start rfl rfl rfl rfl, hTK⟩

end Core.SymExec
