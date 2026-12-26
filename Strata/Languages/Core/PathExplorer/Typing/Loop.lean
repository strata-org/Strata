/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Core
public import Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.SymExecProps
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.PathExplorer.Triple

/-! # The path explorer's runs keep the tree's definitions typed

Under the policy that never merges, the explorer's loop over a body whose steps keep the paths
still to run typed keeps every definition at a point of the tree `DefTy` (`NodesT`), alongside the
scoping of `TreeRun.Scope`. The loop and its hypotheses on the body's steps are private.
-/

namespace Core.SymExec

open Imperative Lambda
open ForkM (Triple)

public section

/-! ## The explorer's runs keep the tree's definitions typed -/

/-- Every definition at a point of the tree, a node's start or an obligation's, is `DefTy`. -/
@[expose] def NodesT (nodes : Array Node) : Prop :=
  ∀ (i : Nat) n, nodes[i]? = some n →
    (∀ d ∈ n.startDefs, DefTy d) ∧ ∀ o ∈ n.obls.toList, ∀ d ∈ o.defs, DefTy d

/-- `NodesT` depends only on the nodes' parts. -/
private theorem NodesT.strip {a b : Array Node} (h : Strip a b) (hb : NodesT b) : NodesT a := by
  intro i n hi
  obtain ⟨m, hm, he⟩ := h.get hi
  obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
  have h2' : m.startDefs = n.startDefs := congrArg Prod.snd h2
  rw [← h2', ← h3]
  exact hb i m hm

section Loop

variable {scfg : ExploreCfg} {C σ : Type}

/-- What a path still to run keeps, for the symbol prefix `pre` and a typing `Ty` of
    configurations by declared types: its configuration is `Ty` its declared types, it is
    `PathT`, and no declared type is a symbol's. -/
private def LiveT (pre : String) (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop)
    (k : C × PathState) : Prop :=
  Ty k.2.types k.1 ∧ PathT k.2 ∧ TKeys pre k.2.types

/-- What the typing needs of a body's steps, for a typing `Ty` of configurations by declared
    types and a property `In` of configurations by a factory and a set of names: every outcome
    of a step from the step input of a `LiveT` path whose configuration is `In` some names is
    `PathT`, and a continuing one, without its obligations, is `LiveT`. -/
private def StepTyped (sh : ProcBodyShape scfg C)
    (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop)
    (In : Lambda.Factory CoreLParams → NameSet → C → Prop) : Prop :=
  ∀ (F : Lambda.Factory CoreLParams) (n : NameSet) fuel (k : C) (st : PathState) seed,
    LiveT scfg.pre Ty (k, st) → In F n k →
    ∀ o ∈ sh.step fuel k scfg (stepInput sh k st seed),
      PathT o.2 ∧ ∀ k', o.1 = .ok k' → LiveT scfg.pre Ty (k', { o.2 with segment := [] })

/-- The explorer's state keeps every path still to run `LiveT` and the tree `NodesT`. -/
private def TyInv (pre : String) (Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop)
    (s : DState C σ) : Prop :=
  (∀ k ∈ s.liveKeys, LiveT pre Ty (k.1, k.2.1)) ∧ NodesT s.nodes

/-- `TyInv` carries over to a state with the same tree up to status and the same paths still to
    run up to order. -/
private theorem TyInv.transfer {pre : String}
    {Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop} {s u : DState C σ}
    (hn : Strip u.nodes s.nodes) (hk : u.liveKeys.Perm s.liveKeys) (h : TyInv pre Ty s) :
    TyInv pre Ty u :=
  ⟨fun k hk' => h.1 k (hk.mem_iff.1 hk'), h.2.strip hn⟩

/-- Under the policy that never merges, advancing a `LiveT` path whose configuration is `In`
    some names, of a body whose steps meet `StepTyped` for `Ty` and `In`, keeps `TyInv`. -/
private theorem stepPath_typed {R : Run scfg C σ}
    {Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} (hty : StepTyped R.sh Ty In)
    (hpol : R.pol = MergePolicy.never) (hcol : R.collect = true) (s : DState C σ)
    (e : Entry C σ) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (hI : TyInv scfg.pre Ty s) (hE : LiveT scfg.pre Ty (e.cfg, e.st))
    {F : Lambda.Factory CoreLParams} {n : NameSet} (hin : In F n e.cfg) :
    TyInv scfg.pre Ty (stepPath R s e) := by
  have hend : ∀ status, TyInv scfg.pre Ty (endPath R s e status) := fun status => by
    obtain ⟨hn, -, hl⟩ := endPath_keys hpol hcol s e status hs
    exact hI.transfer (hn ▸ strip_setStatus _ _ _) hl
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
      have hO : ∀ x ∈ outs, PathT x.2 ∧
          ∀ k', x.1 = .ok k' → LiveT scfg.pre Ty (k', { x.2 with segment := [] }) := by
        intro x hx
        rw [← houts] at hx
        exact hty F n (b + 1) e.cfg e.st s.next hE hin x hx
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 hk3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 hk3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      obtain ⟨c1, c2⟩ := placeInTree_content s.nodes e outs
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at c1 c2
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at c1 c2 ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      obtain ⟨-, -, -, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f4 ⊢
      have hk4 : u.liveKeys.Perm
          (targets.flatMap (fun t => outKeys e.st.pc t.1 t.2.1 t.2.2.1) ++ s.liveKeys) := by
        have : ({ s3 with nodes } : DState C σ).liveKeys = s3.liveKeys := rfl
        rw [this, hk3'] at f4
        exact f4
      refine ⟨fun k hk => ?_, NodesT.strip f1 ?_⟩
      · rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
        · obtain ⟨t, ht, hkt⟩ := List.mem_flatMap.1 h
          obtain ⟨c', ho, rfl⟩ := mem_outKeys hkt
          exact (hO (t.1, t.2.1) (c2 t ht)).2 c' ho
        · exact hI.1 k h
      · intro j n' hj
        rcases c1 j n' hj with ⟨n0, hn, hst, hob⟩ | ⟨t, ht, hst, hob⟩
        · have hst' : n'.startDefs = n0.startDefs := congrArg Prod.snd hst
          refine ⟨hst' ▸ (hI.2 j n0 hn).1, fun o ho d hd => ?_⟩
          rcases hob o ho with h | ⟨t, ht, h⟩
          · exact (hI.2 j n0 hn).2 o h d hd
          · exact (hO t ht).1.segment o h d hd
        · have hst' : n'.startDefs = t.2.defs := congrArg Prod.snd hst
          exact ⟨fun d hd => (hO t ht).1.defs d (hst' ▸ hd),
            fun o ho d hd => (hO t ht).1.segment o (hob o ho) d hd⟩

/-- Under the policy that never merges, the explorer's loop over a body whose steps meet
    `StepRels`, `StepKnown` for `In` and `StepTyped` for `Ty` and `In`, and skip only closed
    checks, keeps the tree's definitions typed to its end, alongside the scoping and annotation
    invariants. -/
private theorem go_typed {R : Run scfg C σ}
    {Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} (hrels : StepRels R.sh)
    (hkn : StepKnown R.sh In) (hsk : ∀ k outs, ∀ o ∈ R.sh.skippedObls k outs, ClosedObl o)
    (hty : StepTyped R.sh Ty In) (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {B : NameSet} :
    ∀ (fuel : Nat) (s : DState C σ), s.WF →
      (∃ G Dg, ScopeInvG scfg.pre In B G s ∧ TypG scfg.pre G Dg s) → TyInv scfg.pre Ty s →
      NodesT (exploreWith.go R.sh R finT fuel s).result.nodes := by
  have hfin : ∀ (s : DState C σ) status, TyInv scfg.pre Ty s →
      NodesT (markUnfinished R.sh s status true).nodes := fun s status hI =>
    hI.2.strip (markUnfinished_strip _ _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro s _ _ hT
    simp only [exploreWith.go, hcol]
    exact hfin s _ hT
  | succ fuel ih =>
    intro s hs hI hT
    simp only [exploreWith.go, hcol]
    split
    · exact hfin s _ hT
    · split
      · split
        · exact hT.2
        · obtain ⟨G, Dg, hI, hTy⟩ := hI
          obtain ⟨hn, -, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2
            ⟨G, Dg, hI.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2,
              hTy.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2
                (releaseWaiting_dead s)⟩
            (hT.transfer (hn ▸ Strip.refl _) hl)
      · rename_i e rest hwork
        obtain ⟨G, Dg, hI, hTy⟩ := hI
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
        obtain ⟨t1, t2, t3, t4, t5⟩ := hTy
        have hT0 : TypG scfg.pre G Dg s0 :=
          ⟨fun k hk => t1 k (hls ▸ List.mem_cons_of_mem _ hk), t2, t3, t4, t5⟩
        have hE := h3 e.key (hls ▸ List.mem_cons_self ..)
        have hE7 := t1 e.key (hls ▸ List.mem_cons_self ..)
        have hTy0 : TyInv scfg.pre Ty s0 :=
          ⟨fun k hk => hT.1 k (hls ▸ List.mem_cons_of_mem _ hk), hT.2⟩
        have hEt := hT.1 e.key (hls ▸ List.mem_cons_self ..)
        obtain ⟨F, hin⟩ := hE.2.1
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        obtain ⟨-, G', Dg', -, hI', hT'⟩ :=
          stepPath_scope hrels hkn hsk hpol hcol s0 e hs0 he hI0 hT0 hE hE7
        exact ih _ hw1 ⟨G', Dg', hI', hT'⟩ (stepPath_typed hty hpol hcol s0 e hs0 he hTy0 hEt hin)

/-- **The explorer's tree has typed definitions** (`NodesT`): under the policy that never
    merges, for a body whose steps meet `StepRels`, `StepKnown` for `In` and `StepTyped` for `Ty`
    and `In`, and skip only closed checks, from a start with no open joins, no choices,
    definitions, path condition or obligations and an empty memo, whose configuration is `In`
    the names of a set of annotated names below the start's counter, with `PathT`, its
    configuration `Ty` its declared types and declared types that name no symbol (`LiveT`),
    every definition at a point of the run's tree is `DefTy`. -/
private theorem exploreWith_nodesT {sh : ProcBodyShape scfg C}
    {Ty : Std.TreeMap CoreIdent LMonoTy identCmp → C → Prop}
    {In : Lambda.Factory CoreLParams → NameSet → C → Prop} (hrels : StepRels sh)
    (hkn : StepKnown sh In) (hsk : ∀ k outs, ∀ o ∈ sh.skippedObls k outs, ClosedObl o)
    (hty : StepTyped sh Ty In) {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} {B : NameSet}
    (hj : start.joins = []) (hpc : start.st.pc = [])
    (hch : start.st.choices = []) (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    {F : Lambda.Factory CoreLParams} (hk : In F (PathKnown B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hT : LiveT scfg.pre Ty (start.cfg, start.st)) :
    NodesT (exploreWith sh maxSteps start cl .never proc).result.nodes := by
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
  have hm := go_typed (R := { sh, cl, pol := .never, proc }) hrels hkn hsk hty rfl rfl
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
    ⟨fun k hk => by
      simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; exact hT, fun i n hi => by
      obtain ⟨-, rfl⟩ := hroot i n hi
      exact ⟨fun d hd => by simp at hd, fun o ho => by simp at ho⟩⟩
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

end -- public section

end Core.SymExec
