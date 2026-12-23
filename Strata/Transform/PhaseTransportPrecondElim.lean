/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransportTransfer
public import Strata.Transform.PrecondElim
public import Strata.Transform.CoreTransformProps
import all Strata.Transform.PrecondElim
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.NameSets
import all Strata.Util.ListMap
import all Strata.Languages.Core.Procedure
import all Strata.Transform.CoreTransform
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.DL.Imperative.Procedure
import Strata.Util.NameProofs
import Strata.Transform.PrecondElimProps
import Strata.Util.ListMapProps
import Strata.Util.StateMProps

/-! # Precondition elimination keeps the precondition of the bracketed CFG contract triple

The pass inserts checks into procedure bodies and relabels them, which keeps the procedures'
parameters, contracts and CFG labels, and adds well-formedness lemmas and, in the
`procedure` contract mode, well-formedness procedures (`PrecondElim.mkContractWFProc`). A
well-formedness procedure has no contract and a structured body, and its inputs are the
procedure's inputs and output-only parameters and fresh names for the `old` values of its in-out
parameters, so they are distinct (`Core.Transport.mkContractWFProc_bracketPre`). The pass so
keeps `Core.Transport.BracketPre` of every procedure
(`Core.Transport.precondElim_keeps_bracketPre`).

Key theorems: `Core.Transport.mkContractWFProc_bracketPre`,
`Core.Transport.precondElim_keeps_bracketPre`. -/

namespace Core
namespace Transport

open Lambda Imperative PassiveVC Transform PrecondElim

public section

/-- The inputs of a well-formedness procedure are distinct: the parameters' names are, and so
    are the fresh names `olds`, none of which names a parameter. -/
private theorem wfInputs_nodup (h : Procedure.Header)
    (hn : ((h.inputs.toList ++ h.getOutputOnlyParams.toList).map Prod.fst).Nodup)
    (olds : List String) (hnd : olds.Nodup)
    (hav : ∀ n ∈ olds, ∀ y ∈ ListMap.keys h.inputs ++ ListMap.keys h.outputs, y.name ≠ n) :
    ((h.inputs.toList ++ h.getOutputOnlyParams.toList ++
      (((h.getInoutParams.toList.zip olds).map fun x =>
        (x.1.1, x.1.2, ({ name := x.2, metadata := () } : Expression.Ident))).map
          fun x => (x.2.2, x.2.1))).map Prod.fst).Nodup := by
  have hsub : ∀ (l : List (CoreIdent × LMonoTy)) (m : List String),
      ((l.zip m).map Prod.snd).Sublist m := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons a l ih =>
      intro m
      cases m with
      | nil => simp
      | cons b m => simpa only [List.zip_cons_cons, List.map_cons] using (ih m).cons_cons b
  have hmk : ∀ (l : List (CoreIdent × LMonoTy)) (m : List String),
      (((l.zip m).map fun x =>
        (x.1.1, x.1.2, ({ name := x.2, metadata := () } : Expression.Ident))).map
          fun x => (x.2.2, x.2.1)).map Prod.fst =
        ((l.zip m).map Prod.snd).map fun n => ({ name := n, metadata := () } : Expression.Ident) :=
    fun l m => by simp only [List.map_map]; rfl
  rw [List.map_append, hmk]
  refine List.nodup_append.2 ⟨hn, List.Pairwise.map _
    (fun a b hab he => hab (congrArg Identifier.name he)) ((hsub _ _).nodup hnd),
    fun a ha b hb hab => ?_⟩
  obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hb
  refine hav n ((hsub _ _).subset hn') a ?_ (congrArg Identifier.name hab)
  rw [List.map_append] at ha
  rcases List.mem_append.1 ha with ha | ha
  · exact List.mem_append_left _ (ListMap.keys_eq_map_fst _ ▸ ha)
  · refine List.mem_append_right _ (ListMap.keys_eq_map_fst _ ▸ ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact List.mem_map_of_mem (List.mem_filter.1 hz).1

/-- **The well-formedness procedure of a contract meets `BracketPre`** when the procedure does:
    its inputs are the procedure's inputs and output-only parameters, which are distinct, and
    the fresh inputs standing for the `old` values of its in-out parameters, which differ from
    each other and from every parameter; it has no contract and a structured body. -/
theorem mkContractWFProc_bracketPre {F : @Lambda.Factory CoreLParams}
    {tyTaken taken : Std.HashSet String}
    {proc wf : Procedure} {labels : List String} (hp : BracketPre proc)
    (h : mkContractWFProc F tyTaken taken proc = some (wf, labels)) : BracketPre wf := by
  unfold mkContractWFProc at h
  dsimp only at h
  split at h
  · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  refine ⟨?_, fun x hx => by simp [requiresAssumes, ensuresCmds, Check.assumes, Check.asserts,
    ListMap.toList, ListMap.empty] at hx, fun _ _ h => nomatch h⟩
  have hf0 : ∀ l : List (CoreIdent × LMonoTy), l.filter (fun _ => false) = [] :=
    fun l => List.filter_eq_nil_iff.2 fun _ _ => Bool.false_ne_true
  rw [declNames_eq]
  simp only [hf0, Procedure.Header.getOutputOnlyParams, Procedure.Header.getInoutParams,
    getInoutParams, ListMap.empty, ListMap.keys, List.filter_nil, ListMap.toList, ListMap.ofList,
    List.map_nil, List.append_nil, List.contains_nil]
  refine wfInputs_nodup proc.header ?_ _ (Strata.Name.freshNames_fresh _ _).2 ?_
  · have hn := hp.1
    rw [declNames_eq] at hn
    exact (List.nodup_append.1 hn).1
  · intro n hn y hy he
    refine (Strata.Name.freshNames_fresh _ _).1 n hn (Std.HashSet.mem_insertMany_list.2 (.inr ?_))
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_append, List.mem_map]
    exact .inl ⟨y, List.mem_append.1 hy, he⟩

/-- Every procedure of `ds` meets `Q`, `BracketPre` unless given. -/
private abbrev ProcsOK (ds : List Decl) (Q : Procedure → Prop := BracketPre) : Prop :=
  ∀ p md, Decl.proc p md ∈ ds → Q p

/-- The well-formedness lemmas `mkWFLemmas` builds are lemmas. -/
private theorem mkWFLemmas_procsOK (taken : Std.HashSet String) (fns : List Function)
    (typeArgs : List TyIdentifier) (binders : List (Expression.Ident × Lambda.LMonoTy))
    (stmts : List Statement) {Q : Procedure → Prop} :
    ProcsOK (mkWFLemmas taken fns typeArgs binders stmts) Q := by
  unfold mkWFLemmas
  refine fun q md h => List.foldlRecOn (motive := fun (b : List Expression.Expr ×
    Std.HashSet String × List Decl) => ProcsOK b.2.2 Q) _ _
    (fun _ _ h => absurd h List.not_mem_nil)
    (fun ⟨hyps, names, lemmas⟩ hb s _ => ?_) q md (List.mem_reverse.1 h)
  simp only [mkWFLemmasStep]
  split
  all_goals first
    | exact hb
    | exact fun q md h => (List.mem_cons.1 h).elim (fun h => nomatch h) (hb q md)

/-- Rewriting the commands of a CFG keeps its labels. -/
private theorem runCFGCmds_labels (f : Command → CoreTransformM (Option (List Command)))
    (g : DetCFG) : Post (runCFGCmds f g) fun r => r.2.labels = g.labels := by
  unfold runCFGCmds runCFGCmdsTyped
  dsimp only
  refine .bind (Post.forIn (I := fun rest b =>
      b.2.toList.map Prod.fst ++ rest.map Prod.fst = g.blocks.map Prod.fst)
    (Q := fun b => b.2.toList.map Prod.fst = g.blocks.map Prod.fst) (fun b h => by simpa using h)
    (fun x rest b hb => ?_) g.blocks _ (by simp)) fun r hr => .pure hr
  obtain ⟨lbl, blk⟩ := x
  exact .bind (Post.true _) fun _ _ => .pure (by simpa using hb)

/-- Inserting the precondition checks of a CFG keeps its labels. -/
private theorem transformCFG_labels (mark : MetaDataElem.Field Expression)
    (tyTaken : Std.HashSet String) (n : String) (g : DetCFG) :
    Post (transformCFG mark tyTaken n g) fun r => r.2.labels = g.labels := by
  have hz : ∀ {β : Type} (l : List (String × BasicBlock String Command Expression))
      (h : String × BasicBlock String Command Expression → β)
      (k : (String × BasicBlock String Command Expression) × β →
        String × BasicBlock String Command Expression), (∀ x, (k x).1 = x.1.1) →
      ((l.zip (l.map h)).map k).map Prod.fst = l.map Prod.fst := by
    intro β l h k hk
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, hk, ih]
  unfold transformCFG
  dsimp only
  split
  · exact .bind (Q₁ := fun _ => False) .throw fun _ h => h.elim
  · refine .bind (Post.true _) fun F _ => .bind (runCFGCmds_labels _ g) fun ⟨c, g'⟩ hg =>
      .bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ => .pure ?_
    exact (hz g'.blocks _ (fun x => (x.1.1, { x.1.2 with cmds := x.1.2.cmds ++ x.2 }))
      fun _ => rfl).trans hg

/-- Relabelling the checks of a body keeps it a CFG with the same block labels when it is one,
    and a non-CFG body when it is not. -/
private theorem mapCheckLabelsM_cfg {σ : Type}
    (f : String → MetaData Expression → StateM σ (String × MetaData Expression))
    (body : Procedure.Body) (s : σ) {g : DetCFG} {o : Bool}
    (h : ((Procedure.Body.mapCheckLabelsM f body).run s).1 = .cfg g o) :
    ∃ g₀, body = .cfg g₀ o ∧ g.labels = g₀.labels := by
  unfold Procedure.Body.mapCheckLabelsM at h
  rcases body with ⟨ss, o'⟩ | ⟨g₀, o'⟩ | _ <;>
    simp only [StateT.run, bind, StateT.bind, pure, StateT.pure] at h
  · cases h
  · cases h
    refine ⟨g₀, rfl, mapM_run_map_fst _ (fun x s => ?_) g₀.blocks s⟩
    rfl
  · cases h

/-- Renaming the inserted checks keeps `BracketPre` of every procedure. -/
private theorem freshenCheckLabels_procsOK (mark : MetaDataElem.Field Expression)
    (global : Std.HashSet String) {ds : List Decl} (hd : ProcsOK ds) :
    ProcsOK (freshenCheckLabels mark global ds) := by
  intro q md hq
  obtain ⟨d, hd', hdq⟩ := List.mem_map.1 hq
  rcases d with _ | _ | _ | _ | ⟨p, md'⟩ | _ <;> try cases hdq
  refine (hd p _ hd').transfer rfl rfl (rel₂_refl _) (rel₂_refl _) fun g o hg => ?_
  exact (mapCheckLabelsM_cfg _ p.body _ hg).elim fun g₀ h => ⟨g₀, o, h⟩

/-- The well-formedness lemmas of a function are lemmas. -/
private theorem mkFuncWFLemmas_procsOK (F : @Lambda.Factory CoreLParams)
    (tyTaken taken : Std.HashSet String) (block : List Function) (func : Function)
    (md : MetaData Expression) {Q : Procedure → Prop} :
    ProcsOK (mkFuncWFLemmas F tyTaken taken block func md) Q := by
  unfold mkFuncWFLemmas
  split
  · exact mkWFLemmas_procsOK _ _ _ _ _
  · exact nofun

/-- Appending declarations that meet `Q` keeps an array meeting it. -/
private theorem procsOK_app {Q : Procedure → Prop} {acc : Array Decl} {ds : List Decl}
    (ha : ProcsOK acc.toList Q) (hd : ProcsOK ds Q) : ProcsOK (acc ++ ds.toArray).toList Q :=
  fun q md h => by
  have h' : Decl.proc q md ∈ acc.toList ∨ Decl.proc q md ∈ ds := by simpa using h
  exact h'.elim (ha q md) (hd q md)

/-- Pushing a declaration that meets `Q` keeps an array meeting it. -/
private theorem procsOK_push {Q : Procedure → Prop} {acc : Array Decl} {d : Decl}
    (ha : ProcsOK acc.toList Q) (hd : ProcsOK [d] Q) : ProcsOK (acc.push d).toList Q := by
  simpa only [Array.push_eq_append] using procsOK_app ha hd

/-- `insertBeforeRun acc tag ds` satisfies `ProcsOK` when `acc` and `ds` do. -/
private theorem procsOK_insertBeforeRun {Q : Procedure → Prop} {acc : Array Decl}
    {tag : Option String} {ds : List Decl} (ha : ProcsOK acc.toList Q) (hd : ProcsOK ds Q) :
    ProcsOK (insertBeforeRun acc tag ds).toList Q :=
  fun q md h => (PrecondElim.mem_insertBeforeRun h).elim (ha q md) (hd q md)

/-- The well-formedness lemmas of the functions of a block, folded in turn, are lemmas. -/
private theorem procsOK_foldl_flatten (F : @Lambda.Factory CoreLParams)
    (tyTaken : Std.HashSet String) (block : List Function)
    (md : MetaData Expression) (fs : List Function) (tk : Std.HashSet String)
    {Q : Procedure → Prop} :
    ProcsOK ((fs.foldl (init := (([] : List (List Decl)), tk)) fun x func =>
      (mkFuncWFLemmas F tyTaken x.2 block func md :: x.1,
        x.2.insertMany ((mkFuncWFLemmas F tyTaken x.2 block func md).map (·.name.name)))).1.reverse
          |>.flatten) Q := by
  have key : ∀ (l : List Function) (init : List (List Decl) × Std.HashSet String),
      (∀ ds ∈ init.1, ProcsOK ds Q) → ∀ ds ∈ (l.foldl (init := init) fun x func =>
        (mkFuncWFLemmas F tyTaken x.2 block func md :: x.1,
          x.2.insertMany ((mkFuncWFLemmas F tyTaken x.2 block func md).map (·.name.name)))).1,
        ProcsOK ds Q := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons f l ih =>
      intro init hi
      refine ih _ fun ds hds => ?_
      rcases List.mem_cons.1 hds with rfl | hds
      · exact mkFuncWFLemmas_procsOK _ _ _ _ _ _
      · exact hi ds hds
  intro q md' h
  obtain ⟨ds, hds, hq⟩ := List.mem_flatten.1 h
  exact key fs _ (fun _ h => absurd h List.not_mem_nil) ds (List.mem_reverse.1 hds) q md' hq

/-- The declarations `transformDecls` returns meet `BracketPre` when its input's do. -/
private theorem transformDecls_post (cWF : ContractWFMode) (mark : MetaDataElem.Field Expression)
    (tyTaken taken listed generatedWF : Std.HashSet String) {decls : List Decl}
    (hd : ProcsOK decls) :
    Post (precondElim.transformDecls cWF mark tyTaken taken listed generatedWF decls)
      fun r => ProcsOK r.2.1 := by
  unfold precondElim.transformDecls
  dsimp only
  refine .bind (Post.forIn_loop
    (I := fun b : Std.HashSet String × Array Decl × Bool × Array String × List Decl =>
      ProcsOK b.2.1.toList ∧ ProcsOK b.2.2.2.2)
    (J := fun b : Std.HashSet String × Array Decl × Bool × Array String × List Decl =>
      ProcsOK b.2.1.toList)
    (fun b => b.2.2.2.2.length) ⟨nofun, hd⟩ fun b hb => ?_) fun r hr => .pure hr
  obtain ⟨tk, acc, ch, wl, rem⟩ := b
  obtain ⟨ha, hr⟩ := hb
  dsimp only at ha hr ⊢
  split
  · rename_i hne
    obtain ⟨d, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hrest : ProcsOK rest := fun q md h => hr q md (List.mem_cons_of_mem _ h)
    simp only [List.head_cons, List.tail_cons]
    have hd1 : ProcsOK [d] := fun q md h =>
      hr q md (List.mem_cons.2 (.inl (List.mem_singleton.1 h)))
    split
    · rename_i _ p md
      have hp : BracketPre p := hd1 p md (List.mem_singleton_self _)
      split
      · exact .pure ⟨⟨procsOK_push ha hd1, hrest⟩, by simp⟩
      refine .bind (Post.true _) fun F _ => ?_
      split
      all_goals
        simp only [pure_bind]
        repeat'
          first
          | exact .throw
          | refine .bind (transformCFG_labels _ _ _ _) fun _ hl => ?_
          | refine .bind (Post.true _) fun _ _ => ?_
          | refine .pure ⟨⟨?_, hrest⟩, by simp⟩
          | split
      all_goals dsimp only
      all_goals refine procsOK_push (procsOK_insertBeforeRun ha ?_) fun q md' h => ?_
      all_goals first
        | exact mkWFLemmas_procsOK _ _ _ _ _
        | exact fun _ _ h => absurd h List.not_mem_nil
        | (intro q' md'' h'
           cases List.mem_singleton.1 h'
           exact mkContractWFProc_bracketPre hp ‹_›)
        | (cases List.mem_singleton.1 h
           refine hp.transfer rfl rfl (rel₂_refl _) (rel₂_refl _) fun g o hg => ?_
           first
             | (rw [‹p.body = Body.abstract›] at hg; cases hg)
             | (cases hg; done)
             | (cases hg; exact ⟨_, _, ‹p.body = _›, ‹_›⟩))
    all_goals
      repeat'
        first
        | exact .throw
        | refine .bind (Post.true _) fun _ _ => ?_
        | refine .pure ⟨⟨?_, hrest⟩, by simp⟩
        | split
    all_goals dsimp only
    all_goals first
      | exact procsOK_push ha hd1
      | exact procsOK_push (procsOK_app ha (mkFuncWFLemmas_procsOK _ _ _ _ _ _))
          fun _ _ h => by simp at h
      | exact procsOK_push (procsOK_app ha (mkWFLemmas_procsOK _ _ _ _ _))
          fun _ _ h => by simp at h
      | exact procsOK_push (procsOK_app (procsOK_app ha (procsOK_foldl_flatten _ _ _ _ _ _))
          fun _ _ h => by simp at h) fun _ _ h => by simp at h
  · exact .pure ha

/-- **Precondition elimination keeps `BracketPre` of every procedure.** -/
private theorem precondElim_post (p : Program) (cWF : ContractWFMode)
    (tyTaken : Std.HashSet String) (hP : EveryProc BracketPre p) :
    Post (precondElim p cWF tyTaken) fun r => EveryProc BracketPre r.2 := by
  intro σ r σ' h
  have ht := transformDecls_post cWF (insertedCheckKey p) tyTaken
    (Std.HashSet.ofList p.takenNamesAndFuncs)
    (Std.HashSet.ofList (List.flatMap Decl.lemmaNames p.decls))
    (Std.HashSet.ofList (p.decls.flatMap fun
      | .proc q _ => q.header.lemmas.filter (Procedure.isWFProcName q.header.name.name)
      | _ => [])) (decls := p.decls) fun q md h => hP q md h
  unfold precondElim at h
  simp only [bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, MonadExcept.tryCatch,
    tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.lift, getFactory, setFactory,
    get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, modify,
    modifyGet, MonadStateOf.modifyGet, ExceptT.run, pure, ExceptT.pure,
    StateT.pure, Functor.map, StateT.map, EarlyReturnT.return, throw, throwThe,
    MonadExceptOf.throw, EarlyReturn.runK] at h
  generalize hr : precondElim.transformDecls _ _ _ _ _ _ _ σ = res at h
  obtain ⟨_ | ⟨c, ds, wl⟩, σ1⟩ := res
  all_goals simp only [StateT.pure, StateT.map, StateT.bind, StateT.modifyGet,
    ExceptT.bindCont, pure, bind] at h
  · cases h
  obtain ⟨⟨-, rfl⟩, -⟩ := h
  exact fun q md hq => freshenCheckLabels_procsOK _ _ (ht _ _ _ hr) q md hq

/-- **Precondition elimination keeps `BracketPre` of every procedure**, in either contract
    mode: it inserts checks into procedure bodies, which keeps their headers' parameters, their
    contracts and their CFG labels, and the well-formedness procedures it adds meet it
    (`mkContractWFProc_bracketPre`). -/
theorem precondElim_keeps_bracketPre (cWF : ContractWFMode) :
    PhaseKeeps (precondElimPipelinePhase cWF) (EveryProc BracketPre) := by
  intro prog out hr hP
  obtain ⟨s, s', b, h⟩ := hr
  refine Post.recordIdentPrefixes (Q := EveryProc BracketPre) (Post.withClaimedPrefixes
    (fun _ => .bind (Post.true _) fun _ _ => .bind (precondElim_post prog cWF _ hP)
      fun r hr => .bind (Post.true _) fun _ _ => .pure ?_) fun _ _ h => h)
    (fun _ _ h => h) _ _ _ h
  split
  · exact hr
  · exact hr

end -- public section

end Transport
end Core
