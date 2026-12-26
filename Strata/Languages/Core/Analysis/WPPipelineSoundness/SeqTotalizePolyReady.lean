/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalize
import all Strata.Transform.CoreTransform
import all Strata.Transform.Simplify
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeEval
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyped
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeProg
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalize

/-! # Totalization keeps what `genOpaqueTypeParams` reads

`seqTotalize` renames the checked sequence operations to their total twins, which have the same
signatures. So the bodies of the polymorphic procedures stay typed by the type checker's rules,
over a context whose function table also gives the twins (`PolyBodiesTypeSpec`), and Simplify's
factory of the totalized program, over the totalized state's factory, holds each function of
the source program's factory or its totalization, so it stays sound for evaluation and the
bodies and their instances stay `Simplify.Block.exprsOKIn` over it
(`SimplifyReadyAtInstances`).

Key theorems: `programFactory_run`, `seqTotalize_polyReady`. -/

public section

namespace Core.SeqTotalize

open Core Imperative Lambda Core.Specification.Analysis Core.Specification.Analysis.WPPipeline

/-! ## Simplify's program factory, as a function of the state's factory -/

/-- One declaration's step of the datatype loop of Simplify's program factory: a datatype block
    adds the functions generated for it. -/
@[expose] def dtAdd (F : Lambda.Factory CoreLParams) :
    Decl → Except Strata.Message (Lambda.Factory CoreLParams)
  | .type (.data d) _ => (Lambda.genBlockFactory (T := CoreLParams) d).bind F.addFactory
  | _ => .ok F

/-- The functions a list of declarations declares, as Simplify's program factory reads them. -/
@[expose] def declaredOf (ds : List Decl) : List (Lambda.LFunc CoreLParams) :=
  ds.flatMap fun
    | .func func _ => [func.toLFunc]
    | .recFuncBlock funcs _ => funcs.map (·.toLFunc)
    | _ => []

/-- A function, or the declared function of its name when `D` has one. -/
@[expose] def overrideBy (D : List (Lambda.LFunc CoreLParams)) (fn : Lambda.LFunc CoreLParams) :
    Lambda.LFunc CoreLParams :=
  (D.find? (·.name.name == fn.name.name)).getD fn

/-- What Simplify's program factory does after the datatype loop: the declared functions replace
    the factory's functions of their names, and are added when new. -/
@[expose] def pfFinal (ds : List Decl) (F : Lambda.Factory CoreLParams) :
    Lambda.Factory CoreLParams :=
  (declaredOf ds).foldl Lambda.FactoryG.pushIfNew
    (Lambda.FactoryG.ofArray (F.toArray.map (overrideBy (declaredOf ds))))

/-- A loop over declarations whose body runs one `dtAdd` step leaves the state and returns the
    `dtAdd` fold. -/
private theorem forIn_run {body : Decl → Lambda.Factory CoreLParams →
      Transform.CoreTransformM (ForInStep (Lambda.Factory CoreLParams))}
    (hb : ∀ d F, (body d F).run = fun t => ((dtAdd F d).map ForInStep.yield, t)) :
    ∀ (ds : List Decl) (F : Lambda.Factory CoreLParams),
      (forIn ds F body).run = fun t => (ds.foldlM dtAdd F, t)
  | [], _ => rfl
  | d :: ds, F => by
    rw [List.forIn_cons, ExceptT.run_bind, hb]
    funext t
    simp only [bind, StateT.bind, List.foldlM_cons]
    rcases dtAdd F d with e | G
    · rfl
    · exact congrFun (forIn_run hb ds G) t

/-- `forIn_run`, as an equation of computations. -/
private theorem forIn_eq {body : Decl → Lambda.Factory CoreLParams →
      Transform.CoreTransformM (ForInStep (Lambda.Factory CoreLParams))}
    (hb : ∀ d F, (body d F).run = fun t => ((dtAdd F d).map ForInStep.yield, t))
    (ds : List Decl) (F : Lambda.Factory CoreLParams) :
    forIn ds F body = ExceptT.mk fun t => (ds.foldlM dtAdd F, t) :=
  ExceptT.ext (forIn_run hb ds F)

/-- **Simplify's program factory reads only the state's factory and leaves the state**: it is
    the `dtAdd` fold over the declarations, finished by `pfFinal`. -/
theorem programFactory_run (p : Program) (t : Transform.CoreTransformState) :
    (Core.Simplify.programFactory p).run t =
      ((p.decls.foldlM dtAdd t.factory).map (pfFinal p.decls), t) := by
  unfold Core.Simplify.programFactory
  conv =>
    pattern (forIn _ _ _)
    rw [forIn_eq fun d F => by
        funext t
        split
        · rename_i blk _
          simp only [dtAdd]
          rcases genBlockFactory (T := CoreLParams) blk with e | G
          · rfl
          · rcases h2 : F.addFactory G with e | H <;>
              simp [ExceptT.run, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure,
                StateT.bind, StateT.pure, pure, h2, throw, throwThe, MonadExceptOf.throw,
                Transform.liftDiag, Except.bind, Except.map]
        · rename_i hd
          cases d <;> try rfl
          rename_i ty _
          cases ty <;> first | rfl | exact (hd _ _ rfl).elim]
  simp only [Transform.getFactory, get, getThe, MonadStateOf.get, liftM,
    monadLift, MonadLift.monadLift, ExceptT.lift, bind, pure, Functor.map,
    ExceptT.pure, ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont, StateT.map, StateT.get,
    StateT.pure, StateT.bind, Except.map]
  rcases List.foldlM dtAdd t.factory p.decls with e | G <;> rfl

/-! ## The factories of the source and of the totalized program, function by function -/

/-- A function of a factory and the function at its place in another: the same function, or its
    totalization. -/
@[expose] def TotRel (f g : LFunc CoreLParams) : Prop := g = f ∨ g = totLF f

/-- `TotRel` keeps names. -/
theorem TotRel.name {f g : LFunc CoreLParams} (h : TotRel f g) : g.name.name = f.name.name := by
  rcases h with rfl | rfl
  · rfl
  · exact totLF_name f

/-- Pushing related lists of functions onto related factories keeps them related. -/
private theorem rel₂_foldl_pushIfNew {R : LFunc CoreLParams → LFunc CoreLParams → Prop}
    (hname : ∀ g g', R g g' → g'.name.name = g.name.name) :
    ∀ {l l' : List (LFunc CoreLParams)}, List.Rel₂ R l l' → ∀ {F F' : Lambda.Factory CoreLParams},
      List.Rel₂ R F.toArray.toList F'.toArray.toList →
      List.Rel₂ R (l.foldl FactoryG.pushIfNew F).toArray.toList
        (l'.foldl FactoryG.pushIfNew F').toArray.toList
  | _, _, .nil => fun h => h
  | _, _, .cons hr hl => fun h =>
    rel₂_foldl_pushIfNew hname hl (FactoryG.forall₂_pushIfNew hname h hr)

/-- A successful `tryPush` fold onto the second of two related factories succeeds onto the first,
    with related results. -/
private theorem foldlM_tryPush_rel {R : LFunc CoreLParams → LFunc CoreLParams → Prop}
    (hname : ∀ g g', R g g' → g'.name.name = g.name.name) (hrefl : ∀ g, R g g) :
    ∀ (l : List (LFunc CoreLParams)) {F F' H' : Lambda.Factory CoreLParams},
      List.Rel₂ R F.toArray.toList F'.toArray.toList →
      (l.foldlM (·.tryPush ·) F' : Except Strata.Message _) = .ok H' →
      ∃ H, (l.foldlM (·.tryPush ·) F : Except Strata.Message _) = .ok H ∧
        List.Rel₂ R H.toArray.toList H'.toArray.toList
  | [], _, _, _, h, hok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hok ⊢
    exact ⟨_, rfl, hok ▸ h⟩
  | f :: l, F, F', H', h, hok => by
    simp only [List.foldlM_cons, bind, Except.bind] at hok ⊢
    rcases hp : F'.tryPush f with _ | G'
    · rw [hp] at hok
      cases hok
    rw [hp] at hok
    have hn : f.name.name ∉ F := fun hm => by
      have hm' := (FactoryG.mem_of_forall₂ hname h _).2 hm
      simp [FactoryG.tryPush, hm'] at hp
    have hF : F.tryPush f = .ok (F.pushIfNew f) := by simp [FactoryG.tryPush, FactoryG.pushIfNew, hn]
    rw [hF]
    exact foldlM_tryPush_rel hname hrefl l
      (FactoryG.tryPush_eq_pushIfNew hp ▸ FactoryG.forall₂_pushIfNew hname h (hrefl f)) hok

/-- `dtAdd` of the totalization of a declaration is `dtAdd` of the declaration. -/
private theorem dtAdd_totDecl (F : Lambda.Factory CoreLParams) (d : Decl) :
    dtAdd F (totDecl d) = dtAdd F d := by
  cases d <;> rfl

/-- **A successful datatype loop of the totalized declarations from the second of two related
    factories succeeds for the declarations from the first**, with related results. -/
theorem foldlM_dtAdd_rel {R : LFunc CoreLParams → LFunc CoreLParams → Prop}
    (hname : ∀ g g', R g g' → g'.name.name = g.name.name) (hrefl : ∀ g, R g g) :
    ∀ (ds : List Decl) {F F' H' : Lambda.Factory CoreLParams},
      List.Rel₂ R F.toArray.toList F'.toArray.toList →
      (ds.map totDecl).foldlM dtAdd F' = .ok H' →
      ∃ H, ds.foldlM dtAdd F = .ok H ∧ List.Rel₂ R H.toArray.toList H'.toArray.toList
  | [], _, _, _, h, hok => by
    simp only [List.map_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hok ⊢
    exact ⟨_, rfl, hok ▸ h⟩
  | d :: ds, F, F', H', h, hok => by
    simp only [List.map_cons, List.foldlM_cons, bind, Except.bind, dtAdd_totDecl] at hok ⊢
    rcases hd : dtAdd F' d with _ | G'
    · rw [hd] at hok
      cases hok
    rw [hd] at hok
    obtain ⟨G, hG, hr⟩ :
        ∃ G, dtAdd F d = .ok G ∧ List.Rel₂ R G.toArray.toList G'.toArray.toList := by
      cases d
      case type ty md =>
        cases ty
        case data blk =>
          simp only [dtAdd] at hd ⊢
          rcases hb : genBlockFactory (T := CoreLParams) blk with _ | B
          · rw [hb] at hd
            cases hd
          rw [hb] at hd
          simp only [Except.bind] at hd ⊢
          unfold FactoryG.addFactory FactoryG.tryAddAll at hd ⊢
          rw [← Array.foldlM_toList] at hd ⊢
          exact foldlM_tryPush_rel hname hrefl _ h hd
        all_goals exact ⟨F, rfl, (Except.ok.inj hd) ▸ h⟩
      all_goals exact ⟨F, rfl, (Except.ok.inj hd) ▸ h⟩
    rw [hG]
    exact foldlM_dtAdd_rel hname hrefl ds hr hok

/-- Replacing related functions by the declared functions of related lists keeps them
    related. -/
private theorem overrideBy_rel :
    ∀ {D D' : List (LFunc CoreLParams)}, List.Rel₂ TotRel D D' → ∀ {a b : LFunc CoreLParams},
      TotRel a b → TotRel (overrideBy D a) (overrideBy D' b)
  | _, _, .nil, _, _, h => h
  | d :: _, d' :: _, .cons hd hr, a, b, h => by
    unfold overrideBy at *
    simp only [List.find?_cons, hd.name, h.name]
    split
    · exact hd
    · have ih := overrideBy_rel hr h
      unfold overrideBy at ih
      rwa [h.name] at ih

/-- A map of related lists by functions taking related functions to related ones. -/
private theorem rel₂_map {f g : LFunc CoreLParams → LFunc CoreLParams}
    (hfg : ∀ a b, TotRel a b → TotRel (f a) (g b)) :
    ∀ {l l' : List (LFunc CoreLParams)}, List.Rel₂ TotRel l l' →
      List.Rel₂ TotRel (l.map f) (l'.map g)
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons (hfg _ _ h) (rel₂_map hfg hr)

/-- **The end of Simplify's program factory keeps factories related**, when the declared
    functions are related. -/
theorem pfFinal_rel {ds ds' : List Decl} (hD : List.Rel₂ TotRel (declaredOf ds) (declaredOf ds'))
    {F G : Lambda.Factory CoreLParams} (h : List.Rel₂ TotRel F.toArray.toList G.toArray.toList) :
    List.Rel₂ TotRel (pfFinal ds F).toArray.toList (pfFinal ds' G).toArray.toList := by
  have hn : ∀ g g' : LFunc CoreLParams, TotRel g g' → g'.name.name = g.name.name :=
    fun _ _ r => r.name
  unfold pfFinal FactoryG.ofArray FactoryG.append
  refine rel₂_foldl_pushIfNew hn hD ?_
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, Array.toList_map]
  exact rel₂_foldl_pushIfNew hn (rel₂_map (fun _ _ => overrideBy_rel hD) h) .nil

/-- **The functions the totalized declarations declare are the totalizations of those the
    declarations declare**, when none is named like a built-in. -/
theorem declaredOf_rel {ds : List Decl}
    (hn : ∀ d ∈ ds, ∀ f ∈ d.funcs, f.name.name ∉ Core.Factory) :
    List.Rel₂ TotRel (declaredOf ds) (declaredOf (ds.map totDecl)) := by
  have hf : ∀ f : Function, f.name.name ∉ Core.Factory → TotRel f.toLFunc (totFn f).toLFunc :=
    fun f hf => .inr (by simp [totLF, LFuncDefined.toLFunc, hf])
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    have hds := ih fun d' hd' => hn d' (List.mem_cons_of_mem _ hd')
    have hd := hn d List.mem_cons_self
    simp only [declaredOf, List.map_cons, List.flatMap_cons] at hds ⊢
    refine List.Rel₂.append ?_ hds
    cases d with
    | func f md => exact .cons (hf f (hd f (by simp [Decl.funcs]))) .nil
    | recFuncBlock fs md =>
      simp only [totDecl, List.map_map]
      have hfs : ∀ f ∈ fs, f.name.name ∉ Core.Factory := fun f hm => hd f (by simpa [Decl.funcs])
      clear hd hds ih hn
      induction fs with
      | nil => exact .nil
      | cons f fs ihf =>
        exact .cons (hf f (hfs f List.mem_cons_self))
          (ihf fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    | _ => exact .nil

/-! ## Related factories evaluate alike -/

/-- A relation of lists, weakened and flipped. -/
private theorem rel₂_flip {R S : LFunc CoreLParams → LFunc CoreLParams → Prop}
    (hRS : ∀ a b, R a b → S b a) :
    ∀ {l l' : List (LFunc CoreLParams)}, List.Rel₂ R l l' → List.Rel₂ S l' l
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons (hRS _ _ h) (rel₂_flip hRS hr)

/-- A relation of lists, weakened. -/
private theorem rel₂_imp {R S : LFunc CoreLParams → LFunc CoreLParams → Prop}
    (hRS : ∀ a b, R a b → S a b) :
    ∀ {l l' : List (LFunc CoreLParams)}, List.Rel₂ R l l' → List.Rel₂ S l l'
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons (hRS _ _ h) (rel₂_imp hRS hr)

/-- `TotRel` keeps signatures. -/
private theorem TotRel.sameSig {f g : LFunc CoreLParams} (h : TotRel f g) : SameSig f g := by
  rcases h with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨h0, h1, h2, h3, -⟩ := totLF_sig f
    exact ⟨congrArg (·.name) h0, h1, h2, h3⟩

/-- `TotRel` keeps signatures and constructor flags. -/
private theorem TotRel.sameSigC {f g : LFunc CoreLParams} (h : TotRel f g) : SameSigC f g := by
  refine ⟨h.sameSig, ?_⟩
  rcases h with rfl | rfl
  · rfl
  · exact (totLF_sig f).2.2.2.2.2

/-- A name of the second of two related factories names a related function of the first. -/
private theorem rel_mem {F G : Lambda.Factory CoreLParams}
    (h : List.Rel₂ TotRel F.toArray.toList G.toArray.toList) {n : String} (hf : n ∈ G) :
    ∃ hn : n ∈ F, TotRel (F[n]'hn) (G[n]'hf) := by
  obtain ⟨g, hg, hr⟩ := FactoryG.getElem?_of_forall₂ (fun _ _ r => TotRel.name r) h
    (FactoryG.getElem?_of_mem hf)
  refine ⟨FactoryG.getElem?_some_implies_mem hg, ?_⟩
  rw [FactoryG.getElem?_some_getElem hg]
  exact hr

/-- **A factory related function by function to one sound for evaluation is sound for
    evaluation**, when it resolves the checked sequence operations and their twins to Core's
    built-ins. -/
theorem evalSoundWF_of_rel {F G : Lambda.Factory CoreLParams}
    (hrel : List.Rel₂ TotRel F.toArray.toList G.toArray.toList) (hF : FactoryG.EvalSoundWF F)
    (hB' : SeqBuiltins G) (hT' : TwinBuiltins G) : FactoryG.EvalSoundWF G := by
  obtain ⟨⟨tf, hwf⟩, hstep⟩ := hF
  have hFG := rel₂_imp (fun _ _ r => TotRel.sameSig r) hrel
  have hGF := rel₂_flip (S := SameSig) (fun _ _ r => by
    obtain ⟨h0, h1, h2, h3⟩ := TotRel.sameSig r
    exact ⟨h0.symm, h1.symm, h2.symm, h3.symm⟩) hrel
  have hc := isGroundConstr_congr_of_rel₂ (fun _ _ r => TotRel.sameSigC r) hrel
  have hc' : ∀ n as s, G.isGroundConstr n as s = F.isGroundConstr n as s :=
    fun _ _ _ => (hc ..).symm
  have hops : ∀ e, OpsConsistent F e → ∀ e', (e' = e ∨ e' = tot e) → OpsConsistent G e' := by
    rintro e he e' (rfl | rfl)
    · exact opsConsistent_sameSigC hFG hc he
    · exact opsConsistent_tot hB' hT' (opsConsistent_sameSigC hFG hc he)
  refine ⟨⟨tf, ⟨⟨fun lf hlf => ?_⟩, fun lf hlf hc => ?_, hwf.tfWF⟩⟩, fun tyMap => ?_⟩
  · obtain ⟨g, hg, hr⟩ := FactoryG.forall₂_mem_right hrel (Array.mem_toList_iff.2 hlf)
    rcases hr with rfl | rfl
    · exact hwf.factoryWF.lfuncs_wf _ (Array.mem_toList_iff.1 hg)
    · exact lfuncWF_totLF (hwf.factoryWF.lfuncs_wf g (Array.mem_toList_iff.1 hg))
  · obtain ⟨g, hg, hr⟩ := FactoryG.forall₂_mem_right hrel (Array.mem_toList_iff.2 hlf)
    rcases hr with rfl | rfl
    · exact hwf.constrWF _ (Array.mem_toList_iff.1 hg) hc
    · obtain ⟨d, hd, c, hcm, rfl⟩ :=
        hwf.constrWF g (Array.mem_toList_iff.1 hg) ((totLF_sig g).2.2.2.2.2 ▸ hc)
      exact ⟨d, hd, c, hcm, totLF_constrFunc c d⟩
  obtain ⟨hwt, hewt, hbo, heo, hba, hea⟩ := hstep tyMap
  refine ⟨fun f hf body hb => ?_, fun f hf ce hce md args result S h hargs => ?_,
    fun f hf body callee args S hb hS => ?_, fun f hf ce md opTy args result hce h hargs => ?_,
    fun f hf body S args hb hlen hargs => ?_, fun f hf ce md opTy args result hce h hargs => ?_⟩
  all_goals obtain ⟨hn, he⟩ := rel_mem hrel hf
  all_goals rcases he with he | he
  all_goals obtain ⟨-, h1, h2, h3, h4, -⟩ := totLF_sig (F[f]'hn)
  · rw [he] at hb ⊢
    exact hwt f hn body hb
  · rw [he] at hb ⊢
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    obtain ⟨ht, ha⟩ := hwt f hn b₀ hb₀
    rw [h3, h2]
    rcases hbb with rfl | rfl
    · exact ⟨ht, ha⟩
    · exact ⟨HasTypeA_tot ht, (fvars_annotated_tot _ _).2 ha⟩
  · rw [he] at hce h hargs ⊢
    exact hewt f hn ce hce md args result S h hargs
  · rw [he] at hce h hargs ⊢
    rw [h4] at hce
    rw [totLF_instTy] at h
    rw [h2] at hargs
    rw [h3]
    exact hewt f hn ce hce md args result S h hargs
  · rw [he] at hb hS
    exact hops _ (hbo f hn body callee args S hb hS) _ (.inl rfl)
  · rw [he] at hb hS
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    rw [totLF_computeTypeSubst] at hS
    have ho := hbo f hn b₀ callee args S hb₀ hS
    rcases hbb with rfl | rfl
    · exact hops _ ho _ (.inl rfl)
    · rw [applyTypeSubst_tot]
      exact hops _ ho _ (.inr rfl)
  · rw [he] at hce
    exact opsConsistent_sameSigC hFG hc (heo f hn ce md opTy args result hce h
      fun a ha => opsConsistent_sameSigC hGF hc' (hargs a ha))
  · rw [he] at hce
    rw [h4] at hce
    exact opsConsistent_sameSigC hFG hc (heo f hn ce md opTy args result hce h
      fun a ha => opsConsistent_sameSigC hGF hc' (hargs a ha))
  · rw [he] at hb hlen ⊢
    exact hba f hn _ S args hb hlen hargs
  · rw [he] at hb hlen ⊢
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    rw [h2] at hlen ⊢
    rcases hbb with rfl | rfl
    · exact hba f hn _ S args hb₀ hlen hargs
    · rw [applyTypeSubst_tot]
      exact (fvars_annotated_substFvarsLifting_tot tyMap _ _).2 (hba f hn _ S args hb₀ hlen hargs)
  · rw [he] at hce
    exact hea f hn ce md opTy args result hce h hargs
  · rw [he] at hce
    rw [h4] at hce
    exact hea f hn ce md opTy args result hce h hargs

/-- **A factory related function by function to one sound for evaluation at Simplify's calls is
    sound for evaluation at Simplify's calls**, when it resolves the checked sequence operations
    and their twins to Core's built-ins. -/
theorem simplifyEvalSoundWF_of_rel {F G : Lambda.Factory CoreLParams}
    (hrel : List.Rel₂ TotRel F.toArray.toList G.toArray.toList) (hF : SimplifyEvalSoundWF F)
    (hB' : SeqBuiltins G) (hT' : TwinBuiltins G) : SimplifyEvalSoundWF G := by
  obtain ⟨⟨tf, hwf⟩, hwt, hewt, hbo, heo, hba, hea⟩ := hF
  have hFG := rel₂_imp (fun _ _ r => TotRel.sameSig r) hrel
  have hGF := rel₂_flip (S := SameSig) (fun _ _ r => by
    obtain ⟨h0, h1, h2, h3⟩ := TotRel.sameSig r
    exact ⟨h0.symm, h1.symm, h2.symm, h3.symm⟩) hrel
  have hc := isGroundConstr_congr_of_rel₂ (fun _ _ r => TotRel.sameSigC r) hrel
  have hc' : ∀ n as s, G.isGroundConstr n as s = F.isGroundConstr n as s :=
    fun _ _ _ => (hc ..).symm
  have hops : ∀ e, OpsConsistent F e → ∀ e', (e' = e ∨ e' = tot e) → OpsConsistent G e' := by
    rintro e he e' (rfl | rfl)
    · exact opsConsistent_sameSigC hFG hc he
    · exact opsConsistent_tot hB' hT' (opsConsistent_sameSigC hFG hc he)
  refine ⟨⟨tf, ⟨⟨fun lf hlf => ?_⟩, fun lf hlf hc => ?_, hwf.tfWF⟩⟩, fun f hf body hb => ?_,
    fun f hf ce hce md args result S h hoc hargs => ?_,
    fun f hf body callee args S hb hS => ?_,
    fun m o ty fn ce md args r hfn hce hop hev hargs => ?_,
    fun tyMap f hf body S args hb hlen hargs => ?_,
    fun tyMap f hf ce md opTy args result hce h hargs => ?_⟩
  · obtain ⟨g, hg, hr⟩ := FactoryG.forall₂_mem_right hrel (Array.mem_toList_iff.2 hlf)
    rcases hr with rfl | rfl
    · exact hwf.factoryWF.lfuncs_wf _ (Array.mem_toList_iff.1 hg)
    · exact lfuncWF_totLF (hwf.factoryWF.lfuncs_wf g (Array.mem_toList_iff.1 hg))
  · obtain ⟨g, hg, hr⟩ := FactoryG.forall₂_mem_right hrel (Array.mem_toList_iff.2 hlf)
    rcases hr with rfl | rfl
    · exact hwf.constrWF _ (Array.mem_toList_iff.1 hg) hc
    · obtain ⟨d, hd, c, hcm, rfl⟩ :=
        hwf.constrWF g (Array.mem_toList_iff.1 hg) ((totLF_sig g).2.2.2.2.2 ▸ hc)
      exact ⟨d, hd, c, hcm, totLF_constrFunc c d⟩
  rotate_left 3
  · have hf := FactoryG.getElem?_some_implies_mem hfn
    obtain ⟨hn, he⟩ := rel_mem hrel hf
    rw [FactoryG.getElem?_some_getElem hfn] at he
    obtain ⟨-, -, -, -, h4, -⟩ := totLF_sig (F[o.name]'hn)
    have hce' : (F[o.name]'hn).concreteEval = some ce := by
      rcases he with rfl | rfl
      · exact hce
      · exact h4 ▸ hce
    exact opsConsistent_sameSigC hFG hc (heo m o ty _ ce md args r (FactoryG.getElem?_of_mem hn)
      hce' (opsConsistent_sameSigC hGF hc' hop) hev
      fun a ha => opsConsistent_sameSigC hGF hc' (hargs a ha))
  rotate_right 3
  all_goals obtain ⟨hn, he⟩ := rel_mem hrel hf
  all_goals rcases he with he | he
  all_goals obtain ⟨-, h1, h2, h3, h4, -⟩ := totLF_sig (F[f]'hn)
  · rw [he] at hb ⊢
    exact hwt f hn body hb
  · rw [he] at hb ⊢
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    obtain ⟨ht, ha⟩ := hwt f hn b₀ hb₀
    rw [h3, h2]
    rcases hbb with rfl | rfl
    · exact ⟨ht, ha⟩
    · exact ⟨HasTypeA_tot ht, (fvars_annotated_tot _ _).2 ha⟩
  · rw [he] at hce h hargs ⊢
    exact hewt f hn ce hce md args result S h
      (fun a ha => opsConsistent_sameSigC hGF hc' (hoc a ha)) hargs
  · rw [he] at hce h hargs ⊢
    rw [h4] at hce
    rw [totLF_instTy] at h
    rw [h2] at hargs
    rw [h3]
    exact hewt f hn ce hce md args result S h
      (fun a ha => opsConsistent_sameSigC hGF hc' (hoc a ha)) hargs
  · rw [he] at hb hS
    exact hops _ (hbo f hn body callee args S hb hS) _ (.inl rfl)
  · rw [he] at hb hS
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    rw [totLF_computeTypeSubst] at hS
    have ho := hbo f hn b₀ callee args S hb₀ hS
    rcases hbb with rfl | rfl
    · exact hops _ ho _ (.inl rfl)
    · rw [applyTypeSubst_tot]
      exact hops _ ho _ (.inr rfl)
  · rw [he] at hb hlen ⊢
    exact hba tyMap f hn _ S args hb hlen hargs
  · rw [he] at hb hlen ⊢
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    rw [h2] at hlen ⊢
    rcases hbb with rfl | rfl
    · exact hba tyMap f hn _ S args hb₀ hlen hargs
    · rw [applyTypeSubst_tot]
      exact (fvars_annotated_substFvarsLifting_tot tyMap _ _).2
        (hba tyMap f hn _ S args hb₀ hlen hargs)
  · rw [he] at hce
    exact hea tyMap f hn ce md opTy args result hce h hargs
  · rw [he] at hce
    rw [h4] at hce
    exact hea tyMap f hn ce md opTy args result hce h hargs

/-! ## Names Simplify's program factory keeps -/

/-- A successful datatype loop keeps the function a factory finds under a name. -/
private theorem foldlM_dtAdd_keep {n : String} {c : LFunc CoreLParams} :
    ∀ (ds : List Decl) {F H : Lambda.Factory CoreLParams}, ds.foldlM dtAdd F = .ok H →
      F[n]? = some c → H[n]? = some c
  | [], _, _, h, hc => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hc
  | d :: ds, F, H, h, hc => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    rcases hd : dtAdd F d with _ | G
    · rw [hd] at h
      cases h
    rw [hd] at h
    refine foldlM_dtAdd_keep ds h ?_
    cases d
    case type ty md =>
      cases ty
      case data blk =>
        simp only [dtAdd] at hd
        rcases hb : genBlockFactory (T := CoreLParams) blk with _ | B
        · rw [hb] at hd
          cases hd
        rw [hb] at hd
        rw [FactoryG.getElem?_addFactory hd, hc]
        rfl
      all_goals exact (Except.ok.inj hd) ▸ hc
    all_goals exact (Except.ok.inj hd) ▸ hc

/-- `overrideBy` keeps names. -/
theorem overrideBy_name (D : List (LFunc CoreLParams)) (fn : LFunc CoreLParams) :
    (overrideBy D fn).name.name = fn.name.name := by
  unfold overrideBy
  rcases h : D.find? (·.name.name == fn.name.name) with _ | g
  · simp [h]
  · simpa [h] using List.find?_some h

/-- The end of Simplify's program factory keeps the function a factory finds under a name no
    declared function has. -/
private theorem pfFinal_keep {ds : List Decl} {F : Lambda.Factory CoreLParams} {n : String}
    {c : LFunc CoreLParams} (hc : F[n]? = some c) (hn : ∀ f ∈ declaredOf ds, f.name.name ≠ n) :
    (pfFinal ds F)[n]? = some c := by
  unfold pfFinal
  refine FactoryG.getElem?_foldl_pushIfNew_of _ ?_
  rw [FactoryG.getElem?_ofArray_map F _ (overrideBy_name _), hc]
  have hcn := FactoryG.getElem?_name hc
  simp only [Option.map_some, overrideBy, Option.some.injEq]
  rw [List.find?_eq_none.2 fun f hf => by simpa [hcn] using hn f hf]
  rfl

/-- A function `declaredOf` reads is a function of a declaration. -/
private theorem mem_declaredOf {ds : List Decl} {f : LFunc CoreLParams} (h : f ∈ declaredOf ds) :
    ∃ d ∈ ds, ∃ g ∈ d.funcs, f = g.toLFunc := by
  simp only [declaredOf, List.mem_flatMap] at h
  obtain ⟨d, hd, hf⟩ := h
  cases d <;> simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hf
  · exact ⟨_, hd, _, List.mem_singleton_self _, hf⟩
  · obtain ⟨g, hg, rfl⟩ := hf
    exact ⟨_, hd, g, hg, rfl⟩

/-- **Simplify's program factory keeps the function the state's factory finds under a name no
    program function has.** -/
theorem programFactory_keep {ds : List Decl} {F H : Lambda.Factory CoreLParams} {n : String}
    {c : LFunc CoreLParams} (h : ds.foldlM dtAdd F = .ok H) (hc : F[n]? = some c)
    (hn : ∀ d ∈ ds, ∀ g ∈ d.funcs, g.name.name ≠ n) : (pfFinal ds H)[n]? = some c :=
  pfFinal_keep (foldlM_dtAdd_keep ds h hc) fun f hf => by
    obtain ⟨d, hd, g, hg, rfl⟩ := mem_declaredOf hf
    exact hn d hd g hg

/-! ## Simplify's typing after totalization -/

/-- `tot` keeps what Simplify asks of an expression, over a factory that annotates the twins of
    the checked operations consistently where the source factory annotates them. -/
private theorem exprOK_tot {F G : Lambda.Factory CoreLParams}
    (hop : ∀ e, OpsConsistent F e → OpsConsistent G (tot e)) {Γ : VarTyping Expression}
    {e : Expression.Expr} {ty : Expression.Ty} (h : Simplify.ExprOK F Γ e ty) :
    Simplify.ExprOK G Γ (tot e) ty :=
  ⟨hasType_tot h.1, hop _ h.2.1, by rw [annotateFvars_tot, h.2.2]⟩

mutual
/-- **A statement's counterpart has its expressions `Simplify.ExprOK`** where the statement
    has. -/
theorem StmtTot.exprsOKIn {F G : Lambda.Factory CoreLParams}
    (hop : ∀ e, OpsConsistent F e → OpsConsistent G (tot e)) :
    ∀ {s s' : Statement}, StmtTot s s' → ∀ {Γ : VarTyping Expression},
      Simplify.Stmt.exprsOKIn F Γ s → Simplify.Stmt.exprsOKIn G Γ s'
  | _, _, .cmd (.assert _), _, h => exprOK_tot hop h
  | _, _, .cmd (.check _), _, h => exprOK_tot hop h
  | _, _, .cmd (.assume _), _, h => exprOK_tot hop h
  | _, _, .cmd (.cover _), _, h => exprOK_tot hop h
  | _, _, .cmd (.initDet _), _, h => exprOK_tot hop h
  | _, _, .cmd .initNondet, _, h => h
  | _, _, .cmd (.setDet _), _, h => h.imp fun _ h => ⟨h.1, exprOK_tot hop h.2⟩
  | _, _, .cmd .setNondet, _, h => h
  | _, _, .block hb, _, h => BlockTot.exprsOKIn hop hb h
  | _, _, .iteDet _ ht he, _, h =>
    ⟨exprOK_tot hop h.1, BlockTot.exprsOKIn hop ht h.2.1, BlockTot.exprsOKIn hop he h.2.2⟩
  | _, _, .iteNondet ht he, _, h => ⟨BlockTot.exprsOKIn hop ht h.1, BlockTot.exprsOKIn hop he h.2⟩
  | _, _, .loopDet _ hb, _, h => BlockTot.exprsOKIn hop hb h
  | _, _, .loopNondet hb, _, h => BlockTot.exprsOKIn hop hb h
  | _, _, .exit, _, h => h

/-- `StmtTot.exprsOKIn` for lists. -/
theorem BlockTot.exprsOKIn {F G : Lambda.Factory CoreLParams}
    (hop : ∀ e, OpsConsistent F e → OpsConsistent G (tot e)) :
    ∀ {ss ss' : Statements}, BlockTot ss ss' → ∀ {Γ : VarTyping Expression},
      Simplify.Block.exprsOKIn F Γ ss → Simplify.Block.exprsOKIn G Γ ss'
  | _, _, .nil, _, h => h
  | _, _, .cons hs hr, _, h => by
    refine ⟨StmtTot.exprsOKIn hop hs h.1, ?_⟩
    rw [(StmtTot.struct hs).2.2.2.2.2.2.1]
    exact BlockTot.exprsOKIn hop hr h.2
end

/-! ## What Simplify needs, after totalization -/

/-- A function of a program of the invariant of `.callFree` is named like no built-in. -/
private theorem funcs_not_core {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {p : Program} (hinv : Inv moreFns .callFree s p) :
    ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.name.name ∉ Core.Factory := by
  obtain ⟨hB, ⟨hK, -⟩, -⟩ := hinv
  intro d hd f hf hc
  have hg := FactoryG.getElem?_of_mem hc
  have hs := core_kept hK rfl _ _ hg ((FactoryG.getElem?_name hg).symm ▸ hc)
  rw [hB.funcNamesNotInState d hd f hf] at hs
  cases hs

/-- **Totalization keeps what Simplify needs at every instance** (`SimplifyReadyAtInstances`),
    from a state and program of the invariant of `.callFree`. -/
private theorem simplifyReady_tot {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {p : Program} (hinv : Inv moreFns .callFree s p) :
    SimplifyReadyAtInstances { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl } := by
  have hR := totReady_of_inv hinv
  have hn := funcs_not_core hinv
  obtain ⟨hB, ⟨hK, -⟩, -, -, -, -, -, -, -, -, hPR, -⟩ := hinv
  obtain ⟨hSB, hTB⟩ := builtins_of_kept hK
  intro t ht G t₁ hr
  rw [programFactory_run] at hr
  simp only at ht hr
  rcases hG₁ : (p.decls.map totDecl).foldlM dtAdd t.factory with _ | G₁ <;>
    rw [hG₁] at hr <;> cases hr
  have hbase : List.Rel₂ TotRel s.factory.toArray.toList t.factory.toArray.toList := by
    rw [ht, totalizeFactory_toArray, Array.toList_map]
    generalize s.factory.toArray.toList = l
    induction l with
    | nil => exact .nil
    | cons f l ih => exact .cons (.inr rfl) ih
  obtain ⟨F₁, hF₁, hrel₁⟩ := foldlM_dtAdd_rel (fun _ _ r => TotRel.name r) (fun _ => .inl rfl)
    p.decls hbase hG₁
  have hrel := pfFinal_rel (declaredOf_rel hn) hrel₁
  obtain ⟨hE, hmono, hpoly⟩ := hPR.simplifyReady { t with factory := s.factory } rfl _ _
    (by simp only [programFactory_run, hF₁]; rfl)
  have hkeep : ∀ {n : String} {c : LFunc CoreLParams}, t.factory[n]? = some c →
      (pfFinal (p.decls.map totDecl) G₁)[n]? = some c := fun hc =>
    programFactory_keep hG₁ hc fun d hd g hg hgn => by
      have h0 := funcNamesNotInState_tot hB.funcNamesNotInState d hd g hg
      rw [hgn, ← ht, hc] at h0
      cases h0
  have hB' : SeqBuiltins (pfFinal (p.decls.map totDecl) G₁) := by
    obtain ⟨h1, h2, h3, h4⟩ := seqBuiltins_totalizeFactory hSB
    rw [← ht] at h1 h2 h3 h4
    exact ⟨hkeep h1, hkeep h2, hkeep h3, hkeep h4⟩
  have hT' : TwinBuiltins (pfFinal (p.decls.map totDecl) G₁) := by
    obtain ⟨h1, h2, h3, h4⟩ := twinBuiltins_totalizeFactory hTB
    rw [← ht] at h1 h2 h3 h4
    exact ⟨hkeep h1, hkeep h2, hkeep h3, hkeep h4⟩
  have hop : ∀ e, OpsConsistent (pfFinal p.decls F₁) e →
      OpsConsistent (pfFinal (p.decls.map totDecl) G₁) (tot e) := fun _ he =>
    opsConsistent_tot hB' hT' (opsConsistent_sameSigC (rel₂_imp (fun _ _ r => r.sameSig) hrel)
      (isGroundConstr_congr_of_rel₂ (fun _ _ r => r.sameSigC) hrel) he)
  refine ⟨simplifyEvalSoundWF_of_rel hrel hE hB' hT', fun q' md ss' opq hm hta hb' => ?_,
    fun q' md hm hta tys qi' hi hg ss' opq hb' => ?_⟩
  · obtain ⟨q, ss, hmem, hpt, hb, hr⟩ := body_tot hR hm hb'
    rw [paramTys_procTot hpt]
    exact BlockTot.exprsOKIn hop hr (hmono q md ss opq hmem (hpt.header ▸ hta) hb)
  · obtain ⟨q, hmem, rfl⟩ := proc_mem_tot hm
    obtain ⟨qi, hqi, hpt⟩ := (procTot_of_mem hR hmem).instantiate_rev hi
    rcases hpt.body with ⟨ss, ss'', o, hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
    · rw [hb''] at hb'
      cases hb'
      rw [paramTys_procTot hpt]
      exact BlockTot.exprsOKIn hop hr
        (hpoly q md hmem (totProc_header q ▸ hta) tys qi hqi hg ss _ hb)
    · rw [hb''] at hb'
      cases hb'

/-! ## A context that types the twins -/

/-- A twin is named in `twinNames`. -/
private theorem twin?_mem {n t : String} (h : twin? n = some t) : t ∈ twinNames := by
  unfold twin? at h
  split at h <;> cases h <;> simp [twinNames]

/-- A function named `n` whose type scheme `∀ a. a` has every monotype as an instance. -/
@[expose] def univFn (n : String) : LFunc CoreLParams :=
  { name := ⟨n, ()⟩, typeArgs := ["a"], inputs := [], output := .ftvar "a" }

/-- `F` with every function named in `twinNames` replaced by, or extended with, `univFn`. -/
@[expose] def twinsUniv (F : Lambda.Factory CoreLParams) : Lambda.Factory CoreLParams :=
  (twinNames.map univFn).foldl FactoryG.pushIfNew
    (FactoryG.ofArray (F.toArray.map fun f =>
      if f.name.name ∈ twinNames then univFn f.name.name else f))

/-- `univFn` has the type scheme `∀ a. a`. -/
theorem univFn_type (n : String) : (univFn n).type = .ok (.forAll ["a"] (.ftvar "a")) := (rfl)

/-- `univFn` keeps its name. -/
private theorem univFn_name (n : String) : (univFn n).name.name = n := rfl

/-- **`twinsUniv` gives every twin `univFn` and every other name its function.** -/
private theorem twinsUniv_getElem? (F : Lambda.Factory CoreLParams) (n : String) :
    (twinsUniv F)[n]? = if n ∈ twinNames then some (univFn n) else F[n]? := by
  unfold twinsUniv
  rw [FactoryG.getElem?_foldl_pushIfNew, FactoryG.getElem?_ofArray_map F _ (fun f => by
    split <;> rfl)]
  rcases hF : F[n]? with _ | f
  · split
    · rename_i h
      simp only [twinNames, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · rename_i h
      simp only [Option.map_none, Option.none_or]
      exact List.find?_eq_none.2 fun g hg hgn => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hg
        simp only [univFn_name, beq_iff_eq] at hgn
        exact h (hgn ▸ hm)
  · have hn := FactoryG.getElem?_name hF
    subst hn
    simp only [Option.map_some, Option.some_or]
    split <;> rfl

/-- **With no constructor of `F` under a name of `twinNames`, `twinsUniv F` has the constructors
    of `F`** at every ground signature. -/
private theorem twinsUniv_isGroundConstr {F : Lambda.Factory CoreLParams}
    (hF : ∀ n ∈ twinNames, ∀ f, F[n]? = some f → f.isConstr = Bool.false) (n : String)
    (as : List LSort) (s : LSort) :
    (twinsUniv F).isGroundConstr n as s = F.isGroundConstr n as s := by
  unfold FactoryG.isGroundConstr
  rw [twinsUniv_getElem?]
  by_cases hn : n ∈ twinNames <;> simp only [hn, ↓reduceIte]
  rcases hf : F[n]? with _ | f
  · rfl
  · simp [univFn, hF n hn f hf]

/-- `C` with `twinsUniv` of its functions. -/
@[expose] def twinCtx (C : LContext CoreLParams) : LContext CoreLParams :=
  { C with functions := twinsUniv C.functions }

/-- `tot` keeps the binder annotations. -/
private theorem binderAnnotations_tot (e : Expression.Expr) :
    LExpr.binderAnnotations (tot e) = LExpr.binderAnnotations e := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> simp
  | _ => simp_all [tot]

/-- An operator annotation of `tot e` is one of `e`, or names a twin. -/
private theorem opAnnots_tot (e : Expression.Expr) :
    ∀ p ∈ LExpr.opAnnots (tot e), p ∈ LExpr.opAnnots e ∨ p.1.name ∈ twinNames := by
  induction e with
  | op m o ty =>
    intro x hx
    simp only [tot] at hx
    split at hx
    · rename_i t ht
      simp only [LExpr.opAnnots, List.mem_map] at hx
      obtain ⟨_, -, rfl⟩ := hx
      exact .inr (twin?_mem ht)
    · exact .inl hx
  | _ =>
    simp only [tot, LExpr.opAnnots, List.mem_append] at *
    grind

/-- `tot` keeps the types of the operator annotations. -/
private theorem opAnnots_tot_snd (e : Expression.Expr) :
    (LExpr.opAnnots (tot e)).map Prod.snd = (LExpr.opAnnots e).map Prod.snd := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> simp
  | _ => simp_all [tot]

/-- `tot` keeps the constants of an expression. -/
private theorem getConsts_tot (e : Expression.Expr) :
    LExpr.getConsts (tot e) = LExpr.getConsts e := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> simp
  | _ => simp_all [tot]

/-- No function of `F` under a name of `twinNames` is a constructor. -/
abbrev TwinsNotConstrs (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ n ∈ twinNames, ∀ f, F[n]? = some f → f.isConstr = Bool.false

/-- **`tot` keeps an expression typed by the type checker's rules**, over the context that types
    the twins, from a context with no constructor under a name of `twinNames`. -/
private theorem exprWellTyped_tot {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (hC : TwinsNotConstrs C.functions)
    (h : TypeSpec.ExprWellTyped C ts e mty) :
    TypeSpec.ExprWellTyped (twinCtx C) ts (tot e) mty := by
  obtain ⟨ht, ⟨hb, hbo⟩, ⟨hfv, hoi, hok, hct⟩⟩ := h
  refine ⟨HasTypeA_tot ht, ⟨fun t htm => hb t (binderAnnotations_tot e ▸ htm), fun o t ho => ?_⟩,
    ⟨fun x ann hx => hfv x ann (freeVars_tot e ▸ hx), fun o ty ho => ?_, fun o ho => ?_,
      fun c hc => ?_⟩⟩
  · obtain ⟨⟨o', t'⟩, hp, hpt⟩ := List.mem_map.1
      (opAnnots_tot_snd e ▸ List.mem_map_of_mem (f := Prod.snd) ho)
    obtain rfl : t' = t := hpt
    exact hbo o' t' hp
  · by_cases hn : o.name ∈ twinNames
    · refine ⟨univFn o.name, ["a"], .ftvar "a", ?_, univFn_type _, Subst.singleton "a" ty,
        (LMonoTy.subst_singleton_self "a" ty).symm⟩
      simp only [twinCtx]
      rw [twinsUniv_getElem?]
      simp only [hn, ↓reduceIte]
    · rcases opAnnots_tot e _ ho with ho | ho
      · simp only [twinCtx]
        rw [twinsUniv_getElem?]
        simp only [hn, ↓reduceIte]
        exact hoi o ty ho
      · exact absurd ho hn
  · by_cases hn : o.name ∈ twinNames
    · simp only [twinCtx]
      rw [twinsUniv_getElem?]
      simp [hn]
    · rcases getOps_tot e o ho with ho | ⟨_, ht⟩
      · simp only [twinCtx]
        rw [twinsUniv_getElem?]
        simp only [hn, ↓reduceIte]
        exact hok o ho
      · exact absurd (twin?_mem ht) hn
  · rw [getConsts_tot] at hc
    exact (LConst.ctorsIn_congr (twinsUniv_isGroundConstr hC) c).trans (hct c hc)

/-- The context that types the twins has no constructor under a name of `twinNames`. -/
theorem twinCtx_twinsNotConstrs (C : LContext CoreLParams) :
    ∀ n ∈ twinNames, ∀ f, (twinCtx C).functions[n]? = some f → f.isConstr = Bool.false :=
  fun n hn f hf => by
    simp only [twinCtx] at hf
    rw [twinsUniv_getElem?] at hf
    simp only [hn, ↓reduceIte, Option.some.injEq] at hf
    exact hf ▸ rfl

/-- The context that types the twins keeps the functions named in `loopCheckOpNames`, so it
    keeps that none of them is a constructor. -/
theorem twinCtx_loopCheckNotConstrs {C : LContext CoreLParams}
    (h : ∀ n ∈ loopCheckOpNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) :
    ∀ n ∈ loopCheckOpNames, ∀ f, (twinCtx C).functions[n]? = some f →
      f.isConstr = Bool.false := fun n hn f hf => h n hn f (by
  have hnt : n ∉ twinNames := by
    simp only [loopCheckOpNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  simp only [twinCtx] at hf
  rw [twinsUniv_getElem?] at hf
  simpa only [hnt, ↓reduceIte] using hf)

/-- Registering a type keeps the function table, so it commutes with `twinCtx`. -/
private theorem addKnownTypeWithError_twinCtx {C C' : LContext CoreLParams} {k : KnownType}
    {m : Strata.Message} (h : C.addKnownTypeWithError k m = .ok C') :
    (twinCtx C).addKnownTypeWithError k m = .ok (twinCtx C') := by
  unfold LContext.addKnownTypeWithError at h ⊢
  rcases hk : C.knownTypes.addWithError k m with _ | kt <;>
    simp only [hk, twinCtx, bind, Except.bind] at h ⊢
  · cases h
  · cases h
    rfl

/-- **A command's counterpart is typed by the type checker's rules** over the context that
    types the twins, where the command is. -/
private theorem cmdExtWellTyped_tot {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeSpec.TypeScopes} {c c' : Command} (hC : TwinsNotConstrs C.functions)
    (h : TypeSpec.CmdExtWellTyped C P ts c ts') (ht : CmdTot c c') :
    TypeSpec.CmdExtWellTyped (twinCtx C) P ts c' ts' := by
  cases ht <;> cases h <;> rename_i hc <;> cases hc <;> refine .cmd _ _ _ ?_
  · exact .assert _ _ _ _ _ (exprWellTyped_tot hC ‹_›) ‹_›
  · exact .check _ _ _ _ _ (exprWellTyped_tot hC ‹_›) ‹_›
  · exact .assume _ _ _ _ _ (exprWellTyped_tot hC ‹_›) ‹_›
  · exact .cover _ _ _ _ _ (exprWellTyped_tot hC ‹_›) ‹_›
  · rename_i h1 h2 h3 h4 h5 h6
    exact .init_det _ _ _ _ _ _ _ h2 (by simpa only [HasFvars.getFvars, getVars_tot] using h5) h3
      h1 (exprWellTyped_tot hC h4) h6
  · rename_i h1 h2 h3 h4
    exact .init_nondet _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›
  · rename_i h1 h2 h3
    exact .set_det _ _ _ _ _ _ h1 (exprWellTyped_tot hC h2) h3
  · rename_i h1 h2
    exact .set_nondet _ _ _ _ _ h1 h2

mutual
/-- **A statement's counterpart is typed by the type checker's rules** over the contexts that
    type the twins, where the statement is, from a context with no constructor under a name of
    `twinNames`. -/
theorem StmtTot.wellTypedSpec {P : Program} : ∀ {C : LContext CoreLParams}
    {ts ts' : TypeSpec.TypeScopes} {L : List String} {s : Statement},
    TwinsNotConstrs C.functions → TypeSpec.StatementWellTyped P C ts L s ts' →
      ∀ {s' : Statement}, StmtTot s s' →
      TypeSpec.StatementWellTyped P (twinCtx C) ts L s' ts'
  | _, _, _, _, _, hC, .cmd _ _ _ _ _ hc, _, .cmd ht =>
    .cmd _ _ _ _ _ (cmdExtWellTyped_tot hC hc ht)
  | _, _, _, _, _, hC, .block _ _ _ _ _ _ _ _ hl hb hq, _, .block ht =>
    .block _ _ _ _ _ _ _ _ hl (BlockTot.wellTypedSpec hC hb ht) hq
  | _, _, _, _, _, hC, .ite_det _ _ _ _ _ _ _ _ _ _ hc hb he hq, _, .iteDet _ ht he' =>
    .ite_det _ _ _ _ _ _ _ _ _ _ (exprWellTyped_tot hC hc) (BlockTot.wellTypedSpec hC hb ht)
      (BlockTot.wellTypedSpec hC he he') hq
  | _, _, _, _, _, hC, .ite_nondet _ _ _ _ _ _ _ _ _ hb he hq, _, .iteNondet ht he' =>
    .ite_nondet _ _ _ _ _ _ _ _ _ (BlockTot.wellTypedSpec hC hb ht)
      (BlockTot.wellTypedSpec hC he he') hq
  | _, _, _, _, _, hC, .loop _ _ _ _ _ _ _ _ _ _ hg hm hi hb hq, _, .loopDet _ ht =>
    .loop _ _ _ _ _ _ _ _ _ _
      (fun _ h => by
        cases h
        exact exprWellTyped_tot hC (hg _ rfl))
      (fun _ h => by
        obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.1 h
        exact exprWellTyped_tot hC (hm m hm'))
      (fun _ h => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact exprWellTyped_tot hC (hi p hp))
      (BlockTot.wellTypedSpec hC hb ht) hq
  | _, _, _, _, _, hC, .loop _ _ _ _ _ _ _ _ _ _ hg hm hi hb hq, _, .loopNondet ht =>
    .loop _ _ _ _ _ _ _ _ _ _ (fun _ h => nomatch h)
      (fun _ h => by
        obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.1 h
        exact exprWellTyped_tot hC (hm m hm'))
      (fun _ h => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact exprWellTyped_tot hC (hi p hp))
      (BlockTot.wellTypedSpec hC hb ht) hq
  | _, _, _, _, _, _, .exit _ _ _ _ _ _ hl hq, _, .exit => .exit _ _ _ _ _ _ hl hq

/-- `StmtTot.wellTypedSpec` for lists. -/
theorem BlockTot.wellTypedSpec {P : Program} : ∀ {C : LContext CoreLParams}
    {ts ts' : TypeSpec.TypeScopes} {L : List String} {ss : Statements},
    TwinsNotConstrs C.functions → TypeSpec.StatementsWellTyped P C ts L ss ts' →
      ∀ {ss' : Statements}, BlockTot ss ss' →
      TypeSpec.StatementsWellTyped P (twinCtx C) ts L ss' ts'
  | _, _, _, _, _, _, .nil _ _ _ _ hq, _, .nil => .nil _ _ _ _ hq
  | _, _, _, _, _, hC, .cons _ _ _ _ _ _ _ hs hss, _, .cons ht hts =>
    .cons _ _ _ _ _ _ _ (StmtTot.wellTypedSpec hC hs ht)
      (BlockTot.wellTypedSpec hC hss hts)
end

/-! ## What the bodies read and declare, after totalization -/

/-- Collecting nothing from every element collects nothing. -/
private theorem flatMap_nil {α β : Type} (l : List α) :
    l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

/-- The expressions a command and its counterpart read. -/
private theorem CmdTot.exprs {c c' : Command} (h : CmdTot c c') :
    cmdCollect (fun e : Expression.Expr => [e]) (fun _ : LMonoTy => ([] : List Expression.Expr))
      c' =
      (cmdCollect (fun e : Expression.Expr => [e])
        (fun _ : LMonoTy => ([] : List Expression.Expr)) c).map tot := by
  cases h <;> simp [cmdCollect, Statement.cmdExprs, Statement.cmdTyArgs, Cmd.readExprs, flatMap_nil,
    ExprOrNondet.toList]

mutual
/-- **A statement's counterpart has the statement's expressions, totalized, and its commands'
    counterparts.** -/
theorem StmtTot.collect : ∀ {s s' : Statement}, StmtTot s s' →
    stmtCollect (fun e : Expression.Expr => [e]) (fun _ : LMonoTy => ([] : List Expression.Expr))
      s' =
      (stmtCollect (fun e : Expression.Expr => [e])
        (fun _ : LMonoTy => ([] : List Expression.Expr)) s).map tot ∧
      ∀ c' ∈ stmtCmds s', ∃ c ∈ stmtCmds s, CmdTot c c'
  | _, _, .cmd h => by
    refine ⟨by simp [stmtCollect, stmtOwnCollect, h.exprs], fun c' hc => ?_⟩
    simp only [stmtCmds, List.mem_singleton] at hc ⊢
    exact ⟨_, rfl, hc ▸ h⟩
  | _, _, .block h => by
    obtain ⟨h1, h2⟩ := BlockTot.collect h
    exact ⟨by simp [stmtCollect, stmtOwnCollect, h1], fun c' hc => h2 c' hc⟩
  | _, _, .iteDet _ ht he => by
    obtain ⟨t1, t2⟩ := BlockTot.collect ht
    obtain ⟨e1, e2⟩ := BlockTot.collect he
    refine ⟨by simp [stmtCollect, stmtOwnCollect, t1, e1, ExprOrNondet.toList], fun c' hc => ?_⟩
    simp only [stmtCmds, List.mem_append] at hc ⊢
    rcases hc with hc | hc
    · exact (t2 c' hc).imp fun _ h => ⟨.inl h.1, h.2⟩
    · exact (e2 c' hc).imp fun _ h => ⟨.inr h.1, h.2⟩
  | _, _, .iteNondet ht he => by
    obtain ⟨t1, t2⟩ := BlockTot.collect ht
    obtain ⟨e1, e2⟩ := BlockTot.collect he
    refine ⟨by simp [stmtCollect, stmtOwnCollect, t1, e1, ExprOrNondet.toList], fun c' hc => ?_⟩
    simp only [stmtCmds, List.mem_append] at hc ⊢
    rcases hc with hc | hc
    · exact (t2 c' hc).imp fun _ h => ⟨.inl h.1, h.2⟩
    · exact (e2 c' hc).imp fun _ h => ⟨.inr h.1, h.2⟩
  | _, _, @StmtTot.loopDet _ m _ _ _ _ _ h => by
    obtain ⟨h1, h2⟩ := BlockTot.collect h
    refine ⟨?_, fun c' hc => h2 c' hc⟩
    cases m <;> simp [stmtCollect, stmtOwnCollect, h1, Statement.loopExprs, ExprOrNondet.toList,
      Function.comp_def]
  | _, _, @StmtTot.loopNondet m _ _ _ _ h => by
    obtain ⟨h1, h2⟩ := BlockTot.collect h
    refine ⟨?_, fun c' hc => h2 c' hc⟩
    cases m <;> simp [stmtCollect, stmtOwnCollect, h1, Statement.loopExprs, ExprOrNondet.toList,
      Function.comp_def]
  | _, _, .exit => ⟨rfl, fun _ h => nomatch h⟩

/-- `StmtTot.collect` for lists. -/
theorem BlockTot.collect : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    stmtsCollect (fun e : Expression.Expr => [e]) (fun _ : LMonoTy => ([] : List Expression.Expr))
        ss' =
      (stmtsCollect (fun e : Expression.Expr => [e])
        (fun _ : LMonoTy => ([] : List Expression.Expr)) ss).map tot ∧
      ∀ c' ∈ stmtsCmds ss', ∃ c ∈ stmtsCmds ss, CmdTot c c'
  | _, _, .nil => ⟨rfl, fun _ h => nomatch h⟩
  | _, _, .cons hs hr => by
    obtain ⟨s1, s2⟩ := StmtTot.collect hs
    obtain ⟨r1, r2⟩ := BlockTot.collect hr
    refine ⟨by simp [stmtsCollect, s1, r1], fun c' hc => ?_⟩
    simp only [stmtsCmds, List.mem_append] at hc ⊢
    rcases hc with hc | hc
    · exact (s2 c' hc).imp fun _ h => ⟨.inl h.1, h.2⟩
    · exact (r2 c' hc).imp fun _ h => ⟨.inr h.1, h.2⟩
end

/-- `tot` keeps what an expression mentions. -/
theorem exprOk_tot {X : Expression.Ident → Prop} {A : String → Prop} {e : Expression.Expr}
    (h : ExprOk X A e) : ExprOk X A (tot e) :=
  ⟨freeVars_tot e ▸ h.1, by simpa only [annotTyVars, exprAnnotTys_tot] using h.2⟩

/-- **A body's counterpart reads only what the body reads.** -/
theorem stmtsOk_tot {X : Expression.Ident → Prop} {A : String → Prop} {ss ss' : Statements}
    (h : StmtsOk X A ss) (hr : BlockTot ss ss') : StmtsOk X A ss' := by
  obtain ⟨h1, h2⟩ := BlockTot.collect hr
  refine ⟨fun e he => ?_, fun c' hc x e md hce => ?_⟩
  · rw [h1] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact exprOk_tot (h.1 e₀ he₀)
  · obtain ⟨c, hc₀, hct⟩ := h2 c' hc
    subst hce
    cases hct <;> exact h.2 _ hc₀ x _ md rfl

mutual
/-- A statement's counterpart declares at the statement's types. -/
theorem StmtTot.allDeclTys {P : LTy → Prop} : ∀ {s s' : Statement}, StmtTot s s' →
    Statement.AllDeclTys P s → Statement.AllDeclTys P s'
  | _, _, .cmd hc, h => by cases hc <;> exact h
  | _, _, .block hb, h => BlockTot.allDeclTys hb h
  | _, _, .iteDet _ ht he, h => ⟨BlockTot.allDeclTys ht h.1, BlockTot.allDeclTys he h.2⟩
  | _, _, .iteNondet ht he, h => ⟨BlockTot.allDeclTys ht h.1, BlockTot.allDeclTys he h.2⟩
  | _, _, .loopDet _ hb, h => BlockTot.allDeclTys hb h
  | _, _, .loopNondet hb, h => BlockTot.allDeclTys hb h
  | _, _, .exit, h => h

/-- `StmtTot.allDeclTys` for lists. -/
theorem BlockTot.allDeclTys {P : LTy → Prop} : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    Statements.AllDeclTys P ss → Statements.AllDeclTys P ss'
  | _, _, .nil, h => h
  | _, _, .cons hs hr, h => ⟨StmtTot.allDeclTys hs h.1, BlockTot.allDeclTys hr h.2⟩
end

/-- **Totalization keeps the polymorphic bodies typed by the type checker's rules**
    (`PolyBodiesTypeSpec`), on a program whose procedure bodies are related to their
    totalizations (`TotReady`). -/
private theorem polyBodiesTypeSpec_tot {s : Transform.CoreTransformState} {p : Program}
    (hR : TotReady s p) (h : PolyBodiesTypeSpec p) :
    PolyBodiesTypeSpec { p with decls := p.decls.map totDecl } := by
  refine ⟨fun q' md hm hta ss' o hb' => ?_, fun q' md hm hta ss' o hb' => ?_,
    fun q' md hm hta => ?_⟩
  · obtain ⟨q, ss, hmem, hpt, hb, hr⟩ := body_tot hR hm hb'
    obtain ⟨⟨P, C, ts, ts', hw, hf, hK, hC, hL⟩, hok, hann⟩ :=
      h.typed q md hmem (hpt.header ▸ hta) ss o hb
    rw [paramTys_procTot hpt]
    refine ⟨⟨P, twinCtx C, ts, ts', BlockTot.wellTypedSpec hC hw hr, hf, hK,
      twinCtx_twinsNotConstrs C, twinCtx_loopCheckNotConstrs hL⟩, ?_,
      (BlockTot.struct hr).2.2.2.2.2.2.2 _ hann⟩
    rw [(BlockTot.struct hr).1 false]
    exact stmtsOk_tot hok hr
  · obtain ⟨q, ss, hmem, hpt, hb, hr⟩ := body_tot hR hm hb'
    rw [hpt.header]
    exact BlockTot.allDeclTys hr (h.declTys q md hmem (hpt.header ▸ hta) ss o hb)
  · obtain ⟨q, hmem, rfl⟩ := proc_mem_tot hm
    have hpt := procTot_of_mem hR hmem
    obtain ⟨h1, h2⟩ := h.mono q md hmem (totProc_header q ▸ hta)
    refine ⟨hpt.initTypesMono ▸ h1, fun ss' o hb' => ?_⟩
    rcases hpt.body with ⟨ss, ss'', o', hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
    · rw [hb''] at hb'
      cases hb'
      exact BlockTot.allDeclTys hr (h2 ss _ hb)
    · rw [hb''] at hb'
      cases hb'

end Core.SeqTotalize

namespace Core.Specification.Analysis.WPPipeline

open Core.SeqTotalize

/-- **Totalization keeps what `genOpaqueTypeParams` reads of the polymorphic procedures**
    (`SeqTotalizePolyReadyPreserved`). -/
theorem seqTotalize_polyReady : SeqTotalizePolyReadyPreserved := fun _ _ _ hinv =>
  ⟨polyBodiesTypeSpec_tot (totReady_of_inv hinv) hinv.2.2.2.2.2.2.2.2.2.2.1.typeSpec,
    simplifyReady_tot hinv⟩

end Core.Specification.Analysis.WPPipeline
