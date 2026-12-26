/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingFns
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingDatatypes
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingDeclFns
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingBuiltins
import all Strata.Transform.Simplify
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.Simplify.Expr
import all Strata.Languages.Core.Program
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.FactoryEvalSoundWF
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.ProgramFactProps
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LExprTypeEnvProps

/-! # Simplify keeps the program well typed over the state

From `Inv .specialized`, a run of Simplify ends in a program well typed over the state it ends
in (`simplify_typedOverState`). The phase leaves the state as it is and rewrites the procedures
and lemmas of the program from the context of Simplify's program factory, so
`ProgramWellTyped.of_simplify` applies once every context a declaration of the program is typed
in is `CtxOK` for that context (`CtxOK.of_fns`). That holds as each such context registers
`arrow`, `bool` and its datatypes, and its functions are `FnOK` in it (`DeclsFnsOK`): the
functions of the state's factory are (`stateFn_fnOK`), and so are those each declaration adds
(`fnOK_addMutualBlock`, `fnOK_of_funcWellTyped`). The program factory finds every name where
the runtime factory of the program does (`programFactory_getElem?_eq`), so the contract
clauses and lemmas are operator-consistent over it.

Key theorems: `DeclsFnsOK.of_declsWellTyped`, `programFactory_getElem?_eq`,
`simplify_typedOverState`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify Core.SeqTotalize Core.Specification.Analysis
  Core.Specification.Analysis.WPPipeline

/-! ## Factories that find every name alike -/

/-- Factories that find every name alike annotate operators alike. -/
private theorem opsConsistent_of_getElem?_eq {F G : Lambda.Factory CoreLParams}
    (h : ∀ n : String, G[n]? = F[n]?) : ∀ {e : Expression.Expr}, OpsConsistent F e →
      OpsConsistent G e := by
  have hc : ∀ n as s, F.isGroundConstr n as s = true → G.isGroundConstr n as s = true :=
    fun n as s => by unfold Lambda.FactoryG.isGroundConstr; rw [h]; exact id
  intro e
  induction e with
  | const m c => exact LConst.ctorsIn_mono hc c
  | op m o ty => unfold OpsConsistent; rw [h]; exact id
  | app _ f a ihf iha => exact fun ⟨h1, h2⟩ => ⟨ihf h1, iha h2⟩
  | abs _ _ _ b ih => exact ih
  | quant _ _ _ _ tr b ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | ite _ c t f ih1 ih2 ih3 => exact fun ⟨h1, h2, h3⟩ => ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | eq _ a b ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | _ => exact id

/-- **The runtime factory of declarations finds a name in its start factory, then at the first
    function the declarations contribute under it.** -/
private theorem runtimeFactoryOf_getElem?_eq (n : String) :
    ∀ (ds : List Decl) (F : Lambda.Factory CoreLParams),
      (runtimeFactoryOf F ds)[n]? = (F[n]?).or ((ds.flatMap declFns).find? (·.name.name == n))
  | [], F => by simp [runtimeFactoryOf]
  | d :: ds, F => by
    change (runtimeFactoryOf (d.addToRuntimeFactory F) ds)[n]? = _
    rw [runtimeFactoryOf_getElem?_eq n ds, Decl.addToRuntimeFactory_eq,
      Lambda.FactoryG.getElem?_foldl_pushIfNew, List.flatMap_cons, List.find?_append, Option.or_assoc]

/-- **Simplify's program factory finds every name where the runtime factory of the program
    does**, for a program well typed from a context whose functions are the state's factory. -/
theorem programFactory_getElem?_eq {C0 : LContext CoreLParams}
    {s t₁ : Transform.CoreTransformState} {p : Program} {F : Lambda.Factory CoreLParams}
    (hrun : (Core.Simplify.programFactory p).run s = (.ok F, t₁))
    (hW : ProgramWellTyped { C0 with functions := s.factory } [] p) (n : String) :
    F[n]? = (runtimeFactoryOf s.factory p.decls)[n]? := by
  obtain ⟨hnd, Cf, hds⟩ := hW
  have hCf : Cf.functions[n]? = (runtimeFactoryOf s.factory p.decls)[n]? := by
    rw [hds.getElem?_functions, runtimeFactoryOf_getElem?_eq]
  rw [← hCf]
  rcases hf : Cf.functions[n]? with _ | f
  · rw [hds.getElem?_functions] at hf
    change (s.factory[n]?).or _ = none at hf
    rw [Option.or_eq_none_iff] at hf
    obtain ⟨hs, hd⟩ := hf
    rw [List.find?_eq_none] at hd
    have hrun' := hrun
    rw [programFactory_run] at hrun'
    rcases hH : p.decls.foldlM dtAdd s.factory with _ | H <;> rw [hH] at hrun'
    · cases hrun'
    cases Except.ok.inj (congrArg Prod.fst hrun')
    rw [pfFinal_getElem?, foldlM_dtAdd_getElem? n _ hH, hs, Option.none_or,
      List.find?_eq_none.2 fun g hg => ?_, Option.map_none, Option.none_or,
      List.find?_eq_none.2 fun g hg => ?_]
    · obtain ⟨d, hd', hg⟩ := List.mem_flatMap.1 hg
      exact hd g (List.mem_flatMap.2 ⟨d, hd', (mem_declFns_iff d g).2 (.inr (by
        simpa [declaredOf] using hg))⟩)
    · obtain ⟨d, hd', hg⟩ := List.mem_flatMap.1 hg
      exact hd g (List.mem_flatMap.2 ⟨d, hd', (mem_declFns_iff d g).2 (.inl hg)⟩)
  · exact programFactory_getElem?_of_functions hrun ⟨hnd, Cf, hds⟩ (List.append_nil _) hds hf

/-! ## The contexts of a well-typed program -/

/-- **What a context a declaration of the program is typed in gives Simplify**: it registers
    `arrow`, `bool` and its datatypes, and each of its functions is `FnOK` in it. -/
structure DeclsFnsOK (C : LContext CoreLParams) : Prop where
  arrow : C.knownTypes["arrow"]? = some 2
  bool : C.knownTypes["bool"]? = some 0
  dts : C.DatatypesKnown
  fns : ∀ (n : String) f, C.functions[n]? = some f → FnOK C f

/-- A context extending the factory of `C` by `L` has only `FnOK` functions when those of `C`
    and of `L` are. -/
private theorem fnOK_of_extendedBy {C C' : LContext CoreLParams} {L : List (LFunc CoreLParams)}
    (hE : FactoryExtendedBy (fun f g => g = f) C C' L)
    (hold : ∀ (n : String) f, C.functions[n]? = some f → FnOK C' f)
    (hnew : ∀ g ∈ L, FnOK C' g) : ∀ (n : String) f, C'.functions[n]? = some f → FnOK C' f := by
  intro n f hf
  rcases hE.no_other n (Lambda.FactoryG.getElem?_some_implies_mem hf) with h | h
  · obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (Lambda.FactoryG.mem_iff_getElem?_ne_none.1 h)
    exact Option.some.inj ((hE.preserves_old n g hg).symm.trans hf) ▸ hold n g hg
  · obtain ⟨g, hgL, rfl⟩ := List.mem_map.1 h
    obtain ⟨_, hg', hgg⟩ := hE.contains_new g hgL
    rw [hgg] at hg'
    exact Option.some.inj (hg'.symm.trans hf) ▸ hnew g hgL

/-- **A declaration typed at no variable in scope keeps `DeclsFnsOK`** when the functions it
    declares are no constructors and have bodies with ground annotations. -/
private theorem DeclsFnsOK.of_declWellTyped {P : Program} {C C' : LContext CoreLParams} {d : Decl}
    (h : DeclWellTyped P C [] d C') (hC : DeclsFnsOK C)
    (hg : ∀ f ∈ d.funcs, ∀ b, f.body = some b → annotTyVars b = [])
    (hnc : ∀ f ∈ d.funcs, f.isConstr = false) : DeclsFnsOK C' := by
  have hext := h.contextExtends
  have hsub := CtxSub.of_contextExtends hext
  have hold : ∀ (n : String) f, C.functions[n]? = some f → FnOK C' f :=
    fun n f hf => (hC.fns n f hf).mono hsub
  have ha := hext.knownTypes _ _ hC.arrow
  have hb := hext.knownTypes _ _ hC.bool
  cases h with
  | type_con _ _ tc md hadd =>
    exact ⟨ha, hb, hC.dts.of_extends (addKnownTypeWithError_datatypes_eq _ _ _ _ hadd)
      hext.knownTypes, fun n f hf => hold n f
        (by rwa [addKnownTypeWithError_functions_eq _ _ _ _ hadd] at hf)⟩
  | type_data _ _ block md hadd =>
    exact ⟨ha, hb, datatypesKnown_addMutualBlock hadd hC.dts,
      fnOK_addMutualBlock hadd hC.arrow hC.bool hC.dts hC.fns⟩
  | func _ _ func md _ _ hft hfe =>
    refine ⟨ha, hb, hC.dts.of_extends hfe.datatypes_eq hext.knownTypes,
      fnOK_of_extendedBy hfe hold fun g hgm => ?_⟩
    obtain rfl := List.mem_singleton.1 hgm
    exact (fnOK_of_funcWellTyped hft (hg func List.mem_cons_self)).mono hsub
  | recFuncBlock _ Cstub _ funcs md stubs fullFuncs _ _ _ hst hfull hs hf hwt _ =>
    refine ⟨ha, hb, hC.dts.of_extends hf.datatypes_eq hext.knownTypes,
      fnOK_of_extendedBy hf hold fun g hgm => ?_⟩
    subst hfull
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.1 hgm
    exact (fnOK_of_funcWellTyped (hwt f hfm) (hg f hfm)).mono (ctxSub_recStubs hst hs hf hnc)
  | _ => exact hC

/-- **Every context a declaration list typed at no variable in scope is typed in keeps
    `DeclsFnsOK`** when the functions it declares are no constructors and have bodies with
    ground annotations. -/
theorem DeclsFnsOK.of_declsWellTyped {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C') (hts : ts = [])
    (hC : DeclsFnsOK C)
    (hg : ∀ d ∈ ds, ∀ f ∈ d.funcs, ∀ b, f.body = some b → annotTyVars b = [])
    (hnc : ∀ d ∈ ds, ∀ f ∈ d.funcs, f.isConstr = false) : DeclsFnsOK C' := by
  induction h with
  | nil => exact hC
  | cons C C₁ C₂ ts d ds hd _ ih =>
    subst hts
    exact ih rfl (hC.of_declWellTyped hd (hg d List.mem_cons_self) (hnc d List.mem_cons_self))
      (fun d' hd' => hg d' (List.mem_cons_of_mem _ hd'))
      (fun d' hd' => hnc d' (List.mem_cons_of_mem _ hd'))

/-! ## The phase -/

/-- **Simplify keeps the program well typed over the state** from `Inv .specialized`. -/
theorem simplify_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .specialized s p) (hr : simplifyPhase.Runs s p s' p') :
    TypedOverState s' p' := by
  obtain ⟨hBM, ⟨-, hSB, -, -⟩, -, -, hPF, hSR, hcfg, hnc, hnl, ⟨hpp, hltv, hftv, -⟩, hCS, -,
    ⟨C, hK, hO, hD, hW⟩, hF⟩ := hi
  obtain ⟨b, h⟩ := hr
  have h' : (Core.Simplify.runSimplify p).run.run s = (.ok (b, p'), s') := h
  unfold Core.Simplify.runSimplify Core.Simplify.baseCtx at h'
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.run, StateT.bind, pure,
    ExceptT.pure] at h'
  rcases hpf : Core.Simplify.programFactory p s with ⟨_ | F, s1⟩ <;> rw [hpf] at h'
  · cases h'
  simp only [ExceptT.bindCont, StateT.pure] at h'
  obtain ⟨⟨-, rfl⟩, rfl⟩ := h'
  obtain rfl : s = s' := congrArg Prod.snd ((programFactory_run p s).symm.trans hpf)
  have hrun : (Core.Simplify.programFactory p).run s = (.ok F, s) := hpf
  have hops : ∀ e, OpsConsistent (runtimeFactoryOf s.factory p.decls) e →
      OpsConsistent (Ctx.ofFactory F (lambdaCarriers p)).foldFactory e := fun e he =>
    (opsConsistent_withoutInline _ F e).2
      (opsConsistent_of_getElem?_eq (programFactory_getElem?_eq hrun hW) he)
  have hC0 : DeclsFnsOK { C with functions := s.factory } :=
    ⟨hK _ _ Core.knownTypes_arrow, hK _ _ Core.knownTypes_bool, hD,
      fun _ _ hf => stateFn_fnOK hSB _ hf⟩
  refine ⟨⟨C, hK, hO, hD, ProgramWellTyped.of_simplify hW
    (fun pre rest C' hsplit hpre => CtxOK.of_fns (hSR F s hrun).1
      (fun _ _ hf => programFactory_getElem?_of_functions hrun hW hsplit hpre hf)
      (DeclsFnsOK.of_declsWellTyped hpre rfl hC0
        (fun d hd f hf b hb => hftv d (hsplit ▸ List.mem_append_left _ hd) f hf b
          (by simp [LFuncG.exprs, Strata.DL.Util.Func.exprs, LFuncDefined.toLFunc, hb]))
        fun d hd f hf => (hPF d (hsplit ▸ List.mem_append_left _ hd) f hf).2.1).fns)
    (fun q md hq => ⟨?_, ?_, fun c hc => hops _ (hCS.contractOpsAnnotated q md hq c.expr ?_),
      fun ss opq hb => ⟨(hSR F s hrun).2 q md ss opq hq hb, Program.allStatements_of_proc hnl hq hb,
        ProgramFact.noCalls_of_program hnc hq hb⟩⟩)
    (fun l md hl => ⟨hops _ (hBM.lemmaOpsAnnotated l md hl), hltv l md hl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun d h1 h2 => ?_⟩, hF⟩
  · simp only [ProgramFact.holds, Program.noPolymorphicProcedures, List.all_eq_true] at hpp
    simpa using hpp _ hq
  · intro g o hb
    simp only [ProgramFact.holds, Program.allStructured, List.all_eq_true] at hcfg
    have := hcfg _ hq
    simp [Decl.isStructuredOrNonProc, hb, Imperative.Body.isCfg, Except.isOk,
      Except.toBool] at this
  · simp only [List.mem_append, List.mem_map] at hc ⊢
    rcases hc with hc | hc
    · exact .inl ⟨c, hc, rfl⟩
    · exact .inr ⟨c, hc, rfl⟩
  · cases d with
    | proc q md => exact absurd rfl (h1 q md)
    | lemma l md => exact absurd rfl (h2 l md)
    | _ => rfl

end Core.SimplifyTyping

end
