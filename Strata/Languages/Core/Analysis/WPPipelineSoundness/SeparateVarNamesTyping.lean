/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases
public import Strata.Transform.SeparateVarNames
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyping
import Strata.Languages.Core.ShadowingBindersProps
import all Strata.Languages.Core.ShadowingBinders
import all Strata.Transform.SeparateVarNames
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.PipelinePhase
import all Strata.DL.Imperative.Procedure
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Expressions
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps
import Strata.Languages.Core.ProgramFactProps
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Util.ListMapProps
import Strata.Languages.Core.ProcedureProps
import all Strata.Util.ListMap

/-! # `separateVarNames` keeps programs well typed

`separateVarNames` renames each variable named like a function apart, consistently throughout
its declaration, by `ShadowingBinders.freshRenaming`, which picks distinct new names apart from
the names of the declaration (`ShadowingBinders.freshRenaming_targets`). The renaming is then
injective on the names the declaration mentions, so it keeps the declaration well typed, in a
context whose functions have the formals of the renamed functions: such a context has functions
of the same type signatures (`VSigCtx`). An expression renamed so stays typed in scopes that
declare each renamed variable as the original scopes declare it (`ExprWellTyped.renameFvars`),
and so do commands, statements, procedures without parameters, calls or control-flow graph
bodies, and functions (`StatementsWellTyped.renameFvars`, `ProcWellTyped.renameFvars`,
`FuncWellTyped.renameFvars`), declarations and programs (`DeclWellTyped.renameDecl`,
`programWellTyped_renameDecl`). A procedure typed closed over some variables (`closeProcs`)
stays typed closed over the renamed variables among those it mentions
(`programWellTyped_renameDecl_closed`). The program, with each procedure closed over some
variables, stays typed over the state's factory, which the phase leaves as it is:
`separateVarNames_typedOverState`.

Key definitions: `TypeSpec.VSigCtx`.
Key theorems: `TypeSpec.ExprWellTyped.renameFvars`, `TypeSpec.StatementsWellTyped.renameFvars`,
`TypeSpec.ProcWellTyped.renameFvars`, `TypeSpec.FuncWellTyped.renameFvars`,
`TypeSpec.DeclWellTyped.renameDecl`, `TypeSpec.programWellTyped_renameDecl`,
`programWellTyped_renameDecl_closed`, `separateVarNames_typedOverState`. -/

public section

namespace Core.TypeSpec

open Lambda Imperative ShadowingBinders

/-! ## Expressions -/

/-- `Expression.mapFvarNames` is `LExpr.mapFvarNames`. -/
private theorem Expression.mapFvarNames_eq (g : CoreIdent → CoreIdent) (e : Expression.Expr) :
    Expression.mapFvarNames g e = LExpr.mapFvarNames g e := by
  induction e <;> simp_all [Expression.mapFvarNames]

section MapFvarNames

variable (g : CoreIdent → CoreIdent) (e : Expression.Expr)

/-- Renaming free variables keeps the binder annotations. -/
private theorem binderAnnotations_mapFvarNames :
    LExpr.binderAnnotations (Expression.mapFvarNames g e) = LExpr.binderAnnotations e := by
  rw [Expression.mapFvarNames_eq]
  induction e <;> simp_all

/-- Renaming free variables keeps the operator annotations. -/
private theorem opAnnots_mapFvarNames :
    LExpr.opAnnots (Expression.mapFvarNames g e) = LExpr.opAnnots e := by
  rw [Expression.mapFvarNames_eq]
  induction e <;> simp_all

/-- Renaming free variables keeps the operators. -/
private theorem getOps_mapFvarNames :
    LExpr.getOps (Expression.mapFvarNames g e) = LExpr.getOps e := by
  rw [Expression.mapFvarNames_eq]
  induction e <;> simp_all

/-- Renaming free variables keeps the constants. -/
private theorem getConsts_mapFvarNames :
    LExpr.getConsts (Expression.mapFvarNames g e) = LExpr.getConsts e := by
  rw [Expression.mapFvarNames_eq]
  induction e <;> simp_all

/-- Renaming free variables keeps the annotation type variables. -/
private theorem annotTyVars_mapFvarNames :
    annotTyVars (Expression.mapFvarNames g e) = annotTyVars e := by
  rw [Expression.mapFvarNames_eq]
  unfold annotTyVars
  congr 1
  induction e <;> simp_all

/-- The free variables of a renamed expression are the renamed ones. -/
private theorem getFvars_mapFvarNames :
    HasFvars.getFvars (P := Expression) (Expression.mapFvarNames g e) =
      (HasFvars.getFvars (P := Expression) e).map g := by
  rw [show HasFvars.getFvars (P := Expression) = LExpr.LExpr.getVars from rfl,
    getVars_eq_freeVars_idents, getVars_eq_freeVars_idents,
    Expression.mapFvarNames_eq, LExpr.freeVars_mapFvarNames (T := CoreLParams), List.map_map,
    List.map_map]
  rfl

end MapFvarNames

/-! ## Contexts with functions of the same type signatures -/

/-- The parts of a function that typing reads: its name, type parameters, formal types, output
    type, constructor flag and whether its formals are distinct. -/
@[expose] def vsig (f : LFunc CoreLParams) :
    CoreLParams.Identifier × List TyIdentifier × List LMonoTy × LMonoTy × Bool × Bool :=
  (f.name, f.typeArgs, f.inputs.values, f.output, f.isConstr, decide f.inputs.keys.Nodup)

/-- A function with the parts of one with a type scheme that typing reads has that type
    scheme. -/
private theorem type_ok_of_vsig {f g : LFunc CoreLParams} (h : vsig g = vsig f) {ty : LTy}
    (hf : f.type = .ok ty) : g.type = .ok ty := by
  simp only [vsig, Prod.mk.injEq] at h
  obtain ⟨-, h2, h3, h4, -, h6⟩ := h
  simp only [LFuncG.type, LFuncDefined.type, h2, h3, h4, h6] at hf ⊢
  revert hf
  split <;> (try split) <;> simp_all [bind, Except.bind]

/-- **`F` has the functions of `C` up to their formals' names and their definitions**: the same
    names with the same parts that typing reads (`vsig`). -/
@[expose] def VSigCtx (C : LContext CoreLParams) (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ n : String, (C.functions[n]?).map vsig = (F[n]?).map vsig

/-- `F` finds a function with the type signature of each function of `C`. -/
private theorem VSigCtx.get {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    (hR : VSigCtx C F) {n : String} {f : LFunc CoreLParams} (hf : C.functions[n]? = some f) :
    ∃ g, F[n]? = some g ∧ vsig g = vsig f := by
  have h := hR n
  rw [hf] at h
  cases hg : F[n]? with
  | none => rw [hg] at h; cases h
  | some g => rw [hg] at h; exact ⟨g, rfl, (Option.some.inj h).symm⟩

/-- `C` and `F` have the same constructors. -/
private theorem VSigCtx.groundConstr {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    (hR : VSigCtx C F) (n : String) (as : List LSort) (s : LSort) :
    C.functions.isGroundConstr n as s = F.isGroundConstr n as s :=
  Lambda.FactoryG.isGroundConstr_congr (fun n => by
    have h := congrArg (Option.map fun x => (x.2.2.2.2.1, x.2.2.2.1, x.2.2.1)) (hR n)
    simpa only [Option.map_map, Function.comp_def, vsig] using h) n as s

/-- `F` holds the names `C` holds. -/
private theorem VSigCtx.mem_iff {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    (hR : VSigCtx C F) (n : String) : n ∈ C.functions ↔ n ∈ F := by
  have h := congrArg Option.isSome (hR n)
  simp only [Option.isSome_map] at h
  rw [Lambda.FactoryG.mem_iff_getElem?_isSome, Lambda.FactoryG.mem_iff_getElem?_isSome, h]

/-- **Registering a type keeps the relation**, with the same functions. -/
private theorem VSigCtx.addKnownTypeWithError {C C' : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} {k : KnownType} {m : Strata.Message} (hR : VSigCtx C F)
    (h : C.addKnownTypeWithError k m = .ok C') :
    ({ C with functions := F } : LContext CoreLParams).addKnownTypeWithError k m =
      .ok { C' with functions := F } ∧ VSigCtx C' F := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at h ⊢
  cases hk : C.knownTypes.addWithError k m with
  | error => rw [hk] at h; cases h
  | ok ks =>
    rw [hk] at h
    cases h
    exact ⟨rfl, hR⟩

/-- **Adding a datatype block keeps the relation**: it succeeds from `F` too, adding the same
    generated functions. -/
private theorem VSigCtx.addMutualBlock {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {block : MutualDatatype Unit} (hR : VSigCtx C F) (h : C.addMutualBlock block = .ok C') :
    ∃ F', ({ C with functions := F } : LContext CoreLParams).addMutualBlock block =
      .ok { C' with functions := F' } ∧ VSigCtx C' F' := by
  obtain ⟨hfresh, ds, fgen, fs, ks, hds, hfgen, hfs, hks, rfl⟩ :=
    LContext.addMutualBlock_ok_eq C C' block h
  have hfr := Lambda.FactoryG.addFactory_fresh hfs
  obtain ⟨fs', hfs'⟩ := Lambda.FactoryG.addFactory_ok (F := F) (G := fgen) fun g hg hmem =>
    hfr g hg ((hR.mem_iff _).2 hmem)
  refine ⟨fs', ?_, fun n => ?_⟩
  · simp only [LContext.addMutualBlock, bind, Except.bind, hds, hfgen, hfs', hks]
    rw [List.forIn_ok_of_yield]
    intro d hd
    have hnot : KnownTypes.containsName C.knownTypes d.name = false := by
      cases hc : KnownTypes.containsName C.knownTypes d.name with
      | false => rfl
      | true => exact absurd hc (hfresh d hd)
    simp only [hnot, Bool.false_eq_true, reduceIte]
    rfl
  · show (fs[n]?).map vsig = (fs'[n]?).map vsig
    rw [Lambda.FactoryG.getElem?_addFactory hfs, Lambda.FactoryG.getElem?_addFactory hfs']
    have hs := hR n
    cases hc : C.functions[n]? <;> cases hf : F[n]? <;> simp_all

/-- **Adding functions keeps the relation**: when `C'` adds functions `L`, none of whose names `C`
    holds, to `C` as they are, adding their images by a map `φ` that keeps their type signatures
    to `F` relates `C'` to the result. -/
private theorem VSigCtx.extend {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {L : List (LFunc CoreLParams)} {φ : LFunc CoreLParams → LFunc CoreLParams}
    (hR : VSigCtx C F) (hφ : ∀ f, vsig (φ f) = vsig f)
    (hfresh : ∀ f ∈ L, f.name.name ∉ C.functions)
    (h : FactoryExtendedBy (fun f g => g = f) C C' L) :
    ∃ F', FactoryExtendedBy (fun f g => g = f) { C with functions := F }
      { C' with functions := F' } (L.map φ) ∧ VSigCtx C' F' := by
  have hφn : ∀ f, (φ f).name.name = f.name.name := fun f => by
    have := congrArg Prod.fst (hφ f)
    simp only [vsig] at this
    rw [this]
  have hnone : ∀ n, n ∉ C.functions → F[n]? = none := fun n hn =>
    Lambda.FactoryG.getElem?_eq_none_of_not_mem fun hF => hn ((hR.mem_iff n).2 hF)
  obtain ⟨F', hF'⟩ := Lambda.FactoryG.addFactory_ok (F := F) (G := Lambda.FactoryG.ofArray (L.map φ).toArray)
    fun g hg hmem => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (Array.mem_toList_iff.2 (Lambda.FactoryG.ofArray_mem hg))
      have hn := hfresh f hf
      rw [hφn] at hmem
      exact absurd (hnone _ hn) ((Lambda.FactoryG.mem_iff_getElem?_ne_none).1 hmem)
  have hget : ∀ n, F'[n]? = (F[n]?).or ((L.map φ).find? (fun f => f.name.name == n)) := fun n => by
    rw [Lambda.FactoryG.getElem?_addFactory hF', Lambda.FactoryG.getElem?_ofArray, List.toList_toArray]
  have hnew : ∀ n, n ∉ C.functions → F'[n]? = (C'.functions[n]?).map φ := fun n hn => by
    rw [hget, hnone n hn, SeqTotalize.find?_map_of_extended hφn h hn]
    rfl
  have hold : ∀ {n : String} {g : LFunc CoreLParams}, F[n]? = some g → F'[n]? = some g :=
    fun hg => by rw [hget, hg]; rfl
  refine ⟨F', ⟨h.knownTypes_eq, h.datatypes_eq, h.idents_eq, h.rigidTypeVars_eq,
    fun nm g hg => hold hg, fun f' hf' => ?_, fun nm hnm => ?_⟩, fun n => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    obtain ⟨g, hg, rfl⟩ := h.contains_new f hf
    refine ⟨φ g, ?_, rfl⟩
    rw [hφn, hnew _ (hfresh g hf), hg]
    rfl
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).1 hnm)
    rw [hget] at hg
    cases hf : F[nm]? with
    | some _ => exact .inl ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).2 (by simp [hf]))
    | none =>
      rw [hf] at hg
      have hx := List.find?_some hg
      simp only [beq_iff_eq] at hx
      exact .inr (List.mem_map.2 ⟨g, List.mem_of_find?_eq_some hg, hx⟩)
  · by_cases hn : n ∈ C.functions
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).1 hn)
      obtain ⟨g, hg, hgs⟩ := hR.get hc
      rw [h.preserves_old n c hc, hold hg]
      simp [hgs]
    · rw [hnew n hn]
      cases C'.functions[n]? <;> simp [hφ]

/-- **Renaming free variables injectively carries typing**, from `C` and scopes `ts` to `C` with
    functions of the same type signatures and scopes `ts'` that declare the renamed name of each
    free variable of the expression as `ts` declares it. -/
theorem ExprWellTyped.renameFvars {g : CoreIdent → CoreIdent} {N : CoreIdent → Prop}
    {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {ts ts' : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (hR : VSigCtx C F)
    (hts : ∀ x, N x → ts'.find? (g x) = ts.find? x)
    (hN : ∀ x ∈ HasFvars.getFvars (P := Expression) e, N x)
    (h : ExprWellTyped C ts e mty) :
    ExprWellTyped { C with functions := F } ts' (Expression.mapFvarNames g e) mty := by
  obtain ⟨hty, hknown, hagree⟩ := h
  refine ⟨Expression.mapFvarNames_eq g e ▸ LExpr.HasTypeA_mapFvarNames g hty,
    ⟨fun t ht => ?_, fun o t ht => ?_⟩, ⟨fun x ann hx => ?_, fun o ty ho => ?_, fun o ho => ?_,
      fun c hc => ?_⟩⟩
  · rw [binderAnnotations_mapFvarNames] at ht
    exact hknown.binder t ht
  · rw [opAnnots_mapFvarNames] at ht
    exact hknown.op o t ht
  · rw [Expression.mapFvarNames_eq, LExpr.freeVars_mapFvarNames (T := CoreLParams),
      List.mem_map] at hx
    obtain ⟨⟨x0, a0⟩, hm, he⟩ := hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hts x0 (hN x0 (LExpr.mem_getVars_of_mem_freeVars hm))]
    exact hagree.fvarsDeclared x0 ann hm
  · rw [opAnnots_mapFvarNames] at ho
    obtain ⟨f, xs, body, hf, hft, hsub⟩ := hagree.opsInstantiate o ty ho
    obtain ⟨g', hg, hgs⟩ := hR.get hf
    exact ⟨g', xs, body, hg, type_ok_of_vsig hgs hft, hsub⟩
  · rw [getOps_mapFvarNames] at ho
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hagree.opsKnown o ho)
    obtain ⟨g', hg, -⟩ := hR.get hf
    exact Option.isSome_iff_exists.2 ⟨g', hg⟩
  · rw [getConsts_mapFvarNames] at hc
    exact LConst.ctorsIn_mono (fun n as s h => (hR.groundConstr n as s) ▸ h) c
      (hagree.ctorsKnown c hc)

/-! ## Commands and statements -/

/-- `g` is injective on the identifiers whose names `N` holds. -/
@[expose] def InjOnNames (g : CoreIdent → CoreIdent) (N : String → Prop) : Prop :=
  ∀ x y : CoreIdent, N x.name → N y.name → g x = g y → x = y

/-- **Scopes `ts'` declare the renamed name of each variable whose name `N` holds as `ts`
    declares it.** -/
@[expose] def ScopesRen (g : CoreIdent → CoreIdent) (N : String → Prop) (ts ts' : TypeScopes) :
    Prop :=
  ∀ x : CoreIdent, N x.name → ts'.find? (g x) = ts.find? x

/-- The relation holds of scopes equivalent to the first ones. -/
private theorem ScopesRen.equiv_left {g : CoreIdent → CoreIdent} {N : String → Prop}
    {ts₁ ts ts' : TypeScopes} (he : Strata.Util.HMaps.Equiv ts₁ ts) (h : ScopesRen g N ts ts') :
    ScopesRen g N ts₁ ts' :=
  fun x hx => (h x hx).trans (he.find? x).symm

/-- **Declaring a variable and its renamed name keeps the relation**, when the renaming is
    injective on the names `N` holds. -/
private theorem ScopesRen.insert {g : CoreIdent → CoreIdent} {N : String → Prop} {ts ts' : TypeScopes}
    {x : CoreIdent} (t : LTy) (hinj : InjOnNames g N) (hx : N x.name) (h : ScopesRen g N ts ts') :
    ScopesRen g N (ts.insert x t) (ts'.insert (g x) t) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx
    rw [Strata.Util.HMaps.find?_insert_self, Strata.Util.HMaps.find?_insert_self]
  · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ (fun he => hyx (hinj y x hy hx he)),
      Strata.Util.HMaps.find?_insert_ne _ _ _ _ hyx]
    exact h y hy

/-- **A typed command stays typed with its variables renamed** (`renameCmd`), in a context with
    functions of the same type signatures, from scopes related by the renaming, when the renaming
    is injective on the names `N` holds and `N` holds the variables the command reads, declares
    and assigns. -/
private theorem CmdWellTyped.renameFvars {ren : List (String × String)} {N : String → Prop}
    (hinj : InjOnNames (renameIdent ren) N) {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} {P' : Program} {ts ts₂ ts' : TypeScopes}
    {c : Cmd Expression} (hR : VSigCtx C F) (hts : ScopesRen (renameIdent ren) N ts ts₂)
    (hE : ∀ e ∈ c.readExprs, ∀ x ∈ HasFvars.getFvars (P := Expression) e, N x.name)
    (hL : ∀ x ∈ Cmd.definedVars c ++ Cmd.modifiedVars c, N x.name)
    (h : CmdWellTyped C ts c ts') :
    ∃ ts₂', CmdExtWellTyped { C with functions := F } P' ts₂ (.cmd (renameCmd ren c)) ts₂' ∧
      ScopesRen (renameIdent ren) N ts' ts₂' := by
  have hex : ∀ {e mty}, e ∈ c.readExprs → ExprWellTyped C ts e mty →
      ExprWellTyped { C with functions := F } ts₂ (renameExpr ren e) mty := fun he h =>
    ExprWellTyped.renameFvars (N := fun x => N x.name) hR hts (hE _ he) h
  cases h with
  | init_det x xty e mty md _ hfd hnfv hxty hwk hexpr heq =>
    have hx : N x.name := hL x (by simp [Cmd.definedVars])
    have he : e ∈ (Cmd.init x xty (.det e) md).readExprs := by
      simp [Cmd.readExprs, ExprOrNondet.toList]
    refine ⟨_, .cmd _ _ _ (.init_det _ _ _ _ mty md _ ((hts x hx).trans hfd) ?_ hxty hwk
      (hex he hexpr) (Strata.Util.HMaps.Equiv.refl _)), (hts.insert _ hinj hx).equiv_left heq⟩
    intro hm
    rw [renameExpr, getFvars_mapFvarNames, List.mem_map] at hm
    obtain ⟨y, hy, hxy⟩ := hm
    exact hnfv (hinj y x (hE e he y hy) hx hxy ▸ hy)
  | init_nondet x xty mty md _ hfd hxty hwk heq =>
    have hx : N x.name := hL x (by simp [Cmd.definedVars])
    exact ⟨_, .cmd _ _ _ (.init_nondet _ _ _ mty md _ ((hts x hx).trans hfd) hxty hwk
      (Strata.Util.HMaps.Equiv.refl _)), (hts.insert _ hinj hx).equiv_left heq⟩
  | set_det x mty e md _ hfd hexpr heq =>
    have hx : N x.name := hL x (by simp [Cmd.definedVars, Cmd.modifiedVars])
    exact ⟨ts₂, .cmd _ _ _ (.set_det _ _ mty _ md _ ((hts x hx).trans hfd)
      (hex (by simp [Cmd.readExprs, ExprOrNondet.toList]) hexpr)
      (Strata.Util.HMaps.Equiv.refl _)), hts.equiv_left heq⟩
  | set_nondet x mty md _ hfd heq =>
    have hx : N x.name := hL x (by simp [Cmd.definedVars, Cmd.modifiedVars])
    exact ⟨ts₂, .cmd _ _ _ (.set_nondet _ _ mty md _ ((hts x hx).trans hfd)
      (Strata.Util.HMaps.Equiv.refl _)), hts.equiv_left heq⟩
  | assert l e md _ hexpr heq =>
    exact ⟨ts₂, .cmd _ _ _ (.assert _ l _ md _ (hex (by simp [Cmd.readExprs]) hexpr)
      (Strata.Util.HMaps.Equiv.refl _)), hts.equiv_left heq⟩
  | check l e md _ hexpr heq =>
    exact ⟨ts₂, .cmd _ _ _ (.check _ l _ md _ (hex (by simp [Cmd.readExprs]) hexpr)
      (Strata.Util.HMaps.Equiv.refl _)), hts.equiv_left heq⟩
  | assume l e md _ hexpr heq =>
    exact ⟨ts₂, .cmd _ _ _ (.assume _ l _ md _ (hex (by simp [Cmd.readExprs]) hexpr)
      (Strata.Util.HMaps.Equiv.refl _)), hts.equiv_left heq⟩
  | cover l e md _ hexpr heq =>
    exact ⟨ts₂, .cmd _ _ _ (.cover _ l _ md _ (hex (by simp [Cmd.readExprs]) hexpr)
      (Strata.Util.HMaps.Equiv.refl _)), hts.equiv_left heq⟩

/-- A statement or statement list with its variables renamed by `ren`. -/
abbrev renameStmts (ren : List (String × String)) (ss : List Statement) : List Statement :=
  Block.mapExpr (renameExpr ren) (renameCommand ren) ss

/-- The names of the variables `x` names, from an expression `e` of a list `l`. -/
private theorem mem_fvarNames {e : Expression.Expr} {l : List Expression.Expr} (he : e ∈ l)
    {x : CoreIdent} (hx : x ∈ HasFvars.getFvars (P := Expression) e) :
    x.name ∈ l.flatMap fvarNames :=
  List.mem_flatMap.2 ⟨e, he, List.mem_map_of_mem hx⟩

mutual

/-- **A statement without calls stays typed with its variables renamed**, in a context with
    functions of the same type signatures, from scopes related by the renaming, when the renaming
    is injective on the names `N` holds and `N` holds the variables the statement reads, declares
    and assigns. The scopes it ends in are related too. -/
theorem StatementWellTyped.renameFvars {ren : List (String × String)} {N : String → Prop}
    (hinj : InjOnNames (renameIdent ren) N) {P P' : Program} {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} {ts ts₂ ts' : TypeScopes} {L : List String} {s : Statement}
    (hR : VSigCtx C F) (hts : ScopesRen (renameIdent ren) N ts ts₂)
    (hnc : Statement.noCalls s = true) (hE : ∀ n ∈ stmtCollect fvarNames (fun _ => []) s, N n)
    (hD : ∀ x ∈ Stmt.definedVars s false, N x.name) (hM : ∀ x ∈ Stmt.modifiedVars s, N x.name)
    (h : StatementWellTyped P C ts L s ts') :
    ∃ ts₂', StatementWellTyped P' { C with functions := F } ts₂ L
      (Stmt.mapExpr (renameExpr ren) (renameCommand ren) s) ts₂' ∧
      ScopesRen (renameIdent ren) N ts' ts₂' :=
  match h with
  | .cmd _ _ _ c _ hc => by
    obtain ⟨c', rfl⟩ := exists_baseCmd_of_noCalls hnc
    cases hc with
    | cmd _ _ hc' =>
      obtain ⟨ts₂', h1, h2⟩ := hc'.renameFvars (P' := P') hinj hR hts
        (fun e he x hx => hE _ (by
          rw [stmtCollect_cmd, cmdCollect_of_ft_nil]
          exact mem_fvarNames (l := Statement.cmdExprs (.cmd c')) he hx))
        (fun x hx => (List.mem_append.1 hx).elim (fun h => hD x h) (fun h => hM x h))
      simp only [Stmt.mapExpr]
      exact ⟨ts₂', .cmd _ _ _ _ _ h1, h2⟩
  | .block _ _ _ _ label body md _ hl hb heq => by
    obtain ⟨_, hb', -⟩ := StatementsWellTyped.renameFvars hinj hR hts (noCalls_block hnc)
      (fun n hn => hE n (by rw [stmtCollect_block]; exact hn))
      (fun x hx => hD x (by simpa using hx)) (fun x hx => hM x (by simpa using hx)) hb
    simp only [Stmt.mapExpr]
    exact ⟨ts₂, .block _ _ _ _ _ _ _ _ hl hb' (Strata.Util.HMaps.Equiv.refl _),
      hts.equiv_left heq⟩
  | .ite_det _ _ _ _ _ cond thenb elseb md _ hc ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    obtain ⟨_, ht', -⟩ := StatementsWellTyped.renameFvars hinj hR hts hnt
      (fun n hn => hE n (by simp [stmtCollect_ite, hn]))
      (fun x hx => hD x (by simp [hx])) (fun x hx => hM x (by simp [hx])) ht
    obtain ⟨_, he', -⟩ := StatementsWellTyped.renameFvars hinj hR hts hne
      (fun n hn => hE n (by simp [stmtCollect_ite, hn]))
      (fun x hx => hD x (by simp [hx])) (fun x hx => hM x (by simp [hx])) he
    have hc' := ExprWellTyped.renameFvars (N := fun x => N x.name) hR hts (fun x hx => hE _ (by
      rw [stmtCollect_ite]
      exact List.mem_append_left _ (mem_fvarNames (l := (ExprOrNondet.det cond).toList)
        (by simp [ExprOrNondet.toList]) hx))) hc
    simp only [Stmt.mapExpr]
    exact ⟨ts₂, .ite_det _ _ _ _ _ _ _ _ _ _ hc' ht' he' (Strata.Util.HMaps.Equiv.refl _),
      hts.equiv_left heq⟩
  | .ite_nondet _ _ _ _ _ thenb elseb md _ ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    obtain ⟨_, ht', -⟩ := StatementsWellTyped.renameFvars hinj hR hts hnt
      (fun n hn => hE n (by simp [stmtCollect_ite, hn]))
      (fun x hx => hD x (by simp [hx])) (fun x hx => hM x (by simp [hx])) ht
    obtain ⟨_, he', -⟩ := StatementsWellTyped.renameFvars hinj hR hts hne
      (fun n hn => hE n (by simp [stmtCollect_ite, hn]))
      (fun x hx => hD x (by simp [hx])) (fun x hx => hM x (by simp [hx])) he
    simp only [Stmt.mapExpr]
    exact ⟨ts₂, .ite_nondet _ _ _ _ _ _ _ _ _ ht' he' (Strata.Util.HMaps.Equiv.refl _),
      hts.equiv_left heq⟩
  | .loop _ _ _ _ guard measure invariants body md _ hg hm hi hb heq => by
    have hE' : ∀ e ∈ Statement.loopExprs guard measure invariants,
        ∀ x ∈ HasFvars.getFvars (P := Expression) e, N x.name := fun e he x hx =>
      hE _ (by rw [stmtCollect_loop]; exact List.mem_append_left _ (mem_fvarNames he hx))
    have hex : ∀ {e mty}, e ∈ Statement.loopExprs guard measure invariants →
        ExprWellTyped C ts e mty →
        ExprWellTyped { C with functions := F } ts₂ (renameExpr ren e) mty := fun he h =>
      ExprWellTyped.renameFvars (N := fun x => N x.name) hR hts (hE' _ he) h
    obtain ⟨_, hb', -⟩ := StatementsWellTyped.renameFvars hinj hR hts (noCalls_loop hnc)
      (fun n hn => hE n (by rw [stmtCollect_loop]; exact List.mem_append_right _ hn))
      (fun x hx => hD x (by simpa using hx)) (fun x hx => hM x (by simpa using hx)) hb
    have hm' : ∀ m, measure.map (renameExpr ren) = some m →
        ExprWellTyped { C with functions := F } ts₂ m .int := by
      intro m hm'
      obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm'
      exact hex (by simp [Statement.loopExprs, hm0]) (hm m0 hm0)
    have hi' : ∀ p ∈ invariants.map (fun (l, e) => (l, renameExpr ren e)),
        ExprWellTyped { C with functions := F } ts₂ p.2 .bool := by
      intro p hp
      obtain ⟨⟨l, e⟩, hpe, rfl⟩ := List.mem_map.mp hp
      refine hex ?_ (hi (l, e) hpe)
      simp only [Statement.loopExprs, List.mem_append, List.mem_map]
      exact .inr ⟨(l, e), hpe, rfl⟩
    cases guard with
    | det e =>
      simp only [Stmt.mapExpr]
      refine ⟨ts₂, .loop _ _ _ _ _ _ _ _ _ _ (fun g' hg' => ?_) hm' hi' hb'
        (Strata.Util.HMaps.Equiv.refl _), hts.equiv_left heq⟩
      cases hg'
      exact hex (by simp [Statement.loopExprs, ExprOrNondet.toList]) (hg e rfl)
    | nondet =>
      simp only [Stmt.mapExpr]
      exact ⟨ts₂, .loop _ _ _ _ _ _ _ _ _ _ (fun _ h => by cases h) hm' hi' hb'
        (Strata.Util.HMaps.Equiv.refl _), hts.equiv_left heq⟩
  | .exit _ _ _ label md _ hl heq => by
    simp only [Stmt.mapExpr]
    exact ⟨ts₂, .exit _ _ _ _ _ _ hl (Strata.Util.HMaps.Equiv.refl _), hts.equiv_left heq⟩

/-- **A statement list without calls stays typed with its variables renamed**
    (`StatementWellTyped.renameFvars`). -/
theorem StatementsWellTyped.renameFvars {ren : List (String × String)} {N : String → Prop}
    (hinj : InjOnNames (renameIdent ren) N) {P P' : Program} {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} {ts ts₂ ts' : TypeScopes} {L : List String}
    {ss : List Statement} (hR : VSigCtx C F) (hts : ScopesRen (renameIdent ren) N ts ts₂)
    (hnc : Statements.noCalls ss = true) (hE : ∀ n ∈ stmtsCollect fvarNames (fun _ => []) ss, N n)
    (hD : ∀ x ∈ Block.definedVars ss false, N x.name) (hM : ∀ x ∈ Block.modifiedVars ss, N x.name)
    (h : StatementsWellTyped P C ts L ss ts') :
    ∃ ts₂', StatementsWellTyped P' { C with functions := F } ts₂ L (renameStmts ren ss) ts₂' ∧
      ScopesRen (renameIdent ren) N ts' ts₂' :=
  match h with
  | .nil _ _ _ _ heq => by
    simp only [renameStmts, Block.mapExpr]
    exact ⟨ts₂, .nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _), hts.equiv_left heq⟩
  | .cons _ _ _ _ _ s rest hs hr => by
    obtain ⟨hn1, hn2⟩ := noCalls_cons hnc
    obtain ⟨t₁, h1, ht₁⟩ := StatementWellTyped.renameFvars (P' := P') hinj hR hts hn1
      (fun n hn => hE n (by rw [stmtsCollect_cons]; exact List.mem_append_left _ hn))
      (fun x hx => hD x (by simp [hx])) (fun x hx => hM x (by simp [hx])) hs
    obtain ⟨t₂, h2, ht₂⟩ := StatementsWellTyped.renameFvars (P' := P') hinj hR ht₁ hn2
      (fun n hn => hE n (by rw [stmtsCollect_cons]; exact List.mem_append_right _ hn))
      (fun x hx => hD x (by simp [hx])) (fun x hx => hM x (by simp [hx])) hr
    simp only [renameStmts, Block.mapExpr]
    exact ⟨t₂, .cons _ _ _ _ _ _ _ h1 h2, ht₂⟩

end

/-! ## Procedures and functions -/

/-- Renaming the arguments of a call renames the variables it assigns. -/
private theorem getLhs_rename (ren : List (String × String)) (args : List (CallArg Expression)) :
    CallArg.getLhs (args.map fun
      | .inArg e => .inArg (renameExpr ren e)
      | .inoutArg x => .inoutArg (renameIdent ren x)
      | .outArg x => .outArg (renameIdent ren x)) =
      (CallArg.getLhs args).map (renameIdent ren) := by
  induction args with
  | nil => rfl
  | cons a rest ih => cases a <;> simp_all [CallArg.getLhs]

/-- Renaming the arguments of a call renames the expressions it passes. -/
private theorem getInputExprs_rename (ren : List (String × String))
    (args : List (CallArg Expression)) :
    CallArg.getInputExprs (args.map fun
      | .inArg e => .inArg (renameExpr ren e)
      | .inoutArg x => .inoutArg (renameIdent ren x)
      | .outArg x => .outArg (renameIdent ren x)) =
      (CallArg.getInputExprs args).map (renameExpr ren) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp_all [CallArg.getInputExprs_cons_inArg, CallArg.getInputExprs_cons_inoutArg,
      CallArg.getInputExprs_cons_outArg, renameExpr, Expression.mapFvarNames]

/-- Renaming a command renames the variables it assigns and declares. -/
private theorem vars_renameCommand (ren : List (String × String)) (c : Command) :
    Command.modifiedVars (renameCommand ren c) = (Command.modifiedVars c).map (renameIdent ren) ∧
      ∀ b, HasVarsImp.definedVars (P := Expression) (renameCommand ren c) b =
        (HasVarsImp.definedVars (P := Expression) c b).map (renameIdent ren) := by
  cases c with
  | cmd cc =>
    cases cc <;> simp [renameCommand, renameCmd, Command.modifiedVars, CmdExt.modifiedVars,
      Cmd.modifiedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]
  | call pname tyArgs args md =>
    exact ⟨getLhs_rename ren args, fun b => rfl⟩

/-- **Renaming a statement list renames the variables it assigns and declares.** -/
private theorem renameStmts_vars (ren : List (String × String)) (ss : List Statement) :
    Block.modifiedVars (renameStmts ren ss) = (Block.modifiedVars ss).map (renameIdent ren) ∧
      ∀ b, Block.definedVars (renameStmts ren ss) b =
        (Block.definedVars ss b).map (renameIdent ren) := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      Stmt.modifiedVars (Stmt.mapExpr (renameExpr ren) (renameCommand ren) s) =
        (Stmt.modifiedVars s).map (renameIdent ren) ∧
      ∀ b, Stmt.definedVars (Stmt.mapExpr (renameExpr ren) (renameCommand ren) s) b =
        (Stmt.definedVars s b).map (renameIdent ren)) with
  | case1 c =>
    simp only [Stmt.mapExpr, Stmt.modifiedVars, Stmt.definedVars]
    exact vars_renameCommand ren c
  | _ =>
    simp_all only [renameStmts, Stmt.mapExpr, Block.mapExpr, Stmt.modifiedVars,
      Block.modifiedVars, Stmt.definedVars, Block.definedVars, List.map_append, List.map_nil]
    try exact ⟨trivial, fun b => by cases b <;> simp⟩

section CollectRename

variable {β : Type} {fe : Expression.Expr → List β} {ft : LMonoTy → List β}
  {ren : List (String × String)}

/-- Renaming the variables of a command keeps what `fe` and `ft` collect from it, when renaming
    keeps what `fe` collects from an expression. -/
private theorem cmdCollect_renameCommand (hfe : ∀ e, fe (renameExpr ren e) = fe e)
    (c : Command) : cmdCollect fe ft (renameCommand ren c) = cmdCollect fe ft c := by
  cases c with
  | cmd cc =>
    cases cc with
    | init _ ty e _ =>
      cases e <;> simp [renameCommand, renameCmd, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, hfe]
    | set _ e _ =>
      cases e <;> simp [renameCommand, renameCmd, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, hfe]
    | _ =>
      simp [renameCommand, renameCmd, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, hfe]
  | call _ tyArgs args _ =>
    simp only [renameCommand, cmdCollect, CmdExt.initTypes, Statement.cmdTyArgs,
      Statement.cmdExprs]
    have hg := congrArg (List.flatMap fe) (getInputExprs_rename ren args)
    rw [List.flatMap_map] at hg
    simp only [hfe] at hg
    exact congrArg (_ ++ ·) hg

/-- Renaming the variables of a statement list keeps what `fe` and `ft` collect from it, when
    renaming keeps what `fe` collects from an expression. -/
private theorem stmtsCollect_renameStmts (hfe : ∀ e, fe (renameExpr ren e) = fe e)
    (ss : List Statement) : stmtsCollect fe ft (renameStmts ren ss) = stmtsCollect fe ft ss := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      stmtCollect fe ft (Stmt.mapExpr (renameExpr ren) (renameCommand ren) s) =
        stmtCollect fe ft s) <;>
    simp_all [renameStmts, Stmt.mapExpr, Block.mapExpr, stmtCollect, stmtsCollect,
      stmtOwnCollect, ExprOrNondet.toList, Statement.loopExprs, List.flatMap_map,
      Option.toList_map, cmdCollect_renameCommand hfe]

end CollectRename

/-- A procedure without parameters keeps its header when renamed. -/
private theorem renameProc_header {ren : List (String × String)} {proc : Procedure}
    (hin : proc.header.inputs = []) (hout : proc.header.outputs = []) :
    (renameProc ren proc).header = proc.header := by
  obtain ⟨⟨n, ta, i, o, nd⟩, sp, b⟩ := proc
  simp_all [renameProc, renameSig]

/-- The scopes of a procedure without parameters bind no variable. -/
private theorem noParams_bodyScopes {proc : Procedure} (hin : proc.header.inputs = [])
    (hout : proc.header.outputs = []) (x : CoreIdent) :
    (procBodyScopes [] proc).find? x = none := by
  rw [procBodyScopes, Strata.Util.HMaps.find?_push, Strata.Util.HMaps.find?_nil, Option.or_none]
  refine Strata.Util.HMap.find?_ofList_of_not_mem fun hx => ?_
  rw [Procedure.Header.getInoutParams, getInoutParams, hin, hout] at hx
  exact absurd hx List.not_mem_nil

/-- The input scopes of a procedure without parameters bind no variable. -/
private theorem noParams_inputScopes {proc : Procedure} (hin : proc.header.inputs = [])
    (x : CoreIdent) : (procInputScopes [] proc).find? x = none := by
  rw [procInputScopes, Strata.Util.HMaps.find?_push, Strata.Util.HMaps.find?_nil, Option.or_none]
  exact Strata.Util.HMap.find?_ofList_of_not_mem (by simp [hin])

/-- Renaming the conditions of a procedure renames the expression of each. -/
private theorem values_renameChecks (ren : List (String × String))
    (cs : ListMap CoreLabel Procedure.Check) :
    ListMap.values (cs.map fun (l, c) => (l, { c with expr := renameExpr ren c.expr })) =
      cs.values.map fun c => { c with expr := renameExpr ren c.expr } := by
  induction cs with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨l, c⟩ := p
    simp only [List.map_cons, ListMap.values, ih]

/-- A condition of a procedure with its conditions renamed is the renaming of a condition of
    the procedure. -/
private theorem mem_values_renameChecks {ren : List (String × String)}
    {cs : ListMap CoreLabel Procedure.Check} {c : Procedure.Check}
    (hc : c ∈ ListMap.values (cs.map fun (l, c) => (l, { c with expr := renameExpr ren c.expr }))) :
    ∃ c0 ∈ cs.values, c = { c0 with expr := renameExpr ren c0.expr } := by
  rw [values_renameChecks, List.mem_map] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  exact ⟨c0, hc0, rfl⟩

/-- Renaming the variables of a procedure without a control-flow graph body adds no annotation
    type variable to those its conditions and body collect. -/
private theorem procCollect_annotTyVars_renameProc {ren : List (String × String)}
    {proc : Procedure} (hncg : ∀ G o, proc.body ≠ .cfg G o) {v : String}
    (hv : v ∈ procCollect annotTyVars LMonoTy.freeVars (renameProc ren proc)) :
    v ∈ procCollect annotTyVars LMonoTy.freeVars proc := by
  have hchkc : ∀ cs : ListMap CoreLabel Procedure.Check,
      (ListMap.values (cs.map fun (l, c) => (l, { c with expr := renameExpr ren c.expr }))).flatMap
        (fun chk => annotTyVars chk.expr) = cs.values.flatMap (fun chk => annotTyVars chk.expr) :=
    fun cs => by
      rw [values_renameChecks, List.flatMap_map]
      simp only [renameExpr, annotTyVars_mapFvarNames]
  revert hv
  simp only [procCollect, renameProc, hchkc]
  cases hb : proc.body with
  | structured ss o =>
    simp only [bodyCollect]
    rw [stmtsCollect_renameStmts (fun e => annotTyVars_mapFvarNames _ e)]
    exact id
  | cfg G o => exact absurd hb (hncg G o)
  | abstract => exact id

/-- **A procedure without parameters, calls and control-flow graph body stays typed with its
    variables renamed** (`renameProc`), in a context with functions of the same type signatures,
    when the renaming is injective on the names `N` holds and `N` holds every variable name of
    the procedure. -/
theorem ProcWellTyped.renameFvars {ren : List (String × String)} {N : String → Prop}
    (hinj : InjOnNames (renameIdent ren) N) {P P' : Program} {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} {proc : Procedure} (hR : VSigCtx C F)
    (hin : proc.header.inputs = []) (hout : proc.header.outputs = [])
    (hncs : ∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true)
    (hncg : ∀ G o, proc.body ≠ .cfg G o) (hN : ∀ n ∈ procNames proc, N n)
    (h : ProcWellTyped P C [] proc) :
    ProcWellTyped P' { C with functions := F } [] (renameProc ren proc) := by
  have hhd := renameProc_header (ren := ren) hin hout
  have hbs : procBodyScopes [] (renameProc ren proc) = procBodyScopes [] proc := by
    simp only [procBodyScopes, hhd]
  have his : procInputScopes [] (renameProc ren proc) = procInputScopes [] proc := by
    simp only [procInputScopes, hhd]
  have hnone : ∀ {ts : TypeScopes}, (∀ x, ts.find? x = none) →
      ScopesRen (renameIdent ren) (fun _ => True) ts ts := fun h x _ => by rw [h, h]
  refine ⟨hhd ▸ h.inputsNodup, hhd ▸ h.outputsNodup, hhd ▸ h.oldNamesFresh,
    hhd ▸ h.inoutTypesEqual, hhd ▸ h.typeArgsNodup, hhd ▸ h.noUndeclaredVars,
    fun v hv => ?_, hhd ▸ h.signatureWellKinded, fun v hv => ?_, fun c hc => ?_,
    fun c hc => ?_, ?_⟩
  · rw [hhd]
    exact h.annotTyVarsBound v (procCollect_annotTyVars_renameProc hncg hv)
  · have hm := h.modRights
    rw [hhd, ListMap.keys_eq_map_fst, hout, List.map_nil, List.nil_append]
    rw [ListMap.keys_eq_map_fst, hout, List.map_nil, List.nil_append] at hm
    simp only [renameProc] at hv ⊢
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hv hm
      obtain ⟨h1, h2⟩ := renameStmts_vars ren ss
      simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars] at hv hm ⊢
      rw [h2]
      rw [h1, List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact List.mem_map_of_mem (hm w hw)
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => rw [hb] at hv; simp [HasVarsImp.modifiedVars] at hv
  · obtain ⟨c0, hc0, rfl⟩ := mem_values_renameChecks hc
    rw [his]
    exact ExprWellTyped.renameFvars (N := fun _ => True) hR
      (hnone (noParams_inputScopes hin)) (fun _ _ => trivial)
      (h.preconditionsTyped c0 hc0)
  · obtain ⟨c0, hc0, rfl⟩ := mem_values_renameChecks hc
    rw [hbs]
    exact ExprWellTyped.renameFvars (N := fun _ => True) hR
      (hnone (noParams_bodyScopes hin hout)) (fun _ _ => trivial)
      (h.postconditionsTyped c0 hc0)
  · have hbt := h.bodyTyped
    rw [hbs]
    simp only [renameProc]
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hbt
      cases hbt with
      | structured _ _ _ hss =>
        have hpn : ∀ n ∈ procNames proc, N n := hN
        simp only [procNames, procBinders, procCollect, bodyCollect, hb, hin, hout,
          List.mem_append] at hpn
        obtain ⟨_, hss', -⟩ := StatementsWellTyped.renameFvars (P' := P') hinj hR
          (fun x hx => by rw [noParams_bodyScopes hin hout,
            noParams_bodyScopes hin hout])
          (hncs ss o hb) (fun n hn => hpn n (.inl (.inr (.inr hn))))
          (fun x hx => hpn _ (.inl (.inl (.inr (List.mem_map_of_mem hx)))))
          (fun x hx => hpn _ (.inr (List.mem_map_of_mem hx))) hss
        exact .structured _ _ _ hss'
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => exact .abstract

section RenamePairs

variable {β : Type} {g : CoreIdent → CoreIdent} {N : String → Prop}

/-- Looking up the renamed name of `x` in a list with renamed keys finds what looking `x` up in
    the list finds, when the renaming is injective on the names `N` holds, and `N` holds `x` and
    every key. -/
private theorem findSome?_renamePairs (hinj : InjOnNames g N) {x : CoreIdent} (hx : N x.name) :
    ∀ (l : List (CoreIdent × β)), (∀ p ∈ l, N p.1.name) →
      (l.map fun p => (g p.1, p.2)).findSome? (fun p => if p.1 == g x then some p.2 else none) =
        l.findSome? (fun p => if p.1 == x then some p.2 else none)
  | [], _ => rfl
  | p :: l, hl => by
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons,
      findSome?_renamePairs hinj hx l (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    by_cases hp : p.1 = x
    · simp [hp]
    · have hne : g p.1 ≠ g x := fun he => hp (hinj _ _ (hl p List.mem_cons_self) hx he)
      simp [hp, hne]

/-- `ListMap.find?` of the renamed name of `x` in a map with renamed keys finds what `x` finds,
    under the conditions of `findSome?_renamePairs`. -/
private theorem find?_renamePairs (hinj : InjOnNames g N) {x : CoreIdent} (hx : N x.name) :
    ∀ (l : List (CoreIdent × β)), (∀ p ∈ l, N p.1.name) →
      ListMap.find? (l.map fun p => (g p.1, p.2)) (g x) = ListMap.find? l x
  | [], _ => rfl
  | p :: l, hl => by
    simp only [List.map_cons, ListMap.find?]
    rw [find?_renamePairs hinj hx l (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    by_cases hp : p.1 = x
    · simp [hp]
    · have hne : g p.1 ≠ g x := fun he => hp (hinj _ _ (hl p List.mem_cons_self) hx he)
      simp [hp, hne]

/-- Renaming the keys of a map renames its list of keys. -/
private theorem keys_renamePairs : ∀ l : List (CoreIdent × β),
    ListMap.keys (l.map fun p => (g p.1, p.2)) = (ListMap.keys l).map g
  | [] => rfl
  | (a, _) :: l => congrArg (g a :: ·) (keys_renamePairs l)

/-- Renaming the keys of a map keeps its list of values. -/
private theorem values_renamePairs : ∀ l : List (CoreIdent × β),
    ListMap.values (l.map fun p => (g p.1, p.2)) = ListMap.values l
  | [] => rfl
  | (_, b) :: l => congrArg (b :: ·) (values_renamePairs l)

/-- A key of a map is the first part of one of its entries. -/
private theorem mem_keys_list {l : List (CoreIdent × β)} {x : CoreIdent}
    (h : x ∈ ListMap.keys l) : ∃ p ∈ l, p.1 = x :=
  List.mem_map.1 (ListMap.keys_eq_map_fst l ▸ h)

/-- **The scope of a signature with renamed keys binds the renamed name of `x` as the scope of
    the signature binds `x`**, under the conditions of `findSome?_renamePairs`. -/
private theorem formalsScope_renamePairs (hinj : InjOnNames g N) {x : CoreIdent} (hx : N x.name)
    (sig : List (CoreIdent × LMonoTy)) (hs : ∀ p ∈ sig, N p.1.name) :
    (formalsScope (sig.map fun p => (g p.1, p.2))).find? (g x) = (formalsScope sig).find? x := by
  simp only [formalsScope, Strata.Util.HMap.find?_ofList_findSome?, List.map_map]
  have he : ((fun q : CoreIdent × LMonoTy => (q.1, LTy.forAll [] q.2)) ∘
      fun p : CoreIdent × LMonoTy => (g p.1, p.2)) =
      (fun p : CoreIdent × LTy => (g p.1, p.2)) ∘
        fun q : CoreIdent × LMonoTy => (q.1, LTy.forAll [] q.2) := rfl
  rw [he, ← List.map_map, ← List.map_reverse]
  exact findSome?_renamePairs hinj hx _ (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact hs q hq)

/-- Looking `x` up in a list without the entries whose key's name is not among `ns` finds what
    looking it up in the list finds, when the name of `x` is among `ns`. -/
private theorem findSome?_filter_names {ns : List String} {x : CoreIdent} (hx : x.name ∈ ns) :
    ∀ l : List (CoreIdent × β),
      (l.filter fun p => decide (p.1.name ∈ ns)).findSome?
          (fun p => if p.1 == x then some p.2 else none) =
        l.findSome? (fun p => if p.1 == x then some p.2 else none)
  | [] => rfl
  | p :: l => by
    have ih := findSome?_filter_names hx l
    simp only [beq_iff_eq] at ih
    by_cases hp : p.1.name ∈ ns
    · simp [hp, List.findSome?_cons, ih]
    · have hne : p.1 ≠ x := fun he => hp (he ▸ hx)
      simp [hp, hne, ih]

/-- The scope of a signature without the entries whose key's name is not among `ns` binds `x` as
    the scope of the signature does, when the name of `x` is among `ns`. -/
private theorem formalsScope_filter_names {ns : List String} {x : CoreIdent} (hx : x.name ∈ ns)
    (sig : List (CoreIdent × LMonoTy)) :
    (formalsScope (sig.filter fun p => decide (p.1.name ∈ ns))).find? x =
      (formalsScope sig).find? x := by
  simp only [formalsScope, Strata.Util.HMap.find?_ofList_findSome?]
  rw [show (sig.filter fun p => decide (p.1.name ∈ ns)).map
      (fun q => (q.1, LTy.forAll [] q.2)) = (sig.map fun q => (q.1, LTy.forAll [] q.2)).filter
      (fun p => decide (p.1.name ∈ ns)) from by rw [List.filter_map]; rfl,
    ← List.filter_reverse]
  exact findSome?_filter_names hx _

end RenamePairs

/-- The body scopes of a procedure without inputs, with outputs `o`, bind `o`. -/
private theorem noInputs_bodyScopes {q : Procedure} {o : @LMonoTySignature Unit}
    (hin : q.header.inputs = []) (x : CoreIdent) :
    (procBodyScopes [] { q with header := { q.header with outputs := o } }).find? x =
      (formalsScope o).find? x := by
  rw [procBodyScopes, Strata.Util.HMaps.find?_push, Strata.Util.HMaps.find?_nil, Option.or_none,
    Procedure.Header.getInoutParams, getInoutParams, hin]
  exact congrArg (fun l => (formalsScope l).find? x) (List.append_nil o)

/-- **A procedure without parameters, calls and control-flow graph body, typed closed over the
    variables `vs`, stays typed with its variables renamed** (`renameProc`) and closed over the
    renamed variables of `vs` whose names it mentions, in a context with functions of the same
    type signatures, when the renaming is injective on the variable names of the procedure. -/
private theorem ProcWellTyped.renameFvars_closed {ren : List (String × String)}
    {proc : Procedure} (hinj : InjOnNames (renameIdent ren) (· ∈ procNames proc))
    {P P' : Program} {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {vs : @LMonoTySignature Unit} (hR : VSigCtx C F) (hin : proc.header.inputs = [])
    (hout : proc.header.outputs = [])
    (hncs : ∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true)
    (hncg : ∀ G o, proc.body ≠ .cfg G o)
    (h : ProcWellTyped P C [] { proc with header := { proc.header with
      outputs := proc.header.outputs ++ vs } }) :
    ProcWellTyped P' { C with functions := F } [] { renameProc ren proc with header :=
      { (renameProc ren proc).header with
        outputs := (renameProc ren proc).header.outputs ++
          renameSig ren (vs.filter fun p => decide (p.1.name ∈ procNames proc)) } } := by
  have hW : ∀ p ∈ vs.filter (fun p => decide (p.1.name ∈ procNames proc)),
      p.1.name ∈ procNames proc := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
  have hsig : renameSig ren (vs.filter fun p => decide (p.1.name ∈ procNames proc)) =
      (vs.filter fun p => decide (p.1.name ∈ procNames proc)).map
        fun p => (renameIdent ren p.1, p.2) :=
    List.map_congr_left fun p _ => by cases p; rfl
  have hQo : (renameProc ren proc).header.outputs ++
      renameSig ren (vs.filter fun p => decide (p.1.name ∈ procNames proc)) =
      (vs.filter fun p => decide (p.1.name ∈ procNames proc)).map
        fun p => (renameIdent ren p.1, p.2) := by
    rw [← hsig]
    simp only [renameProc, hout]
    rfl
  have hqo : proc.header.outputs ++ vs = vs := by rw [hout]; rfl
  have hQi : (renameProc ren proc).header.inputs = [] := by simp only [renameProc, hin]; rfl
  have hsub : (vs.filter fun p => decide (p.1.name ∈ procNames proc)).Sublist vs :=
    List.filter_sublist
  have hsc : ScopesRen (renameIdent ren) (· ∈ procNames proc)
      (procBodyScopes [] { proc with header := { proc.header with
        outputs := proc.header.outputs ++ vs } })
      (procBodyScopes [] { renameProc ren proc with header :=
        { (renameProc ren proc).header with
          outputs := (renameProc ren proc).header.outputs ++
            renameSig ren (vs.filter fun p => decide (p.1.name ∈ procNames proc)) } }) :=
      fun x hx => by
    rw [noInputs_bodyScopes hQi, noInputs_bodyScopes hin, hQo, hqo]
    exact (formalsScope_renamePairs hinj hx _ hW).trans (formalsScope_filter_names hx vs)
  have hvals : ∀ ty ∈ ListMap.values (vs.filter fun p => decide (p.1.name ∈ procNames proc)),
      ty ∈ ListMap.values vs := fun ty hty => ListMap.mem_values_filter _ vs ty hty
  refine ⟨by rw [hQi]; exact List.nodup_nil, ?_, fun g hg => by simp [hQi, ListMap.keys] at hg,
    fun x ty ty' hx => by simp [hQi] at hx, h.typeArgsNodup, fun v hv => ?_, fun v hv => ?_,
    fun ty hty => ?_, fun v hv => ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
  · show (ListMap.keys (_ ++ _)).Nodup
    rw [hQo, keys_renamePairs]
    have hnd := h.outputsNodup
    change (ListMap.keys (proc.header.outputs ++ vs)).Nodup at hnd
    rw [hqo, ListMap.keys_eq_map_fst] at hnd
    have hk : ∀ x ∈ (vs.filter fun p => decide (p.1.name ∈ procNames proc)).map Prod.fst,
        x.name ∈ procNames proc := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact hW p hp
    rw [ListMap.keys_eq_map_fst (vs.filter fun p => decide (p.1.name ∈ procNames proc) :
      ListMap CoreIdent LMonoTy)]
    exact List.pairwise_map.2 ((hnd.sublist (hsub.map Prod.fst)).imp_of_mem fun hx hy hne he =>
      hne (hinj _ _ (hk _ hx) (hk _ hy) he))
  · refine h.noUndeclaredVars v ?_
    change v ∈ LMonoTys.freeVars (ListMap.values (renameProc ren proc).header.inputs) ++
      LMonoTys.freeVars (ListMap.values (_ ++ _)) at hv
    rw [hQi, hQo, values_renamePairs] at hv
    change v ∈ LMonoTys.freeVars (ListMap.values proc.header.inputs) ++
      LMonoTys.freeVars (ListMap.values (proc.header.outputs ++ vs))
    rw [hin, hqo]
    rcases List.mem_append.1 hv with hv | hv
    · exact absurd hv (by simp [ListMap.values, LMonoTys.freeVars])
    · obtain ⟨t, ht, htv⟩ := LMonoTys.freeVars_exists hv
      exact List.mem_append_right _ (LMonoTys.freeVars_mem_subset (hvals t ht) htv)
  · exact h.annotTyVarsBound v (procCollect_annotTyVars_renameProc hncg hv)
  · refine h.signatureWellKinded ty ?_
    change ty ∈ ListMap.values (renameProc ren proc).header.inputs ++
      ListMap.values (_ ++ _) at hty
    rw [hQi, hQo, values_renamePairs] at hty
    change ty ∈ ListMap.values proc.header.inputs ++ ListMap.values (proc.header.outputs ++ vs)
    rw [hin, hqo]
    rcases List.mem_append.1 hty with hty | hty
    · exact absurd hty (by simp [ListMap.values])
    · exact List.mem_append_right _ (hvals ty hty)
  · have hm := h.modRights
    change ∀ v, v ∈ HasVarsImp.modifiedVars (P := Expression) proc.body →
      v ∈ ListMap.keys (proc.header.outputs ++ vs) ++
        HasVarsImp.definedVars (P := Expression) proc.body false at hm
    rw [hqo] at hm
    change v ∈ ListMap.keys (_ ++ _) ++
      HasVarsImp.definedVars (P := Expression) (renameProc ren proc).body false
    rw [hQo, keys_renamePairs]
    simp only [renameProc] at hv ⊢
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hv hm
      obtain ⟨h1, h2⟩ := renameStmts_vars ren ss
      simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars] at hv hm ⊢
      rw [h2]
      rw [h1, List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rcases List.mem_append.1 (hm w hw) with hk | hd
      · have hwn : w.name ∈ procNames proc := List.mem_append_right _ (by
          simp only [hb]
          exact List.mem_map_of_mem hw)
        obtain ⟨p, hp, rfl⟩ := mem_keys_list hk
        exact List.mem_append_left _ (List.mem_map_of_mem (ListMap.keys_eq_map_fst _ ▸
          List.mem_map_of_mem (List.mem_filter.2 ⟨hp, decide_eq_true hwn⟩)))
      · exact List.mem_append_right _ (List.mem_map_of_mem hd)
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => rw [hb] at hv; simp [HasVarsImp.modifiedVars] at hv
  · obtain ⟨c0, hc0, rfl⟩ := mem_values_renameChecks hc
    refine ExprWellTyped.renameFvars (N := fun _ => True) hR (fun x _ => ?_)
      (fun _ _ => trivial) (h.preconditionsTyped c0 hc0)
    exact (noParams_inputScopes hQi _).trans (noParams_inputScopes hin x).symm
  · obtain ⟨c0, hc0, rfl⟩ := mem_values_renameChecks hc
    exact ExprWellTyped.renameFvars (N := fun x => x.name ∈ procNames proc) hR hsc
      (fun x hx => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨c0, hc0, List.mem_map_of_mem hx⟩)))))
      (h.postconditionsTyped c0 hc0)
  · have hbt := h.bodyTyped
    change ProcBodyWellTyped P C _ proc.body at hbt
    simp only [renameProc]
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hbt
      cases hbt with
      | structured _ _ _ hss =>
        obtain ⟨_, hss', -⟩ := StatementsWellTyped.renameFvars (P' := P') hinj hR hsc
          (hncs ss o hb)
          (fun n hn => List.mem_append_left _ (List.mem_append_right _ (by
            simp only [procCollect, bodyCollect, hb]
            exact List.mem_append_right _ hn)))
          (fun x hx => List.mem_append_left _ (List.mem_append_left _ (by
            simp only [procBinders, hb]
            exact List.mem_append_right _ (List.mem_map_of_mem hx))))
          (fun x hx => List.mem_append_right _ (by
            simp only [hb]
            exact List.mem_map_of_mem hx)) hss
        exact .structured _ _ _ hss'
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => exact .abstract

/-- **A function stays typed with its formals renamed** (`renameFunc`), in a context with
    functions of the same type signatures, when the renaming is injective on the names `N` holds
    and `N` holds every variable name of the function. -/
theorem FuncWellTyped.renameFvars {ren : List (String × String)} {N : String → Prop}
    (hinj : InjOnNames (renameIdent ren) N) {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} {f : Function} (hR : VSigCtx C F)
    (hN : ∀ n ∈ funcVarNames f, N n) (h : FuncWellTyped C [] f) :
    FuncWellTyped { C with functions := F } [] (renameFunc ren f) := by
  have hkeys : ∀ p ∈ ListMap.toList f.inputs, N p.1.name := fun p hp =>
    hN _ (List.mem_append_left _ (List.mem_map_of_mem
      ((ListMap.keys_eq_map_fst f.inputs).symm ▸ List.mem_map_of_mem hp)))
  have hsc : ScopesRen (renameIdent ren) N (funcScopes [] f) (funcScopes [] (renameFunc ren f)) :=
    fun x hx => by
      simp only [funcScopes, Strata.Util.HMaps.find?_push, Strata.Util.HMaps.find?_nil,
        Option.or_none]
      exact formalsScope_renamePairs hinj hx (ListMap.toList f.inputs) hkeys
  have hex : ∀ e ∈ f.exprs, ∀ {mty}, ExprWellTyped C (funcScopes [] f) e mty →
      ExprWellTyped { C with functions := F } (funcScopes [] (renameFunc ren f))
        (renameExpr ren e) mty := fun e he _ ht =>
    ExprWellTyped.renameFvars (N := fun x => N x.name) hR hsc
      (fun x hx => hN _ (List.mem_append_right _ (mem_fvarNames he hx))) ht
  have hvals : (renameFunc ren f).inputs.values = f.inputs.values :=
    values_renamePairs (ListMap.toList f.inputs)
  have hks : (renameFunc ren f).inputs.keys = f.inputs.keys.map (renameIdent ren) :=
    keys_renamePairs (ListMap.toList f.inputs)
  refine ⟨?_, h.typeArgsNodup, ?_, ?_, ?_, fun b hb => ?_, fun hr => ?_,
    fun m hm => ?_, fun p hp => ?_, fun ax hax => ?_, fun e he v hv => ?_, h.notConstr⟩
  · rw [hks]
    have hkn : ∀ x ∈ f.inputs.keys, N x.name := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_keys_list hx
      exact hkeys p hp
    exact List.pairwise_map.2 (h.inputsNodup.imp_of_mem fun hx hy hne he =>
      hne (hinj _ _ (hkn _ hx) (hkn _ hy) he))
  · rw [hvals]; exact h.noUndeclaredVars
  · rw [hvals]; exact h.typeArgsInSignature
  · rw [hvals]; exact h.signatureWellKinded
  · obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact hex b0 (by simp [Strata.DL.Util.Func.exprs, hb0]) (h.bodyTyped b0 hb0)
  · show f.measure.map _ = none
    rw [h.measureOnlyRecursive hr]
    rfl
  · obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm
    have hmt := h.measureTyped m0 hm0
    have hmem : m0 ∈ f.exprs := by simp [Strata.DL.Util.Func.exprs, hm0]
    cases m0 with
    | read md x ty =>
      obtain ⟨ty', hfind, hor⟩ := hmt
      have hx : N x.name := by
        obtain ⟨p, hp, rfl⟩ := mem_keys_list (ListMap.find?_mem_keys _ hfind)
        exact hkeys p hp
      simp only [renameExpr, Expression.mapFvarNames]
      refine ⟨ty', ?_, ?_⟩
      · exact (find?_renamePairs hinj hx (ListMap.toList f.inputs) hkeys).trans hfind
      · rcases hor with hint | ⟨n, args, hty, hdt, he⟩
        · exact .inl (hex _ hmem hint)
        · exact .inr ⟨n, args, hty, hdt, hex _ hmem he⟩
    | _ => exact hex _ hmem hmt
  · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
    exact hex _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp0)))
      (h.preconditionsTyped p0 hp0)
  · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hax
    exact hex _ (by simp [Strata.DL.Util.Func.exprs, ha0]) (h.axiomsTyped a0 ha0)
  · have hrex : (renameFunc ren f).exprs = f.exprs.map (renameExpr ren) := by
      simp [renameFunc, Strata.DL.Util.Func.exprs, Option.toList_map, List.map_map,
        Function.comp_def]
    rw [hrex, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    rw [renameExpr, annotTyVars_mapFvarNames] at hv
    exact h.annotsScoped e0 he0 v hv

/-! ## Declarations -/

/-- Renaming free variables by the identity keeps an expression. -/
private theorem Expression.mapFvarNames_id (e : Expression.Expr) : Expression.mapFvarNames id e = e := by
  rw [Expression.mapFvarNames_eq]
  induction e <;> simp_all

/-- **An expression typed in `C` is typed in `C` with functions of the same type signatures.** -/
private theorem ExprWellTyped.vsig {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {ts : TypeScopes} {e : Expression.Expr} {mty : LMonoTy} (hR : VSigCtx C F)
    (h : ExprWellTyped C ts e mty) : ExprWellTyped { C with functions := F } ts e mty := by
  have ht := ExprWellTyped.renameFvars (g := id) (N := fun _ => True) hR (fun _ _ => rfl)
    (fun _ _ => trivial) h
  rwa [Expression.mapFvarNames_id] at ht

/-- The identity carries typing from `C` to `C` with functions of the same type signatures. -/
private theorem exprMapTyped_id_vsig {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    (hR : VSigCtx C F) : ExprMapTyped id C { C with functions := F } where
  typed _ _ _ h := ExprWellTyped.vsig hR h
  vars _ := List.Subset.refl _
  annotTyVars _ := List.Subset.refl _
  knownTypes := rfl
  datatypes := rfl
  fvar _ _ _ := rfl

/-- **Adding functions keeps the relation** (`VSigCtx.extend`), for a map `ψ` that keeps the
    type signatures of the added functions only. -/
private theorem VSigCtx.extend_of_mem {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {L : List (LFunc CoreLParams)} {ψ : LFunc CoreLParams → LFunc CoreLParams}
    (hR : VSigCtx C F) (hψ : ∀ f ∈ L, vsig (ψ f) = vsig f)
    (hfresh : ∀ f ∈ L, f.name.name ∉ C.functions)
    (h : FactoryExtendedBy (fun f g => g = f) C C' L) :
    ∃ F', FactoryExtendedBy (fun f g => g = f) { C with functions := F }
      { C' with functions := F' } (L.map ψ) ∧ VSigCtx C' F' := by
  classical
  have hm : L.map (fun f => if vsig (ψ f) = vsig f then ψ f else f) = L.map ψ :=
    List.map_congr_left fun f hf => ite_eq_left_iff.2 fun hn => absurd (hψ f hf) hn
  rw [← hm]
  exact hR.extend (fun f => by by_cases hf : vsig (ψ f) = vsig f <;> simp [hf]) hfresh h

/-- **A fresh renaming is injective on the names of the declaration it is computed for**: on the
    names `used`, when it avoids the names `taken` holds, all among `T`, and `used`, with fuel at
    least their number. -/
private theorem injOnNames_freshRenaming {taken : String → Bool} {fuel : Nat} {T : List String}
    (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel) (used xs : List String) :
    InjOnNames (renameIdent (freshRenaming (fun n => taken n || used.contains n)
      (fuel + used.length) xs)) (· ∈ used) := by
  have hT' : ∀ n, (taken n || used.contains n) = true → n ∈ T ++ used := fun n hn => by
    rcases Bool.or_eq_true_iff.1 hn with hn | hn
    · exact List.mem_append_left _ (hT n hn)
    · exact List.mem_append_right _ (List.contains_iff_mem.1 hn)
  obtain ⟨hnd, hu⟩ := freshRenaming_targets (fuel := fuel + used.length) hT'
    (by rw [List.length_append]; omega) xs
  exact fun x y hx hy => renameIdent_inj (a := x) (b := y) hnd hu (by simp [hx]) (by simp [hy])

/-- Renaming by no pairs keeps an identifier. -/
private theorem renameIdent_nil : renameIdent [] = id := funext fun x => by simp [renameIdent]

/-- Renaming by no pairs keeps a function. -/
private theorem renameFunc_nil (f : Function) : renameFunc [] f = f := by
  have he : ∀ e, renameExpr [] e = e := fun e => by
    rw [renameExpr, renameIdent_nil, Expression.mapFvarNames_id]
  have hp : (f.preconditions.map fun p => { p with expr := renameExpr [] p.expr }) =
      f.preconditions := (List.map_congr_left fun p _ => by rw [he]; rfl).trans (List.map_id _)
  have hi : (f.inputs.map fun (x, ty) => (renameIdent [] x, ty)) = f.inputs :=
    (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
  have he' : renameExpr [] = id := funext he
  unfold renameFunc
  rw [hp, hi, he', Option.map_id, List.map_id]
  rfl

/-- The function `renameFormals` gives, or the function itself when it gives none. -/
private abbrev renameFormalsD (taken : String → Bool) (fuel : Thunk Nat) (isFunc : String → Bool)
    (f : Function) : Function :=
  (renameDecl.renameFormals taken fuel isFunc f).getD f

/-- **`renameFormals` renames by a renaming injective on the function's variable names**, under
    the conditions of `injOnNames_freshRenaming`. -/
private theorem renameFormalsD_eq {taken : String → Bool} {fuel : Thunk Nat} {T : List String}
    (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get) (isFunc : String → Bool)
    (f : Function) : ∃ ren, renameFormalsD taken fuel isFunc f = renameFunc ren f ∧
      InjOnNames (renameIdent ren) (· ∈ funcVarNames f) := by
  unfold renameFormalsD renameDecl.renameFormals
  dsimp only
  split
  · exact ⟨[], (renameFunc_nil f).symm, fun x y _ _ h => h⟩
  · exact ⟨_, rfl, injOnNames_freshRenaming hT hfuel _ _⟩

/-- The parts of a renamed function that typing reads are those of the function, its name,
    recursion flag and attributes too, when its formals are distinct. -/
private theorem renameFormalsD_sig {taken : String → Bool} {fuel : Thunk Nat} {T : List String}
    (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get) (isFunc : String → Bool)
    {f : Function} (hnd : f.inputs.keys.Nodup) :
    vsig (renameFormalsD taken fuel isFunc f).toLFunc = vsig f.toLFunc ∧
      (renameFormalsD taken fuel isFunc f).name = f.name ∧
      (renameFormalsD taken fuel isFunc f).isRecursive = f.isRecursive ∧
      (renameFormalsD taken fuel isFunc f).attr = f.attr := by
  obtain ⟨ren, he, hinj⟩ := renameFormalsD_eq hT hfuel isFunc f
  rw [he]
  have hk : (renameFunc ren f).inputs.keys = f.inputs.keys.map (renameIdent ren) :=
    keys_renamePairs (ListMap.toList f.inputs)
  have hv : (renameFunc ren f).inputs.values = f.inputs.values :=
    values_renamePairs (ListMap.toList f.inputs)
  have hkn : ∀ x ∈ f.inputs.keys, x.name ∈ funcVarNames f := fun x hx =>
    List.mem_append_left _ (List.mem_map_of_mem hx)
  have hnd' : (renameFunc ren f).inputs.keys.Nodup := by
    rw [hk]
    exact List.pairwise_map.2 (hnd.imp_of_mem fun hx hy hne he =>
      hne (hinj _ _ (hkn _ hx) (hkn _ hy) he))
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [vsig, LFuncDefined.toLFunc, hv]
  exact congrArg (fun b => (f.name, f.typeArgs, f.inputs.values, f.output, f.isConstr, b))
    (by simp [hnd, hnd'])

/-- A renamed function stays typed, in a context with functions of the same type signatures. -/
private theorem renameFormalsD_typed {taken : String → Bool} {fuel : Thunk Nat}
    {T : List String} (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get)
    (isFunc : String → Bool) {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {f : Function} (hR : VSigCtx C F) (h : FuncWellTyped C [] f) :
    FuncWellTyped { C with functions := F } [] (renameFormalsD taken fuel isFunc f) := by
  obtain ⟨ren, he, hinj⟩ := renameFormalsD_eq hT hfuel isFunc f
  rw [he]
  exact h.renameFvars hinj hR fun _ hn => hn

/-- The stub of a function: its signature, without definitions. -/
private abbrev stubOf (f : Function) : LFunc CoreLParams :=
  { name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output }

/-- Functions whose parts that typing reads agree have stubs whose parts agree. -/
private theorem vsig_stubOf {f g : Function} (h : vsig g.toLFunc = vsig f.toLFunc) :
    vsig (stubOf g) = vsig (stubOf f) := by
  simp only [vsig, LFuncDefined.toLFunc, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial, h.2.2.2.2.2⟩

/-- A procedure declaration renamed: kept, or renamed by a renaming injective on its variable
    names. -/
private theorem renameDecl_proc {isFunc taken : String → Bool} {fuel : Thunk Nat}
    {T : List String} (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get)
    (q : Procedure) (md : MetaData Expression) :
    (renameDecl isFunc taken fuel (.proc q md)).getD (.proc q md) = .proc q md ∨
      ∃ ren, (renameDecl isFunc taken fuel (.proc q md)).getD (.proc q md) =
        .proc (renameProc ren q) md ∧ InjOnNames (renameIdent ren) (· ∈ procNames q) := by
  unfold renameDecl
  dsimp only
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl, injOnNames_freshRenaming hT hfuel _ _⟩

/-- A function declaration renamed is the declaration of the renamed function. -/
private theorem renameDecl_func (isFunc taken : String → Bool) (fuel : Thunk Nat) (f : Function)
    (md : MetaData Expression) :
    (renameDecl isFunc taken fuel (.func f md)).getD (.func f md) =
      .func (renameFormalsD taken fuel isFunc f) md := by
  simp only [renameDecl, renameFormalsD]
  cases renameDecl.renameFormals taken fuel isFunc f <;> rfl

/-- A recursive block renamed is the block of the renamed functions. -/
private theorem renameDecl_recFuncBlock (isFunc taken : String → Bool) (fuel : Thunk Nat)
    (fs : List Function) (md : MetaData Expression) :
    (renameDecl isFunc taken fuel (.recFuncBlock fs md)).getD (.recFuncBlock fs md) =
      .recFuncBlock (fs.map (renameFormalsD taken fuel isFunc)) md := by
  unfold renameDecl
  dsimp only
  split
  · rename_i hall
    simp only [Option.getD_none]
    congr 1
    refine ((List.map_congr_left fun f hf => ?_).trans (List.map_id fs)).symm
    have hn := List.all_eq_true.1 hall _ (List.mem_map_of_mem (f := fun f =>
      (renameDecl.renameFormals taken fuel isFunc f, f)) hf)
    simp only [Option.isNone_iff_eq_none] at hn
    simp only [renameFormalsD, hn, Option.getD_none, id]
  · simp only [Option.getD_some, List.map_map]
    rfl

/-- **A typed declaration stays typed renamed** (`ShadowingBinders.renameDecl`), from `C` to `C`
    with functions of the same type signatures, when the names the renaming avoids are among `T`,
    with fuel at least their number, and it is a procedure only without parameters, calls and
    control-flow graph body. -/
theorem DeclWellTyped.renameDecl {isFunc taken : String → Bool} {fuel : Thunk Nat}
    {T : List String} (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get)
    {P P' : Program} {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {d : Decl}
    (hR : VSigCtx C F)
    (hproc : ∀ q md, d = .proc q md →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = true) ∧
      (∀ g o, q.body ≠ .cfg g o) ∧ q.header.inputs = [] ∧ q.header.outputs = [])
    (h : DeclWellTyped P C [] d C') :
    ∃ F', DeclWellTyped P' { C with functions := F } []
      ((ShadowingBinders.renameDecl isFunc taken fuel d).getD d) { C' with functions := F' } ∧
      VSigCtx C' F' := by
  have hm := exprMapTyped_id_vsig hR
  have hnin : ∀ n, n ∉ C.functions → n ∉ F := fun n hn hF => hn ((hR.mem_iff n).2 hF)
  cases h with
  | type_con _ _ tc md hadd =>
    obtain ⟨hadd', hR'⟩ := hR.addKnownTypeWithError hadd
    exact ⟨F, .type_con _ _ _ _ _ hadd', hR'⟩
  | type_syn _ syn md hwf hnot hres =>
    exact ⟨F, .type_syn _ _ _ _ hwf hnot
      (ResolvedTyWF.of_knownTypes_contains (C := C) (C' := { C with functions := F })
        (fun _ hk => hk) hres), hR⟩
  | type_data _ _ block md hadd =>
    obtain ⟨F', hadd', hR'⟩ := hR.addMutualBlock hadd
    exact ⟨F', .type_data _ _ _ _ _ hadd', hR'⟩
  | ax _ a md he hv => exact ⟨F, .ax _ _ _ _ (hm.typed _ _ _ he) hv, hR⟩
  | lemma _ l md he hnd hv => exact ⟨F, .lemma _ _ _ _ (hm.typed _ _ _ he) hnd hv, hR⟩
  | distinct _ l es md hes hv =>
    obtain ⟨mty, hmty⟩ := hes
    exact ⟨F, .distinct _ _ _ _ _ ⟨mty, fun e he => hm.typed _ _ _ (hmty e he)⟩ hv, hR⟩
  | proc _ q md hp =>
    obtain ⟨hs, hg, hin, hout⟩ := hproc q md rfl
    rcases renameDecl_proc (isFunc := isFunc) hT hfuel q md with he | ⟨ren, he, hinj⟩ <;>
      rw [he]
    · exact ⟨F, .proc _ _ _ _ (Procedure.mapExprs_id q ▸ hp.exprMap hm hs hg), hR⟩
    · exact ⟨F, .proc _ _ _ _ (hp.renameFvars hinj hR hin hout hs hg fun _ hn => hn), hR⟩
  | func _ _ func md hnr hnotin hfwt hfe =>
    rw [renameDecl_func]
    obtain ⟨hv, hname, hrec, -⟩ := renameFormalsD_sig hT hfuel isFunc hfwt.inputsNodup
    obtain ⟨F', hfe', hR'⟩ := hR.extend_of_mem
      (ψ := fun _ => (renameFormalsD taken fuel isFunc func).toLFunc)
      (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact hv)
      (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact hnotin) hfe
    exact ⟨F', .func _ _ _ _ _ (by rw [hrec]; exact hnr) (by rw [hname]; exact hnin _ hnotin)
      (renameFormalsD_typed hT hfuel isFunc hR hfwt) hfe', hR'⟩
  | recFuncBlock Cstub _ _ funcs md stubs fullFuncs hne hnotin hinl hstubs hfull hstub hfe
      hfwt hrec =>
    subst hstubs hfull
    rw [renameDecl_recFuncBlock]
    classical
    have hsig := fun f (hf : f ∈ funcs) =>
      renameFormalsD_sig hT hfuel isFunc (hfwt f hf).inputsNodup
    have huniq : ∀ f ∈ funcs, ∀ f' ∈ funcs, f.name.name = f'.name.name → f = f' := by
      intro f hf f' hf' hn
      obtain ⟨g, hg, hgf⟩ := hfe.contains_new f.toLFunc (List.mem_map_of_mem hf)
      obtain ⟨g', hg', hgf'⟩ := hfe.contains_new f'.toLFunc (List.mem_map_of_mem hf')
      have hgg : g = g' := Option.some.inj (hg.symm.trans (hn ▸ hg'))
      exact congrArg LFuncG.toFunc (hgf.symm.trans (hgg.trans hgf'))
    let ψs : LFunc CoreLParams → LFunc CoreLParams := fun g =>
      if hg : ∃ f ∈ funcs, stubOf f = g then stubOf (renameFormalsD taken fuel isFunc hg.choose)
      else g
    have hψs : ∀ f ∈ funcs, ψs (stubOf f) = stubOf (renameFormalsD taken fuel isFunc f) := by
      intro f hf
      have hex : ∃ f' ∈ funcs, stubOf f' = stubOf f := ⟨f, hf, rfl⟩
      simp only [ψs, hex, ↓reduceDIte]
      obtain ⟨hc, hce⟩ := hex.choose_spec
      rw [huniq _ hc f hf (congrArg (fun g : LFunc CoreLParams => g.name.name) hce)]
    have hsmap : (funcs.map stubOf).map ψs =
        (funcs.map (renameFormalsD taken fuel isFunc)).map stubOf := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun f hf => hψs f hf
    have hfmap : (funcs.map (·.toLFunc)).map (fun g => (renameFormalsD taken fuel isFunc
        g.toFunc).toLFunc) = (funcs.map (renameFormalsD taken fuel isFunc)).map (·.toLFunc) := by
      rw [List.map_map, List.map_map]
      rfl
    obtain ⟨Fs, hstub', hRs⟩ := hR.extend_of_mem (ψ := ψs)
      (fun g hg => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
        rw [hψs f hf]
        exact vsig_stubOf (hsig f hf).1)
      (fun g hg => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
        exact hnotin f hf) hstub
    obtain ⟨F', hfe', hR'⟩ := hR.extend_of_mem
      (ψ := fun g => (renameFormalsD taken fuel isFunc g.toFunc).toLFunc)
      (fun g hg => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
        exact (hsig f hf).1)
      (fun g hg => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
        exact hnotin f hf) hfe
    rw [hsmap] at hstub'
    rw [hfmap] at hfe'
    refine ⟨F', .recFuncBlock _ _ _ _ _ _ _ _ (fun he => hne (List.map_eq_nil_iff.1 he))
      (fun f hf => ?_) (fun f hf => ?_) rfl rfl hstub' hfe' (fun f hf => ?_) (fun f hf => ?_),
      hR'⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rw [(hsig g hg).2.1]
      exact hnin _ (hnotin g hg)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rw [(hsig g hg).2.2.2]
      exact hinl g hg
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact renameFormalsD_typed hT hfuel isFunc hRs (hfwt g hg)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rw [(hsig g hg).2.2.1]
      exact hrec g hg


/-- **A typed declaration list stays typed renamed** (`DeclWellTyped.renameDecl`). -/
private theorem DeclsWellTyped.renameDecl {isFunc taken : String → Bool} {fuel : Thunk Nat}
    {T : List String} (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get)
    {P P' : Program} {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {ds : List Decl} (hR : VSigCtx C F)
    (hproc : ∀ q md, Decl.proc q md ∈ ds →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = true) ∧
      (∀ g o, q.body ≠ .cfg g o) ∧ q.header.inputs = [] ∧ q.header.outputs = [])
    (h : DeclsWellTyped P C [] ds C') :
    ∃ F', DeclsWellTyped P' { C with functions := F } []
      (ds.map fun d => (ShadowingBinders.renameDecl isFunc taken fuel d).getD d)
      { C' with functions := F' } := by
  generalize hts : ([] : TypeScopes) = ts at h
  induction h generalizing F with
  | nil => exact ⟨F, hts ▸ .nil _ _⟩
  | cons _ _ _ _ d ds hd _ ih =>
    subst hts
    obtain ⟨F₁, hd', hR₁⟩ := DeclWellTyped.renameDecl (P' := P') hT hfuel hR
      (fun q md hq => hproc q md (hq ▸ List.mem_cons_self)) hd
    obtain ⟨F', hds'⟩ := ih hR₁ (fun q md hq => hproc q md (List.mem_cons_of_mem _ hq)) rfl
    exact ⟨F', .cons _ _ _ _ _ _ hd' hds'⟩

/-- Renaming keeps a declaration's kind and names. -/
private theorem renameDecl_names {isFunc taken : String → Bool} {fuel : Thunk Nat}
    {T : List String} (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get)
    (d : Decl) :
    declNameKind ((ShadowingBinders.renameDecl isFunc taken fuel d).getD d) = declNameKind d ∧
      ((ShadowingBinders.renameDecl isFunc taken fuel d).getD d).names = d.names := by
  have hname : ∀ f, (renameFormalsD taken fuel isFunc f).name = f.name := fun f => by
    obtain ⟨ren, he, -⟩ := renameFormalsD_eq hT hfuel isFunc f
    rw [he]
    rfl
  cases d with
  | proc q md =>
    rcases renameDecl_proc (isFunc := isFunc) hT hfuel q md with he | ⟨ren, he, -⟩ <;>
      rw [he] <;> exact ⟨rfl, rfl⟩
  | func f md =>
    rw [renameDecl_func]
    exact ⟨rfl, congrArg (fun x => [x]) (hname f)⟩
  | recFuncBlock fs md =>
    rw [renameDecl_recFuncBlock]
    refine ⟨rfl, ?_⟩
    simp only [Decl.names, List.map_map]
    exact List.map_congr_left fun f _ => hname f
  | _ => exact ⟨rfl, rfl⟩

/-- **A typed program stays typed with its declarations renamed** (`DeclWellTyped.renameDecl`),
    from `C` to `C` with functions of the same type signatures, when its procedures have no
    parameter, call or control-flow graph body. -/
theorem programWellTyped_renameDecl {isFunc taken : String → Bool} {fuel : Thunk Nat}
    {T : List String} (hT : ∀ n, taken n = true → n ∈ T) (hfuel : T.length ≤ fuel.get)
    {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {p : Program}
    (hR : VSigCtx C F)
    (hproc : ∀ q md, Decl.proc q md ∈ p.decls →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = true) ∧
      (∀ g o, q.body ≠ .cfg g o) ∧ q.header.inputs = [] ∧ q.header.outputs = [])
    (h : ProgramWellTyped C [] p) :
    ProgramWellTyped { C with functions := F } []
      { p with decls := p.decls.map fun d =>
        (ShadowingBinders.renameDecl isFunc taken fuel d).getD d } := by
  obtain ⟨hnd, C', hds⟩ := h
  refine ⟨fun k => ?_, ?_⟩
  · have he : programNamesOfKind { p with decls := p.decls.map fun d =>
        (ShadowingBinders.renameDecl isFunc taken fuel d).getD d } k =
        programNamesOfKind p k := by
      simp only [programNamesOfKind, List.filter_map, List.flatMap_map, Function.comp_def,
        (renameDecl_names hT hfuel _).1, (renameDecl_names hT hfuel _).2]
    rw [he]
    exact hnd k
  · obtain ⟨F', hds'⟩ := DeclsWellTyped.renameDecl hT hfuel hR hproc hds
    exact ⟨_, hds'⟩

/-- Pairing the images of a list with it and taking each image or else its source is taking
    each image or else its source. -/
private theorem map_zip_getD {α : Type} (f : α → Option α) (l : List α) :
    ((l.map f).zip l).map (fun (d', d) => d'.getD d) = l.map fun d => (f d).getD d := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

end Core.TypeSpec

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec ShadowingBinders

/-- A run of `separateVarNamesPipelinePhase` leaves the state as it is and gives the renamed
    program, or the program itself when nothing needs renaming. -/
private theorem separateVarNamesPipelinePhase_ok (p : Program)
    (s : Transform.CoreTransformState) :
    (separateVarNamesPipelinePhase.transform p).run s =
      (.ok (match p.renameShadowingBinders (fun n => decide (n ∈ s.factory))
          s.factory.toArray.size with
        | some p' => (true, p')
        | none => (false, p)), s) :=
  (rfl)

/-- Closing the procedures of a declaration list headed by no procedure keeps its head. -/
private theorem closeProcs_cons_of_ne {vs : CoreIdent → @LMonoTySignature Unit} {d : Decl}
    (hd : ∀ q md, d ≠ .proc q md) (ds : List Decl) :
    (closeProcs vs { decls := d :: ds }).decls = d :: (closeProcs vs { decls := ds }).decls := by
  cases d <;> first | rfl | exact absurd rfl (hd _ _)

/-- **A typed declaration list, with its procedures closed over `vs`, stays typed renamed**
    (`ShadowingBinders.renameDecl`) with its procedures closed over `vs'`, from `C` to `C` with
    functions of the same type signatures, when its procedures have no parameter, call or
    control-flow graph body and `vs'` gives for each procedure's name the variables `vs` gives,
    renamed as the procedure, among those whose names the procedure mentions, when the
    procedure is renamed. -/
private theorem DeclsWellTyped.renameDecl_closed {isFunc taken : String → Bool}
    {fuel : Thunk Nat} {T : List String} (hT : ∀ n, taken n = Bool.true → n ∈ T)
    (hfuel : T.length ≤ fuel.get) {P P' : Program} {C C' : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} {vs vs' : CoreIdent → @LMonoTySignature Unit}
    {ds : List Decl} (hR : VSigCtx C F)
    (hproc : ∀ q md, Decl.proc q md ∈ ds →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = Bool.true) ∧
      (∀ g o, q.body ≠ .cfg g o) ∧ q.header.inputs = [] ∧ q.header.outputs = [])
    (hvs : ∀ q md, Decl.proc q md ∈ ds →
      vs' q.header.name = if ((procBinders q).filter isFunc).eraseDups.isEmpty then
        vs q.header.name else renameSig (freshRenaming
          (fun n => taken n || (procNames q).contains n) (fuel.get + (procNames q).length)
          ((procBinders q).filter isFunc).eraseDups)
          ((vs q.header.name).filter fun p => decide (p.1.name ∈ procNames q)))
    (h : DeclsWellTyped P C [] (closeProcs vs { decls := ds }).decls C') :
    ∃ F', DeclsWellTyped P' { C with functions := F } []
      (closeProcs vs' { decls := ds.map fun d => (renameDecl isFunc taken fuel d).getD d }).decls
      { C' with functions := F' } := by
  induction ds generalizing C F with
  | nil => cases h; exact ⟨F, .nil _ _⟩
  | cons d ds ih =>
    have hrest := fun q md (hq : Decl.proc q md ∈ ds) => hproc q md (List.mem_cons_of_mem _ hq)
    have hvrest := fun q md (hq : Decl.proc q md ∈ ds) => hvs q md (List.mem_cons_of_mem _ hq)
    by_cases hdp : ∃ q md, d = .proc q md
    · obtain ⟨q, md, rfl⟩ := hdp
      obtain ⟨hs, hg, hin, hout⟩ := hproc q md List.mem_cons_self
      have hv := hvs q md List.mem_cons_self
      change DeclsWellTyped P C [] (.proc { q with header := { q.header with
        outputs := q.header.outputs ++ vs q.header.name } } md ::
          (closeProcs vs { decls := ds }).decls) C' at h
      obtain ⟨⟩ | ⟨_, _, _, _, _, _, hd, hds⟩ := h
      cases hd with | proc _ _ _ hp => ?_
      obtain ⟨F', hds'⟩ := ih hR hrest hvrest hds
      rw [List.map_cons]
      have hr : (renameDecl isFunc taken fuel (.proc q md)).getD (.proc q md) =
          if ((procBinders q).filter isFunc).eraseDups.isEmpty then .proc q md else
            .proc (renameProc (freshRenaming (fun n => taken n || (procNames q).contains n)
              (fuel.get + (procNames q).length) ((procBinders q).filter isFunc).eraseDups) q)
              md := by
        unfold renameDecl
        dsimp only
        split <;> rfl
      rw [hr]
      by_cases hc : ((procBinders q).filter isFunc).eraseDups.isEmpty
      · rw [ite_eq_left hc] at hv ⊢
        refine ⟨F', .cons _ _ _ _ _ _ (.proc _ _ _ _ ?_) hds'⟩
        rw [hv]
        have hq := ProcWellTyped.exprMap (P' := P') (proc := { q with header := { q.header with
          outputs := q.header.outputs ++ vs q.header.name } }) (exprMapTyped_id_vsig hR) hs hg hp
        rwa [Procedure.mapExprs_id] at hq
      · rw [ite_eq_right hc] at hv ⊢
        refine ⟨F', .cons _ _ _ _ _ _ (.proc _ _ _ _ ?_) hds'⟩
        rw [show vs' (renameProc _ q).header.name = vs' q.header.name from rfl, hv]
        exact TypeSpec.ProcWellTyped.renameFvars_closed (injOnNames_freshRenaming hT hfuel _ _)
          hR hin hout hs hg hp
    · have hnp : ∀ q md, d ≠ .proc q md := fun q md he => hdp ⟨q, md, he⟩
      rw [closeProcs_cons_of_ne hnp] at h
      obtain ⟨⟩ | ⟨_, _, _, _, _, _, hd, hds⟩ := h
      obtain ⟨F₁, hd', hR₁⟩ := DeclWellTyped.renameDecl (P' := P') hT hfuel hR
        (fun q md hq => absurd hq (hnp q md)) hd
      obtain ⟨F', hds'⟩ := ih hR₁ hrest hvrest hds
      have hnp' : ∀ q md, (renameDecl isFunc taken fuel d).getD d ≠ .proc q md := by
        intro q md he
        cases d with
        | proc q0 md0 => exact hnp q0 md0 rfl
        | func f md0 => rw [renameDecl_func] at he; cases he
        | recFuncBlock fs md0 => rw [renameDecl_recFuncBlock] at he; cases he
        | _ => cases he
      rw [List.map_cons, closeProcs_cons_of_ne hnp']
      exact ⟨F', .cons _ _ _ _ _ _ hd' hds'⟩

/-- **A typed program, with its procedures closed over some variables, stays typed with its
    declarations renamed** (`ShadowingBinders.renameDecl`), with its procedures closed over some
    variables, from `C` to `C` with functions of the same type signatures, when its procedures
    have no parameter, call or control-flow graph body. -/
theorem programWellTyped_renameDecl_closed {isFunc taken : String → Bool} {fuel : Thunk Nat}
    {T : List String} (hT : ∀ n, taken n = Bool.true → n ∈ T) (hfuel : T.length ≤ fuel.get)
    {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {p : Program}
    {vs : CoreIdent → @LMonoTySignature Unit} (hR : VSigCtx C F)
    (hproc : ∀ q md, Decl.proc q md ∈ p.decls →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = Bool.true) ∧
      (∀ g o, q.body ≠ .cfg g o) ∧ q.header.inputs = [] ∧ q.header.outputs = [])
    (h : ProgramWellTyped C [] (closeProcs vs p)) :
    ∃ vs', ProgramWellTyped { C with functions := F } []
      (closeProcs vs' { p with decls := p.decls.map fun d =>
        (renameDecl isFunc taken fuel d).getD d }) := by
  obtain ⟨hnd, C', hds⟩ := h
  have hnd' : ((p.decls.filter fun d => d.kind == DeclKind.proc).flatMap Decl.names).Nodup := by
    have hk := hnd .proc
    rw [programNamesOfKind_closeProcs, programNamesOfKind,
      List.filter_congr (q := fun d => d.kind == DeclKind.proc) fun d _ => by
        cases d <;> rfl] at hk
    exact hk
  let vs' : CoreIdent → @LMonoTySignature Unit := fun n =>
    match Program.Procedure.find? { decls := p.decls } n with
    | some q => if ((procBinders q).filter isFunc).eraseDups.isEmpty then vs q.header.name
      else renameSig (freshRenaming (fun n => taken n || (procNames q).contains n)
        (fuel.get + (procNames q).length) ((procBinders q).filter isFunc).eraseDups)
        ((vs q.header.name).filter fun p => decide (p.1.name ∈ procNames q))
    | none => []
  refine ⟨vs', fun k => ?_, ?_⟩
  · rw [programNamesOfKind_closeProcs]
    have he : programNamesOfKind { p with decls := p.decls.map fun d =>
        (ShadowingBinders.renameDecl isFunc taken fuel d).getD d } k =
        programNamesOfKind p k := by
      simp only [programNamesOfKind, List.filter_map, List.flatMap_map, Function.comp_def,
        (renameDecl_names hT hfuel _).1, (renameDecl_names hT hfuel _).2]
    rw [he, ← programNamesOfKind_closeProcs vs]
    exact hnd k
  · obtain ⟨F', hds'⟩ := DeclsWellTyped.renameDecl_closed (P' := closeProcs vs' { p with
      decls := p.decls.map fun d => (renameDecl isFunc taken fuel d).getD d }) (vs' := vs')
      (isFunc := isFunc) hT hfuel hR hproc (fun q md hq => by
        simp only [vs', Program.Procedure.find?_of_mem_of_procNames_nodup _ q md hnd' hq]) hds
    exact ⟨_, hds'⟩

/-- **`separateVarNames` keeps the program, with each procedure closed over some variables, well
    typed over the state**, from `Inv .lifted`: the phase leaves the state's factory as it is and
    renames, in each declaration, the variables named like a function to fresh names
    (`Program.renameShadowingBinders`). The fresh names of a declaration are distinct and apart
    from every name it mentions (`ShadowingBinders.freshRenaming_targets`), so the renaming is
    injective on them and keeps the declaration typed; procedures have no parameter, call or
    control-flow graph body. The statement leaves the variables existential, as `Inv .final`
    does; the proof closes each procedure over the renamed variables among those it is closed
    over in the input (`programWellTyped_renameDecl_closed`). -/
theorem separateVarNames_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .lifted s p)
    (hr : separateVarNamesPipelinePhase.Runs s p s' p') :
    ∃ vs, TypedOverState s' (closeProcs vs p') := by
  obtain ⟨vs, ⟨C, hK, hO, hD, hW⟩, hF⟩ := hi.closedTyped
  obtain ⟨-, -, -, hcfg, hnc, -, -, -, -, -, -, -, -, -, hnp, -⟩ := hi
  obtain ⟨b, h⟩ := hr
  have h0 := (separateVarNamesPipelinePhase_ok p s).symm.trans h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h0
  replace h1 := Except.ok.inj h1
  have hproc : ∀ q md, Decl.proc q md ∈ p.decls →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = Bool.true) ∧
      (∀ g o, q.body ≠ .cfg g o) ∧ q.header.inputs = [] ∧ q.header.outputs = [] :=
    fun q md hq => ⟨fun ss o hb => Program.allStatements_of_proc hnc hq hb, fun g o hb => by
      have hc := List.all_eq_true.1 hcfg _ hq
      simp [Decl.isStructuredOrNonProc, hb, Imperative.Body.isCfg, Except.isOk,
        Except.toBool] at hc, hnp q md hq⟩
  split at h1
  · rename_i q hq
    obtain ⟨-, rfl⟩ := Prod.mk.inj h1
    unfold Program.renameShadowingBinders at hq
    dsimp only at hq
    split at hq
    · cases hq
    · cases hq
      rw [map_zip_getD]
      refine (programWellTyped_renameDecl_closed (C := { C with functions := s.factory })
        (F := s.factory) (T := s.factory.toArray.toList.map (·.name.name) ++
          (Std.HashSet.ofList p.takenNamesAndFuncs).toList)
        (fun n hn => ?_) ?_ (fun n => rfl) hproc hW).imp fun _ hW' => ⟨⟨C, hK, hO, hD, hW'⟩, hF⟩
      · rcases Bool.or_eq_true_iff.1 hn with hn | hn
        · have hm : n ∈ s.factory := of_decide_eq_true hn
          exact List.mem_append_left _ (List.mem_map.2 ⟨_, Array.mem_toList_iff.2
            (Lambda.FactoryG.getElem_mem_toArray _ _ hm),
            Lambda.FactoryG.getElem?_name (Lambda.FactoryG.getElem?_of_mem hm)⟩)
        · exact List.mem_append_right _
            (Std.HashSet.mem_toList.2 (Std.HashSet.contains_iff_mem.1 hn))
      · show _ ≤ s.factory.toArray.size + (Std.HashSet.ofList p.takenNamesAndFuncs).size
        rw [List.length_append, List.length_map, Array.length_toList, Std.HashSet.length_toList]
        exact Nat.le_refl _
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h1
    exact ⟨vs, ⟨C, hK, hO, hD, hW⟩, hF⟩

end Core.Specification.Analysis.WPPipeline

end -- public section
