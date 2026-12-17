/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.Program
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
public import Strata.DL.Lambda.LConstData
public import Strata.DL.Lambda.FactoryWF
public import Strata.DL.Lambda.Denote.InterpSubstOpaque
import Strata.DL.Lambda.TypeFactorySubstOpaqueProps
import Strata.DL.Lambda.TypeFactoryElimProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.FactoryWFProps
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import Strata.DL.Lambda.Denote.LConstDataProps
import all Strata.Languages.Core.Typing.Props.ProgramTypeProps
import all Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.LExprTypeEnv
import Strata.Languages.Core.FactoryWF
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.FactoryEvalSoundWF
import Strata.Util.HMap
import Strata.DL.Lambda.LExprProps
import Strata.DL.Lambda.LSortProps
import Strata.Util.HMapsProps
import Strata.Util.ListMapProps
import Strata.DL.Lambda.LTyProps
import Strata.Languages.Core.ProgramProps

/-! # The functions visible at a procedure of a well-typed program

The factory visible at the entry of a procedure (`Program.factoryBeforeProcedure`) holds the
functions of a base factory (Core's built-ins by default), the functions the program declares
before the procedure, and the functions generated for the datatypes it declares before the
procedure. When the program is well typed
(`ProgramWellTyped`), every one of them meets the conditions of reading a model through a
substitution of sorts for opaque types (`Lambda.FactoryG.SubstOpaqueOK`) that do not mention the
substitution:

* `factoryBeforeProcedure_constr`: a constructor returns its datatype applied to its type
  arguments and has a well-formed signature;
* `factoryBeforeProcedure_body`, in empty variable scopes: a body has well-typed constants and
  reads each free variable at its parameter's type, with distinct parameter names;
* `factoryBeforeProcedure_axioms`: an axiom has well-typed constants and reads each free-variable
  name at one type;
* `factoryBeforeProcedure_eval`, in a context registering `arrow`: a concrete evaluator
  commutes with substituting sorts for opaque types and with renaming free variables, and keeps
  datatype values naming constructors.

The base factory is assumed like Core's built-ins (`BuiltinLikeFactory`, which
`BuiltinLikeFactory.core` proves of `Core.Factory`): it has no body, closed,
well-typed axioms, and evaluators with the properties above. Core's built-ins are also no
constructors (`coreFactory_notConstr`) and have axioms well typed at `bool`
(`coreFactory_axioms_hasTypeA`). A function the
program declares is no constructor (`FuncWellTyped.notConstr`), has no evaluator, and has a
body and axioms typed over its parameters; when monomorphic and typed in global scopes that bind
nothing, it is well formed (`lfuncWF_of_funcWellTyped`). The functions generated for a datatype block are
covered by `Lambda.genBlockFactory_eval` and its companions, given that no datatype is named
like the type of functions, which type checking ensures when `arrow` is a registered type.

The conditions that mention the substitution `σ` (it leaves the signatures, bodies and axioms
alone, and keeps the sorts of their constants) follow when `σ` maps no type name the factory
mentions; `factoryBeforeProcedure_substOpaqueOK` assembles the whole `SubstOpaqueOK σ` from that. -/

namespace Core
namespace TypeSpec

open Lambda

public section

/-! ## Where the functions come from -/

/-- A function a declaration contributes is a function it declares, or a function generated
    for the datatype block it declares. -/
private theorem declFns_cases {d : Decl} {g : LFunc CoreLParams} (h : g ∈ declFns d) :
    (∃ f md, d = .func f md ∧ g = f.toLFunc) ∨
    (∃ fs md, d = .recFuncBlock fs md ∧ ∃ f ∈ fs, g = f.toLFunc) ∨
    (∃ block md, ∃ fac : Lambda.Factory CoreLParams, d = .type (.data block) md ∧
      genBlockFactory (T := CoreLParams) block = .ok fac ∧ g ∈ fac.toArray) := by
  cases d with
  | func f md => exact .inl ⟨f, md, rfl, List.mem_singleton.mp h⟩
  | recFuncBlock fs md =>
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact .inr (.inl ⟨fs, md, rfl, f, hf, rfl⟩)
  | type t md =>
    cases t with
    | data block =>
      simp only [declFns] at h
      split at h
      · rename_i fac hfac
        exact .inr (.inr ⟨block, md, fac, rfl, hfac, Array.mem_toList_iff.mp h⟩)
      · cases h
    | _ => cases h
  | _ => cases h

/-- Every declaration of a well-typed declaration list is typed, in a context whose registered
    types extend those of the list's starting context. -/
theorem DeclsWellTyped.mem_typed {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C') :
    ∀ d ∈ ds, ∃ C₀ C₁, KnownTypesExtends C.knownTypes C₀.knownTypes ∧
      DeclWellTyped P C₀ ts d C₁ := by
  induction h with
  | nil => intro d hd; cases hd
  | cons C₀ C₁ C₂ ts d ds hd _ ih =>
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact ⟨C₀, C₁, KnownTypesExtends.refl _, hd⟩
    · obtain ⟨C₃, C₄, hext, h⟩ := ih d' hd'
      exact ⟨C₃, C₄, (DeclWellTyped.contextExtends hd).2.trans hext, h⟩

/-- Every declaration before a procedure of a well-typed program contributes functions that the
    typing describes: the contributing declaration is typed in a context registering `arrow`
    when the program's context does. -/
private theorem contributes_typed {C : LContext CoreLParams} {ts : TypeScopes} {p : Program}
    (hW : ProgramWellTyped C ts p) {n : String} {d : Decl}
    (hd : d ∈ p.declsBeforeProcedure n) :
    ∃ C₀ C₁, KnownTypesExtends C.knownTypes C₀.knownTypes ∧ DeclWellTyped p C₀ ts d C₁ := by
  obtain ⟨-, C', hds⟩ := hW
  exact DeclsWellTyped.mem_typed hds d (((List.takeWhile_sublist _).subset hd))

/-! ## Core's built-ins -/

/-- `arrow` is a registered type of Core. -/
private theorem knownTypes_containsName_arrow : Core.KnownTypes.containsName "arrow" = true := by
  simp only [KnownTypes.containsName, Core.KnownTypes, makeKnownTypes, Std.HashMap.contains_ofList]
  decide +kernel

/-- A table extending another registers every name the other does. -/
private theorem containsName_of_extends {ks ks' : Lambda.KnownTypes} (h : KnownTypesExtends ks ks')
    {x : String} (hx : ks.containsName x = true) : ks'.containsName x = true := by
  have hmem := (KnownTypes.containsName_eq_true_iff_mem _ _).mp hx
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hmem)
  exact (KnownTypes.containsName_eq_true_iff_mem _ _).mpr
    (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [h _ _ ha]; rfl))

/-- A table whose registered types extend Core's registers `arrow`. -/
theorem containsName_arrow_of_extends {ks : Lambda.KnownTypes}
    (h : KnownTypesExtends Core.KnownTypes ks) : ks.containsName "arrow" = true :=
  containsName_of_extends h knownTypes_containsName_arrow

/-! ## The functions a program declares -/

/-- The free variables of an expression typed over the formals of a function, in empty outer
    scopes, are the formals at their types. -/
private theorem fvar_of_funcScopes {C : LContext CoreLParams} {ts : TypeScopes}
    (hts : ∀ x, ts.find? x = none) {func : Function} {e : Expression.Expr} {mty : LMonoTy}
    (he : ExprWellTyped C (funcScopes ts func) e mty) {x : CoreIdent} {ty : LMonoTy}
    (hx : (x, some ty) ∈ e.freeVars) : (x, ty) ∈ func.inputs.toList := by
  have h := he.2.2.fvarsDeclared x ty hx
  simp only [funcScopes, Strata.Util.HMaps.find?_push, hts, Option.or_none] at h
  have hm := Strata.Util.HMap.mem_of_find?_ofList h
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq, LTy.forAll.injEq, true_and] at hqe
  obtain ⟨rfl, rfl⟩ := hqe
  exact hq

/-- The body of a function a program declares, in empty outer variable scopes, has well-typed
    constants and reads each free variable at its parameter's type, with distinct parameter
    names. -/
private theorem funcWellTyped_body {C : LContext CoreLParams} {ts : TypeScopes}
    (hts : ∀ x, ts.find? x = none) {func : Function} (h : FuncWellTyped C ts func) :
    ∀ body, func.toLFunc.body = some body →
      (∀ k ∈ body.getConsts, k.wt = true) ∧
      (∀ x ty, (x, some ty) ∈ body.freeVars → (x, ty) ∈ func.toLFunc.inputs.toList) ∧
      (func.toLFunc.inputs.toList.map (·.1)).Nodup := by
  intro body hb
  have hbt := h.bodyTyped body hb
  refine ⟨hbt.1.consts_wt, fun x ty hx => fvar_of_funcScopes hts hbt hx, ?_⟩
  have hnd := h.inputsNodup
  rw [ListMap.keys_eq_map_fst] at hnd
  exact hnd

/-- The axioms of a function a program declares have well-typed constants and read each
    free-variable name at one type. -/
private theorem funcWellTyped_axioms {C : LContext CoreLParams} {ts : TypeScopes}
    {func : Function} (h : FuncWellTyped C ts func) :
    ∀ ax ∈ func.toLFunc.axioms, (∀ k ∈ ax.getConsts, k.wt = true) ∧
      ∀ x t₁ t₂, (x, some t₁) ∈ ax.freeVars → (x, some t₂) ∈ ax.freeVars → t₁ = t₂ := by
  intro ax hax
  have hat := h.axiomsTyped ax hax
  refine ⟨hat.1.consts_wt, fun x t₁ t₂ h₁ h₂ => ?_⟩
  have e₁ := hat.2.2.fvarsDeclared x t₁ h₁
  have e₂ := hat.2.2.fvarsDeclared x t₂ h₂
  rw [e₁] at e₂
  simpa using e₂

/-! ## The functions generated for a datatype block -/

/-- A datatype block a context accepts generates its functions, each well formed; when the
    context registers `arrow`, no datatype of the block is named like it. -/
private theorem data_facts {C₀ C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    (hadd : C₀.addMutualBlock block = .ok C₁) {fac : Lambda.Factory CoreLParams}
    (hgen : genBlockFactory (T := CoreLParams) block = .ok fac) :
    (∀ g ∈ fac.toArray, LFuncWF g) ∧
      (C₀.knownTypes.containsName "arrow" = true → NoArrowDatatype block) := by
  obtain ⟨fac', hgen', hwf⟩ := LContext.addMutualBlock_genBlockFactory_wf hadd
  rw [hgen] at hgen'
  cases hgen'
  obtain ⟨hfresh, -⟩ := LContext.addMutualBlock_ok_eq C₀ C₁ block hadd
  exact ⟨hwf, fun harrow d hd hname => hfresh d hd (hname ▸ harrow)⟩

/-! ## The base factory -/

/-- **The functions of `F` are like Core's built-ins** for reading a model through a
    substitution of sorts for opaque types: none has a body, their axioms
    are closed with well-typed constants, and their concrete evaluators commute with
    substituting sorts for opaque types and with renaming free variables, and keep datatype
    values naming constructors. A program's declarations extend such a factory
    (`Program.factoryBeforeProcedure`'s `base`). That its functions are no constructors is a
    separate premise, which a well-formed factory of a pipeline state gives
    (`Core.Specification.StateFactoryWF.notConstr`). -/
structure BuiltinLikeFactory (F : Lambda.Factory CoreLParams) : Prop where
  noBody : ∀ f ∈ F.toArray, f.body = none
  axioms : ∀ f ∈ F.toArray, ∀ ax ∈ f.axioms, (∀ k ∈ ax.getConsts, k.wt = true) ∧ ax.freeVars = []
  eval : ∀ f ∈ F.toArray, f.ConcreteEvalNatural ∧ f.ConcreteEvalRenames ∧ f.EvalKeepsCtorsIn

/-- No function of Core's built-ins is a constructor. -/
theorem coreFactory_notConstr : ∀ f ∈ Core.Factory.toArray, f.isConstr = false :=
  FactoryInterpModel.all_not_constr

/-- The axioms of Core's built-ins are well typed. -/
theorem coreFactory_axioms_hasTypeA :
    ∀ f ∈ Core.Factory.toArray, ∀ ax ∈ f.axioms, ax.HasTypeA [] .bool := by
  intro f hf ax hax
  obtain ⟨hmem, heq⟩ := Lambda.FactoryG.mem_name_eq_getElem hf rfl
  exact Core.factory_axioms_wellTyped _ hmem ax (by rw [heq]; exact hax)

/-- **`Core.Factory` is a `BuiltinLikeFactory`**: none of its functions has a body, their axioms
    are closed with well-typed constants, and their concrete evaluators commute with substituting
    sorts for opaque types and with renaming free variables, and keep datatype values naming
    constructors. -/
theorem BuiltinLikeFactory.core : BuiltinLikeFactory Core.Factory where
  noBody f hf := FactoryInterpModel.all_bodies_none f hf
  axioms f hf ax hax :=
    ⟨(coreFactory_axioms_hasTypeA f hf ax hax).consts_wt,
      Core.Factory_axioms_closed f hf ax hax⟩
  eval f hf := ⟨Core.Factory_concreteEvalNatural f hf, Core.Factory_concreteEvalRenames f hf,
    Core.Factory_evalKeepsCtorsIn f hf⟩

/-! ## The functions visible at a procedure -/

variable {C : LContext CoreLParams} {ts : TypeScopes} {p : Program} {n : String}
  {base : Lambda.Factory CoreLParams}

/-- A function visible at a procedure of a well-typed program is one of Core's built-ins, a
    function the program declares (typed by `FuncWellTyped`), or a function generated for a
    datatype block the program declares, in a context whose registered types extend the
    program's starting context's. -/
private theorem mem_factoryBeforeProcedure (hW : ProgramWellTyped C ts p)
    {f : LFunc CoreLParams} (hf : f ∈ (p.factoryBeforeProcedure n base).toArray) :
    f ∈ base.toArray ∨
    (∃ (C₀ : LContext CoreLParams) (g : Function), FuncWellTyped C₀ ts g ∧ f = g.toLFunc) ∨
    (∃ (C₀ C₁ : LContext CoreLParams) (block : MutualDatatype Unit),
      ∃ fac : Lambda.Factory CoreLParams,
      KnownTypesExtends C.knownTypes C₀.knownTypes ∧ C₀.addMutualBlock block = .ok C₁ ∧
      genBlockFactory (T := CoreLParams) block = .ok fac ∧ f ∈ fac.toArray) := by
  rcases mem_foldl_addToRuntimeFactory _ _ f hf with hcore | ⟨d, hd, hcon⟩
  · exact .inl hcore
  obtain ⟨C₀, C₁, hext, hdt⟩ := contributes_typed hW hd
  rcases declFns_cases hcon with ⟨g, md, rfl, rfl⟩ | ⟨fs, md, rfl, g, hg, rfl⟩ |
    ⟨block, md, fac, rfl, hgen, hmem⟩
  · cases hdt with
    | func _ _ _ _ _ _ hft _ => exact .inr (.inl ⟨C₀, g, hft, rfl⟩)
  · cases hdt with
    | recFuncBlock _ _ _ _ _ _ _ _ _ _ _ _ _ _ hft _ =>
      exact .inr (.inl ⟨_, g, hft g hg, rfl⟩)
  · cases hdt with
    | type_data _ _ _ _ hadd => exact .inr (.inr ⟨C₀, C₁, block, fac, hext, hadd, hgen, hmem⟩)

/-- **Every constructor visible at a procedure** of a well-typed program returns its datatype
    applied to its type arguments and has a well-formed signature: Core's built-ins and the
    functions the program declares are no constructors, and the generated constructors are. -/
theorem factoryBeforeProcedure_constr (hW : ProgramWellTyped C ts p)
    (hnc : ∀ f ∈ base.toArray, f.isConstr = false) :
    ∀ f ∈ (p.factoryBeforeProcedure n base).toArray, f.isConstr = true →
      (∃ D, f.output = .tcons D (f.typeArgs.map .ftvar)) ∧ LFuncSigWF f := by
  intro f hf hc
  rcases mem_factoryBeforeProcedure hW hf with hcore | ⟨C₀, g, hft, rfl⟩ |
    ⟨C₀, C₁, block, fac, -, hadd, hgen, hmem⟩
  · exact absurd hc (by rw [hnc f hcore]; decide)
  · exact absurd hc (by rw [show g.toLFunc.isConstr = g.isConstr from rfl, hft.notConstr]; decide)
  · exact ⟨genBlockFactory_constr_shape hgen f hmem hc, ((data_facts hadd hgen).1 f hmem).toSig⟩

/-- **Every body visible at a procedure** of a program well typed in empty variable scopes has
    well-typed constants and reads each free variable at its parameter's type, with distinct
    parameter names: Core's built-ins have no body, a function the program declares has its
    body typed over its parameters, and a generated tester reads its one parameter. -/
theorem factoryBeforeProcedure_body (hW : ProgramWellTyped C ts p) (hts : ∀ x, ts.find? x = none)
    (hbase : BuiltinLikeFactory base) :
    ∀ f ∈ (p.factoryBeforeProcedure n base).toArray, ∀ body, f.body = some body →
      (∀ k ∈ body.getConsts, k.wt = true) ∧
      (∀ x ty, (x, some ty) ∈ body.freeVars → (x, ty) ∈ f.inputs.toList) ∧
      (f.inputs.toList.map (·.1)).Nodup := by
  intro f hf body hb
  rcases mem_factoryBeforeProcedure hW hf with hcore | ⟨C₀, g, hft, rfl⟩ |
    ⟨C₀, C₁, block, fac, -, -, hgen, hmem⟩
  · exact absurd hb (by rw [hbase.noBody f hcore]; simp)
  · exact funcWellTyped_body hts hft body hb
  · exact genBlockFactory_body hgen f hmem body hb

/-- **Every axiom visible at a procedure** of a well-typed program has well-typed constants and
    reads each free-variable name at one type: Core's axioms are closed and well typed, a
    function the program declares has its axioms typed over its parameters, and the generated
    functions have no axioms. -/
theorem factoryBeforeProcedure_axioms (hW : ProgramWellTyped C ts p)
    (hbase : BuiltinLikeFactory base) :
    ∀ f ∈ (p.factoryBeforeProcedure n base).toArray, ∀ ax ∈ f.axioms,
      (∀ k ∈ ax.getConsts, k.wt = true) ∧
      ∀ x t₁ t₂, (x, some t₁) ∈ ax.freeVars → (x, some t₂) ∈ ax.freeVars → t₁ = t₂ := by
  intro f hf ax hax
  rcases mem_factoryBeforeProcedure hW hf with hcore | ⟨C₀, g, hft, rfl⟩ |
    ⟨C₀, C₁, block, fac, -, -, hgen, hmem⟩
  · obtain ⟨hwt, hclosed⟩ := hbase.axioms f hcore ax hax
    exact ⟨hwt, fun x t₁ _ h₁ _ => by rw [hclosed] at h₁; cases h₁⟩
  · exact funcWellTyped_axioms hft ax hax
  · rw [genBlockFactory_axioms hgen f hmem] at hax
    cases hax

/-- **Every concrete evaluator visible at a procedure** of a well-typed program, in a context
    registering `arrow`, commutes with substituting sorts for opaque types and with renaming
    free variables, and keeps datatype values naming constructors of any factory: Core's
    evaluators do, a function the program declares has none, and the generated functions do,
    the context ruling out a datatype named like the type of functions. -/
theorem factoryBeforeProcedure_eval (hW : ProgramWellTyped C ts p)
    (harrow : C.knownTypes.containsName "arrow" = true) (hbase : BuiltinLikeFactory base) :
    ∀ f ∈ (p.factoryBeforeProcedure n base).toArray,
      f.ConcreteEvalNatural ∧ f.ConcreteEvalRenames ∧ f.EvalKeepsCtorsIn := by
  intro f hf
  rcases mem_factoryBeforeProcedure hW hf with hcore | ⟨C₀, g, hft, rfl⟩ |
    ⟨C₀, C₁, block, fac, hext, hadd, hgen, hmem⟩
  · exact hbase.eval f hcore
  · exact ⟨.of_none rfl, .of_none rfl, .of_none rfl⟩
  · exact genBlockFactory_eval hgen
      ((data_facts hadd hgen).2 (containsName_of_extends hext harrow)) f hmem

/-! ## Reading a model through a substitution -/

/-- **The factory visible at a procedure meets the premises of reading a model through `σ`**
    (`Lambda.FactoryG.SubstOpaqueOK`), for a program well typed in empty variable scopes, in a
    context registering `arrow`, when `σ` maps no type name that the factory's signatures,
    bodies and axioms mention: every name they mention satisfies `q`, and `σ` maps no name
    satisfying `q`. The typing gives the facts that do not mention `σ`
    (`factoryBeforeProcedure_constr` and its companions); the condition on names gives that `σ`
    leaves the signatures, bodies and axioms alone and keeps the sorts of their constants. -/
theorem factoryBeforeProcedure_substOpaqueOK (hW : ProgramWellTyped C ts p)
    (hts : ∀ x, ts.find? x = none) (harrow : C.knownTypes.containsName "arrow" = true)
    (hbase : BuiltinLikeFactory base) (hnc : ∀ f ∈ base.toArray, f.isConstr = false)
    {σ : OpaqueTypeSubst} {q : String → Bool} (hq : ∀ x s, σ x = some s → q x = false)
    (hsig : ∀ f ∈ (p.factoryBeforeProcedure n base).toArray, ∀ ty ∈ f.output :: f.inputs.values,
      ty.allTyNames q = true)
    (hbody : ∀ f ∈ (p.factoryBeforeProcedure n base).toArray, ∀ body, f.body = some body →
      body.allTyNames q = true)
    (hax : ∀ f ∈ (p.factoryBeforeProcedure n base).toArray, ∀ ax ∈ f.axioms,
      ax.allTyNames q = true) :
    (p.factoryBeforeProcedure n base).SubstOpaqueOK σ where
  sig f hf ty hty := LMonoTy.substOpaque_eq_self_of_allTyNames hq ty (hsig f hf ty hty)
  shape f hf hc := (factoryBeforeProcedure_constr hW hnc f hf hc).1
  swf f hf hc := (factoryBeforeProcedure_constr hW hnc f hf hc).2
  body f hf body hb :=
    have hn := hbody f hf body hb
    have hb' := factoryBeforeProcedure_body hW hts hbase f hf body hb
    ⟨LExpr.substOpaque_eq_self_of_allTyNames hq body hn,
      fun c hc => (LConst.substOpaque_eq_self_of_allTyNames hq c
        (LExpr.allTyNames_getConsts body hn c hc)).2 (hb'.1 c hc),
      hb'.2.1, hb'.2.2⟩
  eval := factoryBeforeProcedure_eval hW harrow hbase
  ax f hf ax hax' :=
    have hn := hax f hf ax hax'
    have ha := factoryBeforeProcedure_axioms hW hbase f hf ax hax'
    ⟨LExpr.substOpaque_eq_self_of_allTyNames hq ax hn,
      fun c hc => (LConst.substOpaque_eq_self_of_allTyNames hq c
        (LExpr.allTyNames_getConsts ax hn c hc)).2 (ha.1 c hc), ha.2⟩

/-- **A monomorphic function typed by `FuncWellTyped` in global scopes that bind nothing is well
    formed** (`LFuncWF`): its parameters have distinct names, its signature has no type
    variable, and its body and preconditions read only its parameters. -/
theorem lfuncWF_of_funcWellTyped {C : LContext CoreLParams} {ts : TypeScopes}
    (hts : ∀ x, ts.find? x = none) {f : Function} (h : FuncWellTyped C ts f)
    (hmono : f.typeArgs = []) : LFuncWF f.toLFunc := by
  have hnames : (f.inputs.map fun x => x.1.name).Nodup := by
    have hnd := h.inputsNodup
    rw [ListMap.keys_eq_map_fst] at hnd
    have key : ∀ l : List (CoreIdent × LMonoTy), (l.map Prod.fst).Nodup →
        (l.map fun x => x.1.name).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a l ih =>
        intro hl
        rw [List.map_cons, List.nodup_cons] at hl ⊢
        refine ⟨fun hm => hl.1 ?_, ih hl.2⟩
        obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
        have hba : b.1 = a.1 := by
          obtain ⟨⟨bn, bm⟩, _⟩ := b
          obtain ⟨⟨an, am⟩, _⟩ := a
          simp only at he
          subst he
          rfl
        exact List.mem_map.2 ⟨b, hb, hba⟩
    exact key _ hnd
  have hread : ∀ e mty, ExprWellTyped C (funcScopes ts f) e mty →
      (LExpr.freeVars e).map (·.1.name) ⊆ f.inputs.map (·.1.name) := by
    intro e mty he x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (he.1.freeVars_annotated q.1 q.2 hq)
    have hin := fvar_of_funcScopes hts he (x := q.1) (ty := ty) (hty ▸ hq)
    exact List.mem_map.2 ⟨_, hin, rfl⟩
  exact {
    arg_nodup := hnames
    typeArgs_nodup := h.typeArgsNodup
    inputs_typevars_in_typeArgs := fun ty hty v hv =>
      h.noUndeclaredVars v (mem_freeVars_mkArrow'_input f.output v _ ty hty hv)
    output_typevars_in_typeArgs := fun v hv =>
      h.noUndeclaredVars v (mem_freeVars_mkArrow'_output f.output v _ hv)
    body_freevars := fun b hb => hread b _ (h.bodyTyped b hb)
    precond_freevars := fun q hq => hread q.expr _ (h.preconditionsTyped q hq)
    constr_no_eval := fun hc => absurd hc (by simp [LFuncDefined.toLFunc, h.notConstr])
    typeArgs_no_gen_prefix := fun ta hta => by simp [LFuncDefined.toLFunc, hmono] at hta
    concreteEval_argmatch := fun _ _ _ _ _ hfn => by cases hfn
    body_or_concreteEval := fun ⟨hc, _⟩ => by simp [LFuncDefined.toLFunc] at hc
    concreteEval_eraseMetadata := fun _ hc => by cases hc
    concreteEval_freeVars := fun _ hc => by cases hc
    shortCircuit_substFvars := fun _ _ hc => by cases hc }

end -- public section

end TypeSpec
end Core
