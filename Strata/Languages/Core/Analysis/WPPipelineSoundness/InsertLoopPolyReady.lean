/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAssertsPhase
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.Typing.Props.CmdTypeSpecProps
import Strata.Languages.Core.Typing.Props.StatementTypeProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LTyWFProps
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.Util.HMapsProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCongr
import Strata.Languages.Core.Typing.Soundness.Program
import Strata.Languages.Core.StatementCollectExprs
import Strata.Languages.Core.Analysis.WPPipelineSoundness.StmtsOkReads
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypeCheckStmtFacts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAssertsPhase
import all Strata.Transform.InsertLoopInvariantAssertsProps
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.Identifiers
import all Strata.Languages.Core.FactoryProps
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.Logic.StoreFrame
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.UnreservedGate
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopGate

/-! # Inserting loop checks keeps the polymorphic bodies typed by the type checker's rules

The checks the phase inserts are check-only assertions and assumptions of the invariants, of the
negated guard and of the measure bounds, and the declaration of the measure snapshot at the
integer type.
Over a context whose function table gives `Int.Lt` and `Bool.Not` the scheme `∀ a. a`
(`univCtx`), every annotation of these operators is an instance, so a body typed by the type
checker's rules (`TypeSpec.StatementsWellTyped`) stays typed with its checks inserted
(`blockRel_wellTypedSpec`), when its context registers the integer type (`CheckCtx`) and its
names avoid the snapshot prefix. The checked body reads only what the body reads and the
snapshots it declares (`blockRel_polyBody`), and declares only integer snapshots besides the
body's declarations, so on a program whose polymorphic bodies are typed in a context registering
the integer type (`PolyBodiesIntKnown`) the phase keeps `PolyBodiesTypeSpec`
(`polyBodiesTypeSpec_insertLoop`, `insertLoopPhase_polyBodiesTypeSpec`).

Key definitions: `univAt`, `univCtx`, `CheckCtx`.
Key theorems: `univAt_getElem?`, `blockRel_wellTypedSpec`, `blockRel_polyBody`,
`polyBodiesTypeSpec_insertLoop`, `insertLoopPhase_polyBodiesTypeSpec`, `CheckCtx.of_ctx`,
`exprWellTyped_univ`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.InsertLoopPhase
open Core.Specification.Analysis.WPPipeline.InsertLoopPhaseFacts

open Core Imperative Lambda Imperative.InsertLoopInvAsserts TypeSpec Core.Logic
open Strata.Util (HMaps)

variable {mp : String}

/-! ## A context that types the operators of the checks -/

/-- A function named `n` whose type scheme `∀ a. a` has every monotype as an instance. -/
@[expose] def univFn (n : String) : LFunc CoreLParams :=
  { name := ⟨n, ()⟩, typeArgs := ["a"], inputs := [], output := .ftvar "a" }

/-- `univFn` has the type scheme `∀ a. a`. -/
private theorem univFn_type (n : String) : (univFn n).type = .ok (.forAll ["a"] (.ftvar "a")) :=
  (rfl)

/-- `F` with every function named in `N` replaced by, or extended with, `univFn`. -/
@[expose] def univAt (N : List String) (F : Lambda.Factory CoreLParams) :
    Lambda.Factory CoreLParams :=
  (N.map univFn).foldl FactoryG.pushIfNew
    (FactoryG.ofArray (F.toArray.map fun f =>
      if f.name.name ∈ N then univFn f.name.name else f))

/-- **`univAt N` gives every name of `N` `univFn` and every other name its function.** -/
theorem univAt_getElem? (N : List String) (F : Lambda.Factory CoreLParams) (n : String) :
    (univAt N F)[n]? = if n ∈ N then some (univFn n) else F[n]? := by
  unfold univAt
  rw [FactoryG.getElem?_foldl_pushIfNew, FactoryG.getElem?_ofArray_map F _ (fun f => by
    split <;> rfl)]
  rcases hF : F[n]? with _ | f
  · simp only [Option.map_none, Option.none_or]
    split
    · rename_i h
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun f : LFunc CoreLParams => f.name.name == n)).2
          ⟨univFn n, List.mem_map_of_mem h, beq_self_eq_true n⟩)
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hg)
      have hm : m = n :=
        beq_iff_eq.1 (List.find?_some (p := fun f : LFunc CoreLParams => f.name.name == n) hg)
      rw [hg, hm]
    · rename_i h
      exact List.find?_eq_none.2 fun g hg hgn => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hg
        simp only [univFn, beq_iff_eq] at hgn
        exact h (hgn ▸ hm)
  · have hn := FactoryG.getElem?_name hF
    subst hn
    simp only [Option.map_some, Option.some_or]
    split <;> rfl

/-- **With no constructor of `F` under a name of `N`, `univAt N F` has the constructors of `F`**
    at every ground signature. -/
private theorem univAt_isGroundConstr {N : List String} {F : Lambda.Factory CoreLParams}
    (hF : ∀ n ∈ N, ∀ f, F[n]? = some f → f.isConstr = Bool.false) (n : String)
    (as : List LSort) (s : LSort) :
    (univAt N F).isGroundConstr n as s = F.isGroundConstr n as s := by
  unfold FactoryG.isGroundConstr
  rw [univAt_getElem?]
  by_cases hn : n ∈ N <;> simp only [hn, ↓reduceIte]
  rcases hf : F[n]? with _ | f
  · rfl
  · simp [univFn, hF n hn f hf]

/-- With no constructor of `F` under a name of `N`, every datatype value of `e` that names a
    constructor of `F` names one of `univAt N F`. -/
private theorem ctorsIn_univAt {N : List String} {F : Lambda.Factory CoreLParams}
    (hF : ∀ n ∈ N, ∀ f, F[n]? = some f → f.isConstr = Bool.false) {e : Expression.Expr}
    (h : LExpr.CtorsIn F e) : LExpr.CtorsIn (univAt N F) e := fun c hc =>
  (LConst.ctorsIn_congr (univAt_isGroundConstr hF) c).trans (h c hc)

/-- `C` with `univAt loopCheckOpNames` of its functions. -/
@[expose] def univCtx (C : LContext CoreLParams) : LContext CoreLParams :=
  { C with functions := univAt loopCheckOpNames C.functions }

/-- `univCtx C` gives a name of `loopCheckOpNames` `univFn`. -/
private theorem univCtx_getElem?_pos {C : LContext CoreLParams} {n : String}
    (hn : n ∈ loopCheckOpNames) : (univCtx C).functions[n]? = some (univFn n) :=
  (univAt_getElem? _ _ _).trans (ite_eq_left hn)

/-- `univCtx C` gives a name outside `loopCheckOpNames` its function of `C`. -/
private theorem univCtx_getElem?_neg {C : LContext CoreLParams} {n : String}
    (hn : n ∉ loopCheckOpNames) : (univCtx C).functions[n]? = C.functions[n]? :=
  (univAt_getElem? _ _ _).trans (ite_eq_right hn)

/-- **The facts on a context the inserted checks need**: it registers every type Core registers,
    so the annotations of the inserted operators are known instances, and it has no constructor
    under a name of `loopCheckOpNames`, so `univCtx` keeps its constructors. -/
@[expose] def CheckCtx (C : LContext CoreLParams) : Prop :=
  KnownTypesExtends Core.KnownTypes C.knownTypes ∧
    ∀ n ∈ loopCheckOpNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false

/-- A context with the functions of a `CheckCtx` context and more registered types is one. -/
theorem CheckCtx.of_ctx {C C' : LContext CoreLParams} (h : CheckCtx C)
    (hf : C'.functions = C.functions) (hk : KnownTypesExtends C.knownTypes C'.knownTypes) :
    CheckCtx C' :=
  ⟨fun n a hn => hk n a (h.1 n a hn), fun n hn f hf' => h.2 n hn f (hf ▸ hf')⟩

/-- A `CheckCtx` context registers the integer type. -/
private theorem CheckCtx.int {C : LContext CoreLParams} (h : CheckCtx C) : C.WellKindedTy .int := by
  have hi : C.knownTypes["int"]? = some 0 := h.1 _ _ Core.knownTypes_int
  refine (LMonoTy.knownInstance_iff_wellKinded _ _).1 ?_
  simp [LMonoTy.knownInstance, LMonoTys.knownInstances, KnownTypes.contains, Identifiers.contains,
    KnownType.arity, hi]

/-- The annotations of the inserted operators are known instances of a `CheckCtx` context. -/
private theorem CheckCtx.known {C : LContext CoreLParams} (h : CheckCtx C) :
    LMonoTy.knownInstance (.arrow .int (.arrow .int .bool)) C.knownTypes = Bool.true ∧
      LMonoTy.knownInstance (.arrow .bool .bool) C.knownTypes = Bool.true := by
  have ha : C.knownTypes["arrow"]? = some 2 := h.1 _ _ (by rw [Core.knownTypes_getElem?]; decide)
  have hb : C.knownTypes["bool"]? = some 0 := h.1 _ _ (by rw [Core.knownTypes_getElem?]; decide)
  have hi : C.knownTypes["int"]? = some 0 := h.1 _ _ Core.knownTypes_int
  constructor <;> simp [LMonoTy.knownInstance, LMonoTys.knownInstances, KnownTypes.contains,
    Identifiers.contains, KnownType.arity, LMonoTy.arrow, ha, hb, hi]

/-- `univCtx C` keeps the functions of `C` under the names of `twinNames` and has no constructor
    under a name of `loopCheckOpNames`. -/
private theorem univCtx_names {C : LContext CoreLParams}
    (htw : ∀ n ∈ twinNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) :
    (∀ n ∈ twinNames, ∀ f, (univCtx C).functions[n]? = some f → f.isConstr = Bool.false) ∧
      ∀ n ∈ loopCheckOpNames, ∀ f, (univCtx C).functions[n]? = some f →
        f.isConstr = Bool.false := by
  refine ⟨fun n hn f hf => htw n hn f ?_, fun n hn f hf => ?_⟩
  · have hn' : n ∉ loopCheckOpNames := (by decide : ∀ n ∈ twinNames, n ∉ loopCheckOpNames) n hn
    exact (univCtx_getElem?_neg hn').symm.trans hf
  · exact Option.some.inj ((univCtx_getElem?_pos hn).symm.trans hf) ▸ rfl

/-- **An expression typed by the type checker's rules stays typed over `univCtx`**, in scopes
    declaring its annotated free variables as the original ones do. -/
theorem exprWellTyped_univ {C : LContext CoreLParams} {ts ts₂ : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (h : ExprWellTyped C ts e mty)
    (hag : ∀ x ann, (x, some ann) ∈ LExpr.freeVars e → ts₂.find? x = ts.find? x)
    (hc : ∀ n ∈ loopCheckOpNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) :
    ExprWellTyped (univCtx C) ts₂ e mty := by
  obtain ⟨ht, hb, ⟨hfv, hoi, hok, hct⟩⟩ := h
  refine ⟨ht, ⟨hb.binder, hb.op⟩, ⟨fun x ann hx => (hag x ann hx).trans (hfv x ann hx),
    fun o ty ho => ?_, fun o ho => ?_, ctorsIn_univAt hc hct⟩⟩
  · by_cases hn : o.name ∈ loopCheckOpNames
    · exact ⟨univFn o.name, ["a"], .ftvar "a",
        univCtx_getElem?_pos hn, univFn_type _,
        Subst.singleton "a" ty, (LMonoTy.subst_singleton_self "a" ty).symm⟩
    · obtain ⟨f, xs, body, h1, h2⟩ := hoi o ty ho
      exact ⟨f, xs, body, (univCtx_getElem?_neg hn).trans h1, h2⟩
  · by_cases hn : o.name ∈ loopCheckOpNames
    · exact congrArg Option.isSome (univCtx_getElem?_pos hn)
    · exact (congrArg Option.isSome (univCtx_getElem?_neg hn)).trans (hok o ho)

/-- An expression typed over a context is typed over one with the same functions and more
    registered types. -/
private theorem exprWellTyped_ctx {C C' : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr}
    {mty : LMonoTy} (hf : C'.functions = C.functions)
    (hk : KnownTypesExtends C.knownTypes C'.knownTypes) (h : ExprWellTyped C ts e mty) :
    ExprWellTyped C' ts e mty := by
  obtain ⟨ht, hb, ⟨hfv, hoi, hok, hct⟩⟩ := h
  exact ⟨ht, hb.mono hk, ⟨hfv, hf ▸ hoi, hf ▸ hok, hf ▸ hct⟩⟩

/-! ## Annotations of the inserted expressions -/

/-- The annotation facts of `ExprWellTyped`: known binder and operator annotations, agreement
    with the scopes and the function table. -/
private def AnnOK (C : LContext CoreLParams) (ts : TypeScopes) (e : Expression.Expr) : Prop :=
  AnnotsKnown C e ∧ ScopesAnnotAgree C ts e

/-- An application has the annotation facts of its parts. -/
private theorem annOK_app {C : LContext CoreLParams} {ts : TypeScopes} {m : ExpressionMetadata}
    {f a : Expression.Expr} (hf : AnnOK C ts f) (ha : AnnOK C ts a) :
    AnnOK C ts (.app m f a) :=
  ⟨⟨fun t ht => (List.mem_append.1 (by simpa only [LExpr.binderAnnotations] using ht)).elim
        (hf.1.binder t) (ha.1.binder t),
      fun o t ho => (List.mem_append.1 (by simpa only [LExpr.opAnnots] using ho)).elim
        (hf.1.op o t) (ha.1.op o t)⟩,
    ⟨fun x ann hx => (List.mem_append.1 (by simpa only [LExpr.freeVars_app] using hx)).elim
        (hf.2.fvarsDeclared x ann) (ha.2.fvarsDeclared x ann),
      fun o ty ho => (List.mem_append.1 (by simpa only [LExpr.opAnnots] using ho)).elim
        (hf.2.opsInstantiate o ty)
        (ha.2.opsInstantiate o ty),
      fun o ho => (List.mem_append.1 (by simpa only [LExpr.getOps] using ho)).elim
        (hf.2.opsKnown o) (ha.2.opsKnown o),
      fun c hc => (List.mem_append.1 (by simpa only [LExpr.getConsts] using hc)).elim
        (hf.2.ctorsKnown c) (ha.2.ctorsKnown c)⟩⟩

/-- An operator of the checks, at a known annotation, has the annotation facts over `univCtx`. -/
private theorem annOK_checkOp {C : LContext CoreLParams} {ts : TypeScopes}
    {m : ExpressionMetadata} {o : Expression.Ident} {ty : LMonoTy}
    (hn : o.name ∈ loopCheckOpNames) (hk : LMonoTy.knownInstance ty C.knownTypes = Bool.true) :
    AnnOK (univCtx C) ts (.op m o (some ty)) := by
  refine ⟨⟨fun _ h => by simp at h, fun o' t ho => ?_⟩,
    ⟨fun _ _ h => by simp at h, fun o' ty' ho => ?_, fun o' ho => ?_,
      fun _ h => by simp at h⟩⟩
  · simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
      List.mem_singleton, Prod.mk.injEq] at ho
    rw [ho.2]
    exact hk
  · simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
      List.mem_singleton, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨univFn o'.name, ["a"], .ftvar "a",
      univCtx_getElem?_pos hn, univFn_type _,
      Subst.singleton "a" ty', (LMonoTy.subst_singleton_self "a" ty').symm⟩
  · simp only [LExpr.getOps, List.mem_singleton] at ho
    subst ho
    exact congrArg Option.isSome (univCtx_getElem?_pos hn)

/-- A primitive constant has the annotation facts. -/
private theorem annOK_const {C : LContext CoreLParams} {ts : TypeScopes}
    {m : ExpressionMetadata} {c : LConst} (hc : c.isPrimitive = Bool.true) :
    AnnOK C ts (.const m c) :=
  ⟨⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩,
    ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h,
      LExpr.ctorsIn_const.2 (LConst.ctorsIn_of_isPrimitive _ hc)⟩⟩

/-- The comparison of two integer expressions is a Boolean expression over `univCtx`. -/
private theorem ewt_lt {C : LContext CoreLParams} {ts : TypeScopes} {a b : Expression.Expr}
    (hC : CheckCtx C) (ha : ExprWellTyped (univCtx C) ts a .int)
    (hb : ExprWellTyped (univCtx C) ts b .int) :
    ExprWellTyped (univCtx C) ts (HasIntOps.lt (P := Expression) a b) .bool := by
  show ExprWellTyped _ _ (LExpr.app coreLoc (LExpr.app coreLoc
    (.op (default : ExpressionMetadata) ⟨"Int.Lt", ()⟩
      (some (LMonoTy.arrow .int (LMonoTy.arrow .int .bool)))) a) b) _
  exact ⟨.app (.app .op ha.1) hb.1, annOK_app (annOK_app (annOK_checkOp (by decide)
    hC.known.1) ha.2) hb.2⟩

/-- The negation of an expression other than a Boolean constant applies `Bool.Not` to it. -/
private theorem not_eq_app {g : Expression.Expr} (hb : ¬∃ m b, g = .const m (.boolConst b)) :
    HasBoolOps.not (P := Expression) g = LExpr.app coreLoc (.op (default : ExpressionMetadata)
      ⟨"Bool.Not", ()⟩ (some (LMonoTy.arrow .bool .bool))) g := by
  show (match g with
    | .const m (.boolConst b) => LExpr.boolConst m (!b)
    | e => LExpr.app coreLoc (Lambda.boolNotFunc (T := CoreLParams)).opExpr e) = _
  split
  · exact absurd ⟨_, _, rfl⟩ hb
  · rfl

/-- The negation of a Boolean expression is a Boolean expression over `univCtx`. -/
private theorem ewt_not {C : LContext CoreLParams} {ts : TypeScopes} {g : Expression.Expr}
    (hC : CheckCtx C) (h : ExprWellTyped (univCtx C) ts g .bool) :
    ExprWellTyped (univCtx C) ts (HasBoolOps.not (P := Expression) g) .bool := by
  by_cases hb : ∃ m b, g = .const m (.boolConst b)
  · obtain ⟨m, b, rfl⟩ := hb
    exact ⟨.const rfl, annOK_const rfl⟩
  · rw [not_eq_app hb]
    exact ⟨.app .op h.1, annOK_app (annOK_checkOp (by decide) hC.known.2) h.2⟩

/-! ## Scopes off the snapshot prefix -/

/-- `ts₂` declares every name without the snapshot prefix as `ts` does, and no snapshot-prefixed
    name outside `E`. -/
@[expose] def Agree (mp : String) (E : List Expression.Ident) (ts ts₂ : TypeScopes) : Prop :=
  (∀ x, insertLoopReservedOf mp x = Bool.false → ts₂.find? x = ts.find? x) ∧
    ∀ x, insertLoopReservedOf mp x = Bool.true → x ∉ E → ts₂.find? x = none

/-- `ts` declares no snapshot-prefixed name. -/
@[expose] def NoRes (mp : String) (ts : TypeScopes) : Prop :=
  ∀ x, insertLoopReservedOf mp x = Bool.true → ts.find? x = none

/-- A name scopes without snapshot-prefixed names declare has no snapshot prefix. -/
private theorem unres_of_find {ts : TypeScopes} (hN : NoRes mp ts) {x : Expression.Ident}
    {ty : LTy} (h : ts.find? x = some ty) : insertLoopReservedOf mp x = Bool.false :=
  Bool.eq_false_iff.2 fun hx => nomatch (hN x hx).symm.trans h

/-- `Agree` depends on the scopes only through their lookups. -/
private theorem Agree.congr {E : List Expression.Ident} {ts ts' ts₂ ts₃ : TypeScopes}
    (h : Agree mp E ts ts₂) (h₁ : ∀ x, ts'.find? x = ts.find? x)
    (h₂ : ∀ x, ts₃.find? x = ts₂.find? x) : Agree mp E ts' ts₃ :=
  ⟨fun x hx => (h₂ x).trans ((h.1 x hx).trans (h₁ x).symm),
    fun x hx hE => (h₂ x).trans (h.2 x hx hE)⟩

/-- `NoRes` depends on the scopes only through their lookups. -/
private theorem NoRes.congr {ts ts' : TypeScopes} (h : NoRes mp ts)
    (h₁ : ∀ x, ts'.find? x = ts.find? x) : NoRes mp ts' := fun x hx => (h₁ x).trans (h x hx)

/-- Scopes equivalent to scopes without snapshot-prefixed names that agree with `ts₂` agree with
    `ts₂` and declare no snapshot-prefixed name. -/
private theorem Agree.equiv {E : List Expression.Ident} {ts ts' ts₂ : TypeScopes}
    (h : Agree mp E ts ts₂) (hN : NoRes mp ts) (hE : HMaps.Equiv ts' ts) :
    Agree mp E ts' ts₂ ∧ NoRes mp ts' :=
  ⟨h.congr hE.find? fun _ => rfl, hN.congr hE.find?⟩

/-- After inserting `x` with type `v`, looking up `x` gives `v` and looking up any other name
    gives the old result. -/
private theorem find?_insert (ts : TypeScopes) (x y : Expression.Ident) (v : LTy) :
    (ts.insert x v).find? y = if y = x then some v else ts.find? y := by
  split
  · rename_i h
    subst h
    exact HMaps.find?_insert_self ts y v
  · exact HMaps.find?_insert_ne ts y x v ‹_›

/-- Declaring the same name without the snapshot prefix keeps scopes agreeing. -/
private theorem Agree.insert {E : List Expression.Ident} {ts ts₂ : TypeScopes}
    (h : Agree mp E ts ts₂) {x : Expression.Ident} (hx : insertLoopReservedOf mp x = Bool.false)
    (v : LTy) : Agree mp E (ts.insert x v) (ts₂.insert x v) := by
  refine ⟨fun y hy => ?_, fun y hy hE => ?_⟩
  · rw [find?_insert, find?_insert]
    split <;> first | rfl | exact h.1 y hy
  · exact (HMaps.find?_insert_ne _ _ _ _ fun e => by simp [e, hx] at hy).trans (h.2 y hy hE)

/-- Declaring a name without the snapshot prefix keeps scopes free of the prefix. -/
private theorem NoRes.insert {ts : TypeScopes} (h : NoRes mp ts) {x : Expression.Ident}
    (hx : insertLoopReservedOf mp x = Bool.false) (v : LTy) : NoRes mp (ts.insert x v) :=
  fun y hy => (HMaps.find?_insert_ne _ _ _ _ fun e => by simp [e, hx] at hy).trans (h y hy)

/-- An expression typed in scopes without snapshot-prefixed names is typed over `univCtx` in
    agreeing scopes. -/
private theorem ewt_agree {C : LContext CoreLParams} {ts ts₂ : TypeScopes}
    {E : List Expression.Ident} {e : Expression.Expr} {mty : LMonoTy}
    (h : ExprWellTyped C ts e mty) (hN : NoRes mp ts) (hA : Agree mp E ts ts₂) (hC : CheckCtx C) :
    ExprWellTyped (univCtx C) ts₂ e mty :=
  exprWellTyped_univ h (fun x ann hx => hA.1 x (unres_of_find hN (h.2.2.fvarsDeclared x ann hx)))
    hC.2

/-- An expression typed at the head of a loop is typed over `univCtx` of the context after its
    body, in scopes agreeing with those after the body. -/
private theorem ewt_after {C Cb : LContext CoreLParams} {ts tsb ts₄ : TypeScopes}
    {E : List Expression.Ident} {e : Expression.Expr} {mty : LMonoTy}
    (h : ExprWellTyped C ts e mty) (hN : NoRes mp ts) (hS : ScopeExtends ts tsb)
    (hA : Agree mp E tsb ts₄) (hf : Cb.functions = C.functions)
    (hk : KnownTypesExtends C.knownTypes Cb.knownTypes) (hC : CheckCtx C) :
    ExprWellTyped (univCtx Cb) ts₄ e mty :=
  exprWellTyped_univ (exprWellTyped_ctx hf hk h) (fun x ann hx => by
    have h₁ := h.2.2.fvarsDeclared x ann hx
    rw [hA.1 x (unres_of_find hN h₁), hS _ _ h₁, h₁]) (hC.of_ctx hf hk).2

/-! ## Composing typed lists -/

/-- **Typed lists compose**: the concatenation of a list typed from `ts` to `ts'` and one typed
    from `ts'` is typed, ending in scopes with the second's lookups. -/
private theorem wt_append {P : Program} {L : List String} : ∀ {a b : Statements}
    {C : LContext CoreLParams} {ts ts' ts'' : TypeScopes},
    StatementsWellTyped P C ts L a ts' → StatementsWellTyped P C ts' L b ts'' →
    ∃ tsO, StatementsWellTyped P C ts L (a ++ b) tsO ∧ ∀ x, tsO.find? x = ts''.find? x
  | [], _, _, _, _, _, .nil _ _ _ _ hE, hb =>
    StatementsWellTyped.of_findEq hb fun x => (hE.find? x).symm
  | _ :: _, _, _, _, _, _, .cons _ _ _ _ _ _ _ hs hss, hb =>
    have ⟨tsO, h, ho⟩ := wt_append hss hb
    ⟨tsO, .cons _ _ _ _ _ _ _ hs h, ho⟩

/-- Every statement of `l` checks or assumes a Boolean expression typed in `C` and `ts`. -/
private def PassiveWT (C : LContext CoreLParams) (ts : TypeScopes) (l : Statements) : Prop :=
  ∀ s ∈ l, ∃ lbl e md, ExprWellTyped C ts e .bool ∧
    (s = .cmd (.cmd (.check lbl e md)) ∨ s = .cmd (.cmd (.assume lbl e md)))

/-- Typed checks and assumptions are typed, keeping the context and the scopes. -/
private theorem PassiveWT.wt {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {L : List String} : ∀ {l : Statements}, PassiveWT C ts l → StatementsWellTyped P C ts L l ts
  | [], _ => .nil _ _ _ _ (.refl _)
  | s :: l, h => by
    have ih := PassiveWT.wt (P := P) (L := L) (l := l) fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨lbl, e, md, he, rfl | rfl⟩ := h s List.mem_cons_self <;>
      exact .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (by constructor <;> trivial))) ih

/-- When every statement of two lists checks or assumes a Boolean expression typed in `C` and
    `ts`, so does every statement of their concatenation. -/
private theorem PassiveWT.append {C : LContext CoreLParams} {ts : TypeScopes} {a b : Statements}
    (ha : PassiveWT C ts a) (hb : PassiveWT C ts b) : PassiveWT C ts (a ++ b) := fun s hs =>
  (List.mem_append.1 hs).elim (ha s) (hb s)

/-- An indexed list of checks or of assumptions of typed invariants is `PassiveWT`. -/
private theorem passiveWT_mapIdx {C : LContext CoreLParams} {ts : TypeScopes}
    (inv : List (String × Expression.Expr)) (hinv : ∀ p ∈ inv, ExprWellTyped C ts p.2 .bool)
    (f : Nat → String × Expression.Expr → Statement)
    (hf : ∀ i x, ∃ lbl md, f i x = .cmd (.cmd (.check lbl x.2 md)) ∨
      f i x = .cmd (.cmd (.assume lbl x.2 md))) :
    PassiveWT C ts (inv.mapIdx f) := fun s hs => by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
  obtain ⟨lbl, md, h⟩ := hf i inv[i]
  exact ⟨lbl, _, md, hinv _ (List.getElem_mem hi), h⟩



/-! ## Typing of the checked bodies -/

/-- A `call` argument condition carries over to agreeing scopes and `univCtx`. -/
private theorem callIn_agree {C : LContext CoreLParams} {ts ts₂ : TypeScopes}
    {E : List Expression.Ident} (hN : NoRes mp ts) (hA : Agree mp E ts ts₂) (hC : CheckCtx C)
    {mty : LMonoTy} (e : Expression.Expr)
    (h : match e with
      | .read _ x none => ts.find? x = some (.forAll [] mty)
      | e => ExprWellTyped C ts e mty) :
    match (generalizing := false) e with
    | .read _ x none => ts₂.find? x = some (.forAll [] mty)
    | e => ExprWellTyped (univCtx C) ts₂ e mty := by
  match e with
  | .read _ x none => exact (hA.1 x (unres_of_find hN h)).trans h
  | .read _ _ (some _) | .const .. | .op .. | .bvar .. | .abs .. | .quant .. | .app .. | .ite ..
  | .eq .. => exact ewt_agree h hN hA hC

/-- **A command typed by the type checker's rules is typed over `univCtx` in agreeing scopes**,
    when it declares no snapshot-prefixed name. -/
private theorem cmdExt_wts {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Command} (h : CmdExtWellTyped C P ts c ts') {E : List Expression.Ident}
    {ts₂ : TypeScopes} (hav : cmdNamesAvoid (insertLoopReservedOf mp) c) (hN : NoRes mp ts)
    (hA : Agree mp E ts ts₂) (hC : CheckCtx C) :
    ∃ ts₂', CmdExtWellTyped (univCtx C) P ts₂ c ts₂' ∧ Agree mp E ts' ts₂' ∧ NoRes mp ts' := by
  cases h with
  | cmd _ _ hc =>
    cases hc with
    | init_det x _ _ mty _ _ hnone hfv hxty hwk hexpr hEqv =>
      have hx := hav x (by simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      exact ⟨_, .cmd _ _ _ (.init_det _ _ _ _ _ _ _ ((hA.1 x hx).trans hnone) hfv hxty hwk
        (ewt_agree hexpr hN hA hC) (.refl _)), (hA.insert hx _).equiv (hN.insert hx _) hEqv⟩
    | init_nondet x _ mty _ _ hnone hxty hwk hEqv =>
      have hx := hav x (by simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      exact ⟨_, .cmd _ _ _ (.init_nondet _ _ _ _ _ _ ((hA.1 x hx).trans hnone) hxty hwk
        (.refl _)), (hA.insert hx _).equiv (hN.insert hx _) hEqv⟩
    | set_det x _ _ _ _ hx hexpr hEqv =>
      exact ⟨ts₂, .cmd _ _ _ (.set_det _ _ _ _ _ _ ((hA.1 x (unres_of_find hN hx)).trans hx)
        (ewt_agree hexpr hN hA hC) (.refl _)), hA.equiv hN hEqv⟩
    | set_nondet x _ _ _ hx hEqv =>
      exact ⟨ts₂, .cmd _ _ _ (.set_nondet _ _ _ _ _ ((hA.1 x (unres_of_find hN hx)).trans hx)
        (.refl _)), hA.equiv hN hEqv⟩
    | assert _ _ _ _ hexpr hEqv | check _ _ _ _ hexpr hEqv | assume _ _ _ _ hexpr hEqv
    | cover _ _ _ _ hexpr hEqv =>
      refine ⟨ts₂, .cmd _ _ _ ?_, hA.equiv hN hEqv⟩
      constructor <;> first | rfl | exact ewt_agree hexpr hN hA hC
  | call _ _ _ _ _ σ _ hpf hwf hlhs hargs hlhsTy hinst hkind hEqv =>
    refine ⟨ts₂, .call _ _ _ _ _ _ σ _ hpf hwf (fun v hv => ?_)
      (fun i hi hj => callIn_agree hN hA hC _ (hargs i hi hj)) (fun i hi hj => ?_) hinst hkind
      (.refl _), hA.equiv hN hEqv⟩
    · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (hlhs v hv)
      exact hA.1 v (unres_of_find hN hty) ▸ hlhs v hv
    · exact (hA.1 _ (unres_of_find hN (hlhsTy i hi hj))).trans (hlhsTy i hi hj)

mutual
/-- **Inserting the checks of a statement's loops keeps it typed by the type checker's rules**,
    over `univCtx`, from scopes agreeing off the snapshot prefix with the source's and declaring
    no snapshot outside the enclosing loops' (`Agree`), when the statement mentions no
    snapshot-prefixed name, the source scopes declare none (`NoRes`) and the context has the
    facts the checks need (`CheckCtx`). The scopes after both agree. -/
private theorem stmtRel_wellTypedSpec {P : Program} : ∀ {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement},
    StatementWellTyped P C ts L s ts' → ∀ {E : List Expression.Ident} {ss : Statements}
      {ts₂ : TypeScopes}, StmtRel mp E s ss → stmtNamesAvoid (insertLoopReservedOf mp) s →
      CheckCtx C → NoRes mp ts → Agree mp E ts ts₂ →
      ∃ ts₂', StatementsWellTyped P (univCtx C) ts₂ L ss ts₂' ∧ Agree mp E ts' ts₂' ∧
        NoRes mp ts'
  | _, _, _, _, _, .cmd _ _ _ _ _ hc, _, _, _, .cmd, hav, hk, hN, hA =>
    (cmdExt_wts hc hav hN hA hk).imp fun _ ⟨hc', h⟩ =>
      ⟨.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ hc') (.nil _ _ _ _ (.refl _)), h⟩
  | _, _, _, _, _, .block _ _ _ _ _ _ _ _ hl hb hEqv, _, _, _, .block hr, hav, hk, hN, hA =>
    have ⟨_, hb', _⟩ := blockRel_wellTypedSpec hb hr hav hk hN hA
    ⟨_, .cons _ _ _ _ _ _ _ (.block _ _ _ _ _ _ _ _ hl hb' (.refl _)) (.nil _ _ _ _ (.refl _)),
      hA.equiv hN hEqv⟩
  | _, _, _, _, _, .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he hEqv, _, _, _, .ite htr her,
      hav, hk, hN, hA =>
    have ⟨_, ht', _⟩ := blockRel_wellTypedSpec ht htr hav.2.1 hk hN hA
    have ⟨_, he', _⟩ := blockRel_wellTypedSpec he her hav.2.2 hk hN hA
    ⟨_, .cons _ _ _ _ _ _ _ (.ite_det _ _ _ _ _ _ _ _ _ _ (ewt_agree hc hN hA hk) ht' he' (.refl _))
      (.nil _ _ _ _ (.refl _)), hA.equiv hN hEqv⟩
  | _, _, _, _, _, .ite_nondet _ _ _ _ _ _ _ _ _ ht he hEqv, _, _, _, .ite htr her,
      hav, hk, hN, hA =>
    have ⟨_, ht', _⟩ := blockRel_wellTypedSpec ht htr hav.2.1 hk hN hA
    have ⟨_, he', _⟩ := blockRel_wellTypedSpec he her hav.2.2 hk hN hA
    ⟨_, .cons _ _ _ _ _ _ _ (.ite_nondet _ _ _ _ _ _ _ _ _ ht' he' (.refl _))
      (.nil _ _ _ _ (.refl _)),
      hA.equiv hN hEqv⟩
  | _, _, _, _, _, .loop _ _ _ _ _ _ _ _ _ _ hg _ _ hb hEqv, _, _, _, .loopBare hr,
      hav, hk, hN, hA =>
    have ⟨_, hb', _⟩ := blockRel_wellTypedSpec hb hr hav.2.2 hk hN hA
    ⟨_, .cons _ _ _ _ _ _ _ (.loop _ _ _ _ _ _ _ _ _ _ (fun g' h => ewt_agree (hg g' h) hN hA hk)
      (fun _ h => nomatch h) (fun _ h => nomatch h) hb' (.refl _)) (.nil _ _ _ _ (.refl _)),
      hA.equiv hN hEqv⟩
  | C, ts, _, L, _, .loop _ _ ts_body _ g m inv _ md _ hg hm hi hb hEqv, E, _, ts₂,
      .loop (body' := body') n hfr hr,
      hav, hk, hN, hA => by
    obtain ⟨hgv, hev, hbv⟩ := hav
    have hI₀ : ∀ p ∈ inv, ExprWellTyped (univCtx C) ts₂ p.2 .bool :=
      fun p hp => ewt_agree (hi p hp) hN hA hk
    obtain ⟨tsP, hPre, hAP, hsP⟩ : ∃ tsP, StatementsWellTyped P (univCtx C) ts₂ L
        (measurePre mp (C := Command) n m md) tsP ∧
        Agree mp (measureVars mp n m ++ E) ts tsP ∧
        ∀ me, m = some me →
          tsP.find? (measureIdent mp (P := Expression) n) = some (.forAll [] .int) := by
      cases m with
      | none => exact ⟨ts₂, .nil _ _ _ _ (.refl _), hA, fun _ h => nomatch h⟩
      | some me =>
        have hsn : (insertLoopReservedOf mp) (measureIdent mp n) = Bool.true :=
          insertLoopReserved_measureIdent n
        have hsE : measureIdent mp (P := Expression) n ∉ E := hfr _ (List.mem_singleton_self _)
        have hself := HMaps.find?_insert_self ts₂ (measureIdent mp (P := Expression) n)
          (.forAll [] .int)
        refine ⟨_, .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.init_det _ _ _ _ _ _ _
          (hA.2 _ hsn hsE) (fun hmem => ?_) rfl hk.int (ewt_agree (hm me rfl) hN hA hk)
          (.refl _)))) (.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.check _ _ _ _ _
          (ewt_not hk (ewt_lt hk (ExprWellTyped.intFvar hself) (ExprWellTyped.zero _ _)))
            (.refl _))))
          (.nil _ _ _ _ (.refl _))),
          ⟨fun y hy => ?_, fun y hy hyE => ?_⟩, fun _ _ => hself⟩
        · exact nomatch hsn.symm.trans (hev me (List.mem_append_left _
            (List.mem_singleton_self _)) _ (List.mem_append_left _ hmem))
        · exact (HMaps.find?_insert_ne _ _ _ _ fun e => by simp [e, hsn] at hy).trans (hA.1 y hy)
        · rw [HMaps.find?_insert_ne _ _ _ _ (fun e => hyE (by
            subst e; exact List.mem_append_left _ (List.mem_singleton_self _)))]
          exact hA.2 y hy fun h => hyE (List.mem_append_right _ h)
    obtain ⟨ts₄, hB, hA₄, -⟩ := blockRel_wellTypedSpec hb hr hbv hk hN hAP
    have hS := StatementsWellTyped.scopeExtends hb
    have hI₄ : ∀ p ∈ inv, ExprWellTyped (univCtx C) ts₄ p.2 .bool :=
      fun p hp => ewt_after (hi p hp) hN hS hA₄ rfl (.refl _) hk
    have hpost : PassiveWT (univCtx C) ts₄ (measurePost mp (C := Command) n m md) := by
      cases m with
      | none => exact fun _ h => nomatch h
      | some me =>
        exact fun _ hs => List.mem_singleton.1 hs ▸ ⟨_, _, _, ewt_lt hk
          (ewt_after (hm me rfl) hN hS hA₄ rfl (.refl _) hk)
          (ExprWellTyped.intFvar (StatementsWellTyped.scopeExtends hB _ _ (hsP me rfl))), .inl rfl⟩
    have hMA : PassiveWT (univCtx C) ts₄ (maintainAsserts (C := Command) n inv md) :=
      passiveWT_mapIdx inv hI₄ _ fun _ _ => ⟨_, _, .inl rfl⟩
    have hMid : PassiveWT (univCtx C) ts₂ (midAssumes (C := Command) n inv md) :=
      passiveWT_mapIdx inv hI₀ _ fun _ _ => ⟨_, _, .inr rfl⟩
    have hEA : PassiveWT (univCtx C) ts₂ (entryAsserts (C := Command) n inv md) :=
      passiveWT_mapIdx inv hI₀ _ fun _ _ => ⟨_, _, .inl rfl⟩
    have hEU : PassiveWT (univCtx C) ts₂ (entryAssumes (C := Command) n inv md) :=
      passiveWT_mapIdx inv hI₀ _ fun _ _ => ⟨_, _, .inr rfl⟩
    obtain ⟨_, h₁, -⟩ := wt_append hB ((hMA.append hpost).wt (P := P) (L := L))
    obtain ⟨_, h₂, -⟩ := wt_append hPre h₁
    obtain ⟨_, h₃, -⟩ := wt_append (hMid.wt (P := P) (L := L)) h₂
    have hexit : PassiveWT (univCtx C) ts₂ (exitAssumes (C := Command) n g inv md) := by
      unfold exitAssumes
      refine PassiveWT.append (passiveWT_mapIdx inv hI₀ _ fun _ _ => ⟨_, _, .inr rfl⟩) ?_
      cases g with
      | nondet => exact fun _ h => nomatch h
      | det e => exact fun _ hs => List.mem_singleton.1 hs ▸
        ⟨_, _, md, ewt_not hk (ewt_agree (hg e rfl) hN hA hk), .inr rfl⟩
    have hloop : StatementsWellTyped P (univCtx C) ts₂ L
        ([.loop g none [] (loopBody mp n m inv body' md) md] ++
          exitAssumes (C := Command) n g inv md) ts₂ :=
      .cons _ _ _ _ _ _ _ (.loop _ _ _ _ _ _ _ _ _ _
        (fun g' h => ewt_agree (hg g' h) hN hA hk) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (by simpa only [loopBody, List.append_assoc] using h₃) (.refl _))
        hexit.wt
    obtain ⟨tsO, hO, hOf⟩ := wt_append ((hEA.append hEU).wt (P := P) (L := L)) hloop
    exact ⟨tsO, by simpa only [Stmt.invChecked, List.append_assoc] using hO,
      hA.congr hEqv.find? hOf, hN.congr hEqv.find?⟩
  | _, _, _, _, _, .exit _ _ _ _ _ _ hl hEqv, _, _, _, .exit, _, _, hN, hA =>
    ⟨_, .cons _ _ _ _ _ _ _ (.exit _ _ _ _ _ _ hl (.refl _)) (.nil _ _ _ _ (.refl _)),
      hA.equiv hN hEqv⟩

/-- **Inserting the loop checks of a statement list keeps it typed by the type checker's rules**
    over `univCtx`, from scopes agreeing off the snapshot prefix with the source's (`Agree`), when
    the list mentions no snapshot-prefixed name, the source scopes declare none (`NoRes`) and the
    context has the facts the checks need (`CheckCtx`). The scopes after both agree. -/
theorem blockRel_wellTypedSpec {P : Program} : ∀ {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : Statements},
    StatementsWellTyped P C ts L ss ts' → ∀ {E : List Expression.Ident} {ss' : Statements}
      {ts₂ : TypeScopes}, BlockRel mp E ss ss' → blockNamesAvoid (insertLoopReservedOf mp) ss →
      CheckCtx C → NoRes mp ts → Agree mp E ts ts₂ →
      ∃ ts₂', StatementsWellTyped P (univCtx C) ts₂ L ss' ts₂' ∧ Agree mp E ts' ts₂' ∧
        NoRes mp ts'
  | _, _, _, _, _, .nil _ _ _ _ hEqv, _, _, ts₂, .nil, _, _, hN, hA =>
    ⟨ts₂, .nil _ _ _ _ (.refl _), hA.equiv hN hEqv⟩
  | _, _, _, _, _, .cons _ _ _ _ _ _ _ hs hss, _, _, _, .cons hr hrr, hav, hk, hN, hA =>
    by
    obtain ⟨_, h₁, hA₁, hN₁⟩ := stmtRel_wellTypedSpec hs hr hav.1 hk hN hA
    obtain ⟨_, h₂, hA₂, hN₂⟩ := blockRel_wellTypedSpec hss hrr hav.2 hk hN₁ hA₁
    obtain ⟨tsO, h₃, hO⟩ := wt_append h₁ h₂
    exact ⟨tsO, h₃, hA₂.congr (fun _ => rfl) hO, hN₂⟩
end

/-! ## What the checked bodies declare and read -/

/-- A passive list declares nothing, its expressions satisfy its condition, and it assigns
    nothing. -/
private theorem passive_facts {R : Expression.Expr → Prop} : ∀ {l : Statements},
    PassiveOver R l → (∀ p : LTy → Prop, Statements.AllDeclTys p l) ∧
      (∀ e ∈ readsOfB l, R e) ∧ ∀ c ∈ stmtsCmds l, ∀ x e md, c ≠ .cmd (.set x e md)
  | [], _ => ⟨fun _ => trivial, nofun, nofun⟩
  | s :: l, h => by
    obtain ⟨ih₁, ih₂, ih₃⟩ := passive_facts (l := l) fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨lbl, e, md, he, rfl | rfl | rfl⟩ := h s List.mem_cons_self
    all_goals
      refine ⟨fun p => ⟨trivial, ih₁ p⟩, fun e' he' => ?_, fun c hc x e' md' => ?_⟩
      · simp only [readsOfB, stmtsCollect, stmtCollect, stmtOwnCollect, cmdCollect,
          Statement.cmdExprs, Cmd.readExprs, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
          List.flatMap_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he'
        exact he'.elim (· ▸ he) (ih₂ e')
      · simp only [stmtsCmds, stmtCmds, List.mem_append, List.mem_singleton] at hc
        exact hc.elim (by rintro rfl; nofun) (ih₃ c · x e' md')

/-- The negation of an expression reads what the expression reads. -/
private theorem freeVars_not (g : Expression.Expr) :
    ∀ q ∈ LExpr.freeVars (HasBoolOps.not (P := Expression) g), q ∈ LExpr.freeVars g := by
  intro q hq
  by_cases hb : ∃ m b, g = .const m (.boolConst b)
  · obtain ⟨m, b, rfl⟩ := hb
    simp [HasBoolOps.not, LExpr.boolConst] at hq
  · rw [not_eq_app hb] at hq
    simpa [LExpr.freeVars] using hq

/-- The facts of `BlockRel` the type checker's conditions on bodies need, for one statement and
    its checked form: inserting checks adds only integer declarations, keeps every declaration,
    reads only what the statement reads and the variables the checked form declares, and adds no
    assignment. -/
private def RelFacts (s : Statement) (ss : Statements) : Prop :=
  (∀ p : LTy → Prop, p (.forAll [] .int) → Statement.AllDeclTys p s →
    Statements.AllDeclTys p ss) ∧
  (∀ x ∈ Stmt.definedVars s false, x ∈ Block.definedVars ss false) ∧
  (∀ e ∈ readsOfB ss, ∀ q ∈ LExpr.freeVars e,
    (∃ e₀ ∈ readsOf s, q ∈ LExpr.freeVars e₀) ∨ q.1 ∈ Block.definedVars ss false) ∧
  ∀ c ∈ stmtsCmds ss, ∀ x e md, c = .cmd (.set x e md) → c ∈ stmtCmds s

/-- The facts of `BlockRel` the type checker's conditions on bodies need, for a list and its checked
    form: inserting checks adds only integer declarations, keeps every declaration, reads only
    what the list reads and the variables the checked form declares, and adds no assignment. -/
private def BlockRelFacts (ss ss' : Statements) : Prop :=
  (∀ p : LTy → Prop, p (.forAll [] .int) → Statements.AllDeclTys p ss →
    Statements.AllDeclTys p ss') ∧
  (∀ x ∈ Block.definedVars ss false, x ∈ Block.definedVars ss' false) ∧
  (∀ e ∈ readsOfB ss', ∀ q ∈ LExpr.freeVars e,
    (∃ e₀ ∈ readsOfB ss, q ∈ LExpr.freeVars e₀) ∨ q.1 ∈ Block.definedVars ss' false) ∧
  ∀ c ∈ stmtsCmds ss', ∀ x e md, c = .cmd (.set x e md) → c ∈ stmtsCmds ss

/-- A statement nesting one list, rewritten in that list, has the facts its list has. -/
private theorem relFacts_nest {s s' : Statement} {bss bss' : Statements}
    (h : BlockRelFacts bss bss')
    (hT : ∀ p, Statement.AllDeclTys p s = Statements.AllDeclTys p bss ∧
      Statement.AllDeclTys p s' = Statements.AllDeclTys p bss')
    (hD : Stmt.definedVars s false = Block.definedVars bss false ∧
      Stmt.definedVars s' false = Block.definedVars bss' false)
    (hE : ∃ own, readsOf s = own ++ readsOfB bss ∧ readsOf s' = own ++ readsOfB bss')
    (hC : stmtCmds s = stmtsCmds bss ∧ stmtCmds s' = stmtsCmds bss') : RelFacts s [s'] := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨own, hEs, hEs'⟩ := hE
  have hD' : Block.definedVars [s'] false = Block.definedVars bss' false := by
    simp only [Block.definedVars, List.append_nil, hD.2]
  refine ⟨fun p hp hs => ⟨(hT p).2 ▸ h₁ p hp ((hT p).1 ▸ hs), trivial⟩, fun x hx => ?_,
    fun e he q hq => ?_, fun c hc x e md hce => ?_⟩
  · exact hD' ▸ h₂ x (hD.1 ▸ hx)
  · simp only [readsOfB, stmtsCollect, List.append_nil] at he
    change e ∈ readsOf s' at he
    rw [hEs', List.mem_append] at he
    rw [hD', hEs]
    rcases he with he | he
    · exact .inl ⟨e, List.mem_append_left _ he, hq⟩
    · exact (h₃ e he q hq).imp (fun ⟨e₀, he₀, hq₀⟩ => ⟨e₀, List.mem_append_right _ he₀, hq₀⟩) id
  · simp only [stmtsCmds, List.append_nil, hC.2] at hc
    exact hC.1 ▸ h₄ c hc x e md hce

mutual
/-- **The checked form of a statement adds only integer declarations, keeps every declaration, reads
    only what the statement reads and what it declares, and adds no assignment** (`RelFacts`). -/
private theorem stmtRel_facts {E : List Expression.Ident} : ∀ {s : Statement} {ss : Statements},
    StmtRel mp E s ss → RelFacts s ss
  | _, _, .cmd | _, _, .exit =>
    ⟨fun _ _ h => ⟨h, trivial⟩, fun _ hx => List.mem_append_left _ hx,
      fun e he q hq => .inl ⟨e, by simpa [readsOfB, stmtsCollect] using he, hq⟩,
      fun c hc _ _ _ _ => by first | (simp [stmtsCmds] at hc; done) | simpa [stmtsCmds] using hc⟩
  | _, _, .block hb =>
    relFacts_nest (blockRel_facts hb) (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ ⟨[], rfl, rfl⟩ ⟨rfl, rfl⟩
  | _, _, .loopBare hb =>
    relFacts_nest (blockRel_facts hb) (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨rfl, rfl⟩
  | _, _, .ite (c := c) (md := md) (tss := tss) (tss' := tss') (ess := ess) (ess' := ess')
      ht he => by
    obtain ⟨t₁, t₂, t₃, t₄⟩ := blockRel_facts ht
    obtain ⟨e₁, e₂, e₃, e₄⟩ := blockRel_facts he
    have hD : Block.definedVars [Stmt.ite c tss' ess' md] false =
        Block.definedVars tss' false ++ Block.definedVars ess' false := by
      simp [Block.definedVars, Stmt.definedVars]
    have hX : readsOf (Stmt.ite c tss ess md) = c.toList ++ (readsOfB tss ++ readsOfB ess) := by
      simp only [readsOf, stmtCollect, stmtOwnCollect, List.flatMap_singleton', readsOfB]
    have hX' :
        readsOfB [Stmt.ite c tss' ess' md] = c.toList ++ (readsOfB tss' ++ readsOfB ess') := by
      simp only [readsOfB, stmtsCollect, stmtCollect, stmtOwnCollect, List.flatMap_singleton',
        List.append_nil]
    refine ⟨fun p hp hs => ⟨⟨t₁ p hp hs.1, e₁ p hp hs.2⟩, trivial⟩, fun x hx => ?_,
      fun e hE q hq => ?_, fun c' hc x e md' hce => ?_⟩
    · simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hx
      rw [hD, List.mem_append]
      exact hx.imp (t₂ x) (e₂ x)
    · simp only [hD, hX, List.mem_append]
      rw [hX', List.mem_append, List.mem_append] at hE
      rcases hE with hE | hE | hE
      · exact .inl ⟨e, .inl hE, hq⟩
      · exact (t₃ e hE q hq).imp (fun ⟨e₀, h₀, hq₀⟩ => ⟨e₀, .inr (.inl h₀), hq₀⟩) .inl
      · exact (e₃ e hE q hq).imp (fun ⟨e₀, h₀, hq₀⟩ => ⟨e₀, .inr (.inr h₀), hq₀⟩) .inr
    · simp only [stmtsCmds, stmtCmds, List.append_nil, List.mem_append] at hc ⊢
      exact hc.imp (t₄ c' · x e md' hce) (e₄ c' · x e md' hce)
  | _, _, .loop (g := g) (m := m) (inv := inv) (body := body) (body' := body') (md := md) n _
      hb => by
    obtain ⟨b₁, b₂, b₃, b₄⟩ := blockRel_facts hb
    have pEA := entryAsserts_passive (P := Expression) n inv md
    have pEU := entryAssumes_passive (P := Expression) n inv md
    have pMid := midAssumes_passive (P := Expression) n inv md
    have pMA := maintainAsserts_passive (P := Expression) n inv md
    have pPost := measurePost_passive (P := Expression) (mp := mp) n m md
    have pEx := exitAssumes_passive (P := Expression) n g inv md
    have hsrc : ∀ e ∈ Statement.loopExprs g m inv, e ∈ readsOf (.loop g m inv body md) :=
      fun e he => List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_singleton_self e⟩)
    have hinv : ∀ e, InvExpr inv e → e ∈ readsOf (.loop g m inv body md) := fun e ⟨p, hp, he⟩ =>
      hsrc e (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, he.symm⟩))
    have hDv : Block.definedVars (Stmt.invChecked mp n g m inv body' md) false =
        Block.definedVars (measurePre mp (C := Command) n m md) false ++
          Block.definedVars body' false := by
      simp only [Stmt.invChecked, loopBody, Block.definedVars_append, (pEA.defs false).1,
        (pEU.defs false).1, (pMid.defs false).1, (pMA.defs false).1, (pPost.defs false).1,
        (pEx.defs false).1, Block.definedVars, Stmt.definedVars, Bool.false_eq_true,
        ↓reduceIte, List.append_nil, List.nil_append]
    have hsnap : ∀ me, m = some me → measureIdent mp (P := Expression) n ∈
        Block.definedVars (Stmt.invChecked mp n g m inv body' md) false := fun me hm =>
      hDv ▸ List.mem_append_left _ (by subst hm; simp [measurePre, Block.definedVars, HasInit.init,
        Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
    refine ⟨fun p hp hs => ?_, fun x hx => ?_, fun e he q hq => ?_, fun c hc x e md' hce => ?_⟩
    · have hpre : Statements.AllDeclTys p (measurePre mp (C := Command) n m md) := by
        cases m <;> trivial
      simp only [Stmt.invChecked, loopBody, Statements.allDeclTys_append, Statements.AllDeclTys,
        Statement.AllDeclTys, b₁ p hp hs, hpre, (passive_facts pEA).1 p, (passive_facts pEU).1 p,
        (passive_facts pMid).1 p, (passive_facts pMA).1 p, (passive_facts pPost).1 p,
        (passive_facts pEx).1 p, and_self]
    · exact hDv ▸ List.mem_append_right _ (b₂ x hx)
    · simp only [Stmt.invChecked, loopBody, readsOfB, stmtsCollect_append, List.mem_append] at he
      rcases he with ((he | he) | he) | he
      · exact .inl ⟨e, hinv e ((passive_facts pEA).2.1 e he), hq⟩
      · exact .inl ⟨e, hinv e ((passive_facts pEU).2.1 e he), hq⟩
      · simp only [stmtsCollect, stmtCollect, stmtOwnCollect, List.append_nil,
          List.mem_append] at he
        rcases he with he | he
        · exact .inl ⟨e, hsrc e (List.mem_append_left _ (List.mem_append_left _
            (by simpa [Statement.loopExprs] using he))), hq⟩
        change e ∈ readsOfB (midAssumes n inv md ++ measurePre mp n m md ++ body' ++
          maintainAsserts n inv md ++ measurePost mp n m md) at he
        simp only [readsOfB, stmtsCollect_append, List.mem_append] at he
        rcases he with (((he | he) | he) | he) | he
        · exact .inl ⟨e, hinv e ((passive_facts pMid).2.1 e he), hq⟩
        · cases m with
          | none => simp [measurePre, stmtsCollect] at he
          | some me =>
            simp only [measurePre, stmtsCollect, stmtCollect, stmtOwnCollect,
              cmdCollect, HasInit.init, HasPassiveCmds.check, Statement.cmdExprs,
              Cmd.readExprs, Statement.cmdTyArgs, CmdExt.initTypes, Cmd.initTypes,
              List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
              ExprOrNondet.toList,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact .inl ⟨e, hsrc e (by simp [Statement.loopExprs]), hq⟩
            · have hq' := freeVars_not _ q hq
              simp only [HasIntOps.lt, HasFvar.mkTypedFvar, HasInt.zero, LExpr.intConst,
                intLt_opExpr_eq, LExpr.freeVars_app, LExpr.freeVars_op,
                LExpr.freeVars_read_identifier, LExpr.freeVars_const,
                List.nil_append, List.append_nil, List.mem_singleton] at hq'
              exact .inr (hq' ▸ hsnap me rfl)
        · exact (b₃ e he q hq).imp (fun ⟨e₀, h₀, hq₀⟩ => ⟨e₀, List.mem_append_right _ h₀, hq₀⟩)
            (fun h => hDv ▸ List.mem_append_right _ h)
        · exact .inl ⟨e, hinv e ((passive_facts pMA).2.1 e he), hq⟩
        · obtain ⟨me, rfl, rfl⟩ := (passive_facts pPost).2.1 e he
          simp only [decExpr, HasIntOps.lt, HasFvar.mkTypedFvar, intLt_opExpr_eq,
            LExpr.freeVars_app, LExpr.freeVars_op, LExpr.freeVars_read_identifier, List.nil_append,
            List.mem_append,
            List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact .inl ⟨me, hsrc me (by simp [Statement.loopExprs]), hq⟩
          · exact .inr (hsnap me rfl)
      · rcases (passive_facts pEx).2.1 e he with he | ⟨g', rfl, rfl⟩
        · exact .inl ⟨e, hinv e he, hq⟩
        · exact .inl ⟨g', hsrc g' (by simp [Statement.loopExprs, ExprOrNondet.toList]),
            freeVars_not g' q hq⟩
    · subst hce
      have hns : ∀ {R} {l : Statements}, PassiveOver R l →
          CmdExt.cmd (.set x e md') ∉ stmtsCmds l :=
        fun h hm => (passive_facts h).2.2 _ hm x e md' rfl
      simp only [Stmt.invChecked, loopBody, stmtsCmds_append, List.mem_append, stmtsCmds, stmtCmds,
        List.append_nil] at hc
      rcases hc with ((hc | hc) | ((((hc | hc) | hc) | hc) | hc)) | hc
      all_goals first
        | exact absurd hc (hns ‹_›)
        | exact b₄ _ hc x e md' rfl
        | cases m <;> simp [measurePre, stmtsCmds, stmtCmds, HasInit.init,
            HasPassiveCmds.check] at hc

/-- **The checked form of a list adds only integer declarations, keeps every declaration, reads only
    what the list reads and what it declares, and adds no assignment** (`BlockRelFacts`). -/
private theorem blockRel_facts {E : List Expression.Ident} : ∀ {ss ss' : Statements},
    BlockRel mp E ss ss' → BlockRelFacts ss ss'
  | _, _, .nil => ⟨fun _ _ h => h, fun _ h => h, fun e he => by simp [readsOfB, stmtsCollect] at he,
      fun c hc => by simp [stmtsCmds] at hc⟩
  | _, _, .cons (s := s) (ss := ss) (rest := rest) (rest' := rest') hs hr => by
    obtain ⟨s₁, s₂, s₃, s₄⟩ := stmtRel_facts hs
    obtain ⟨r₁, r₂, r₃, r₄⟩ := blockRel_facts hr
    refine ⟨fun p hp h => (Statements.allDeclTys_append _ _).2 ⟨s₁ p hp h.1, r₁ p hp h.2⟩,
      fun x hx => ?_, fun e he q hq => ?_, fun c hc x e md hce => ?_⟩
    · simp only [Block.definedVars, List.mem_append] at hx
      rw [Block.definedVars_append, List.mem_append]
      exact hx.imp (s₂ x) (r₂ x)
    · rw [readsOfB, stmtsCollect_append, List.mem_append] at he
      simp only [Block.definedVars_append, readsOfB, stmtsCollect, List.mem_append]
      rcases he with he | he
      · exact (s₃ e he q hq).imp (fun ⟨e₀, h₀, hq₀⟩ => ⟨e₀, .inl h₀, hq₀⟩) .inl
      · exact (r₃ e he q hq).imp (fun ⟨e₀, h₀, hq₀⟩ => ⟨e₀, .inr h₀, hq₀⟩) .inr
    · rw [stmtsCmds_append, List.mem_append] at hc
      simp only [stmtsCmds, List.mem_append]
      exact hc.imp (s₄ c · x e md hce) (r₄ c · x e md hce)
end

/-! ## The polymorphic bodies after the phase -/

/-- **A polymorphic body with its loops' checks inserted keeps what `PolyBodiesTypeSpec.typed`
    states of it**, when its procedure's contract and the body mention no snapshot-prefixed name
    and the body is typed in a context with the facts the checks need (`CheckCtx`) and no
    constructor under a name of `twinNames`. -/
theorem blockRel_polyBody {q : Core.Procedure} {ss ss' : Statements} (hr : BlockRel mp [] ss ss')
    (hcav : ContractNamesAvoid (insertLoopReservedOf mp) q) (hav : blockNamesAvoid
        (insertLoopReservedOf mp) ss)
    {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    (hw : StatementsWellTyped P C ts [] ss ts')
    (hts : ∀ x, ts.find? x = Imperative.WP.Tys.get? q.paramTys x) (hk : CheckCtx C)
    (htw : ∀ n ∈ twinNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false)
    (hok : StmtsOk (fun x => (Imperative.WP.Tys.get? q.paramTys x).isSome ∨
      x ∈ Block.definedVars ss false) (fun _ => True) ss) :
    (∃ (P : Program) (C : LContext CoreLParams) (ts ts' : TypeScopes),
      StatementsWellTyped P C ts [] ss' ts' ∧
        (∀ x, ts.find? x = Imperative.WP.Tys.get? q.paramTys x) ∧
        KnownTypesExtends Core.KnownTypes C.knownTypes ∧
        (∀ n ∈ twinNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) ∧
        ∀ n ∈ loopCheckOpNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) ∧
    StmtsOk (fun x => (Imperative.WP.Tys.get? q.paramTys x).isSome ∨
      x ∈ Block.definedVars ss' false) (fun _ => True) ss' ∧
    Block.fvarTypesWellAnnotated (fun x => Imperative.WP.Tys.get? q.paramTys x) ss' := by
  have hN : NoRes mp ts := fun x hx => Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    nomatch hx.symm.trans (hcav.1 x (mem_contractEntryNames ((hts x).symm.trans h)))
  obtain ⟨ts₂', hw', -, -⟩ :=
    blockRel_wellTypedSpec hw hr hav hk hN ⟨fun _ _ => rfl, fun x hx _ => hN x hx⟩
  obtain ⟨-, f₂, f₃, f₄⟩ := blockRel_facts hr
  obtain ⟨hE, hS⟩ := hok
  have hf := Core.Specification.Analysis.WPPipeline.StatementsWellTyped.facts (Gr := False) []
    hw' (fun x T h => (hts x).symm.trans h) False.elim fun _ _ _ _ => BlockFacts.nil
  rw [List.append_nil] at hf
  refine ⟨⟨_, _, _, _, hw', hts, hk.1, univCtx_names htw⟩,
    ⟨fun e he => ⟨fun v hv => ?_, fun _ _ => trivial⟩,
    fun c hc x e md hce => (hS c (f₄ c hc x e md hce) x e md hce).imp id (f₂ x)⟩, hf.1⟩
  exact (f₃ e he v hv).elim (fun ⟨e₀, h₀, hv₀⟩ => ((hE e₀ h₀).1 v hv₀).imp id (f₂ _)) .inr

/-- **A body rewrite inserting loop checks keeps the polymorphic bodies typed by the type
    checker's rules** (`PolyBodiesTypeSpec`), on a program with no snapshot-prefixed name whose
    polymorphic bodies are typed in a context registering the integer type. -/
theorem polyBodiesTypeSpec_insertLoop {p p' : Program}
    (hrel : List.Rel₂ (Core.Decl.BodyRel (BlockRel mp [])) p.decls p'.decls)
    (hX : ProgramNamesUnreserved (insertLoopReservedOf mp) p) (hI : PolyBodiesIntKnown p)
    (hT : PolyBodiesTypeSpec p) : PolyBodiesTypeSpec p' := by
  refine ⟨fun q' md' hq' hta ss' o hb' => ?_, fun q' md' hq' hta ss' o hb' => ?_,
    fun q' md' hq' hta => ?_⟩
  all_goals obtain ⟨d, hd, ⟨q, md, ss, ss'', o', rfl, hbq, hr, hed⟩ | ⟨-, rfl⟩⟩ :=
    BodyRewrite.bodyRewrite_decl hrel hq'
  all_goals try (injection hed with hq hmd; subst hq hmd)
  · obtain ⟨rfl, rfl⟩ : ss'' = ss' ∧ o' = o := by simpa using hb'
    obtain ⟨P, C, ts, ts', hw, hts, hK, htw, hlc⟩ := hI q md' hd hta ss o' hbq
    exact blockRel_polyBody hr (hX.1 q md' hd).1 ((hX.1 q md' hd).2 ss o' hbq) hw hts ⟨hK, hlc⟩
      htw (hT.typed q md' hd hta ss o' hbq).2.1
  · exact hT.typed q' md' hd hta ss' o hb'
  · obtain ⟨rfl, rfl⟩ : ss'' = ss' ∧ o' = o := by simpa using hb'
    exact (blockRel_facts hr).1 _ ⟨.int, rfl, by simp [LMonoTy.freeVars, LMonoTys.freeVars]⟩
      (hT.declTys q md' hd hta ss o' hbq)
  · exact hT.declTys q' md' hd hta ss' o hb'
  · obtain ⟨hm, hd'⟩ := hT.mono q md' hd hta
    refine ⟨(initTypesMono_of_blockRel hbq hr).trans hm, fun ss' o hb' => ?_⟩
    obtain ⟨rfl, rfl⟩ : ss'' = ss' ∧ o' = o := by simpa using hb'
    exact (blockRel_facts hr).1 _ ⟨.int, rfl⟩ (hd' ss o' hbq)
  · exact hT.mono q' md' hd hta

/-- **The phase inserting loop checks keeps the polymorphic bodies typed by the type checker's
    rules** (`PolyBodiesTypeSpec`): from a well-formed generator state, on a program with no
    snapshot-prefixed name whose polymorphic bodies are typed in a context registering the integer
    type (`PolyBodiesIntKnown`). -/
theorem insertLoopPhase_polyBodiesTypeSpec {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p')
    (hs : s.genState.WF) (hX : ProgramNamesUnreserved
      (insertLoopReservedOf (InsertLoopInvAsserts.chosenPrefix p)) p)
    (hI : PolyBodiesIntKnown p) (hT : PolyBodiesTypeSpec p) : PolyBodiesTypeSpec p' :=
  polyBodiesTypeSpec_insertLoop (insertLoopPhase_rel h hs) hX hI hT

end Core.Specification.Analysis.WPPipeline.InsertLoopPhase

end -- public section
