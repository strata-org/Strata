/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.LowerDynamicCorrect
import all Strata.Languages.Cortex.LowerDynamicCorrect
import all Strata.Languages.Cortex.LowerDynamicRen
import all Strata.Languages.Cortex.LowerDynamicProps
import all Strata.Languages.Cortex.LowerDynamic
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.DL.Lambda.Denote.LExprDenoteTyRename
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all StrataTest.Languages.Cortex.HeapModelHelpers
import Strata.Languages.Cortex.TypedRunProps
import all StrataTest.Languages.Cortex.InitEnvWFExamples
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Init.Data.String.TakeDrop

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

attribute [local semireducible]
  Lambda.LExpr.LExpr.getVars Lambda.LExpr.getOps Lambda.LExpr.getConsts
  Lambda.LExpr.collectFvarNames Lambda.LExpr.hasAbs Lambda.LExpr.hasBVar Lambda.LExpr.size
  Lambda.LExpr.eraseTypes Lambda.LExpr.freeVars Lambda.LExpr.substK Lambda.LExpr.liftBVars
  Lambda.LExpr.betaReduceK Lambda.LExpr.bvarUsed Lambda.LExpr.maxBvarMultiplicity
  Lambda.LExpr.noBetaRedex Lambda.LExpr.fullyAnnotated Lambda.LExpr.varClose
  Lambda.LExpr.lcAt Lambda.LExpr.substFvar Lambda.LExpr.substFvarLifting
  Lambda.LExpr.substFvars.substFvarsAux Lambda.LExpr.substFvarsBy
  Lambda.LExpr.substOps.substOpsAux Lambda.LExpr.substFvarsLifting.go
  Lambda.LExpr.replaceUserProvidedType Lambda.LExpr.allUserProvidedTypes
  Lambda.LExpr.binderAnnotations Lambda.LExpr.fvarAnnotations Lambda.LExpr.annotateFvars
  Lambda.LExpr.mapFvarNames Lambda.LExpr.opAnnots

/-! # The premises of the correctness of `LowerDynamic` hold together

The program `noComposites` of `InitEnvWFExamples` is the input; its model of the references and
of the heap API is the input's factory, and the output's factory is that model pulled back along
the renaming of `$Box` to `$Dynamic`, its carriers and its operators renamed.

## Key results

- `lowerDynamic_nonvacuous`: the premises of `lowerDynamic_overapproximates` hold together on
  `noComposites`, with the entry of `main` and related initial environments, and the
  theorem gives the output's initial environment's well-formedness.
- `lowerDynamic_boxed_nonvacuous`: the same on `boxed`, whose procedure `g` boxes the integer
  `1` into a `$Dynamic` local, which `LowerDynamic` lowers to the constructor `$Box$int` of the
  datatype `$Box` it declares.
- `noBox_facRen`: `FacRen` holds of a factory that declares the constant `$NoBox` of `$Box`, the
  one constructor of the datatype `$Box` that `LowerDynamic` declares when it boxes no type, as on
  the pipeline that encodes the heap through the heap API.
-/

namespace Cortex.LowerDynamic.Examples

open Imperative Lambda Cortex.Sem Cortex.Sem.HeapModel Cortex.Sem.InitEnvWFExamples

/-- The entry of `main`: its frame, without postconditions. -/
private def mainEntry : Entry := ⟨mainFrame, []⟩

/-- The carriers of the output: the input's pulled back. -/
private abbrev carrier' : TyConstrInterp := pullTc boxTy dynamicTy carrier

private instance carrier'_inhabited : TyConstrInterp.AllInhabited carrier' where
  inhabited _ _ := SortDenote.inhabited carrier carrier_inhabited.inhabited _

/-- The operators of the output: the input's at the names and sorts read back. -/
private noncomputable def opI' : OpInterp carrier' := fun n s =>
  cast (sortDenote_pullTc box_reserved.1 carrier s).symm (opI (boxOp n) (s.renCon boxTy dynamicTy))

/-- The output's negation is Boolean negation. -/
private theorem opI'_not :
    opI' "Bool.Not" (.tcons "arrow" [.tcons "bool" [], .tcons "bool" []]) =
      fun (b : Bool) => !b := by
  unfold opI'
  rw [boxOp_eq_self (n := "Bool.Not") (by decide) (by decide) (by decide)]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  have h2 : (LSort.tcons "arrow" [.tcons "bool" [], .tcons "bool" []]).renCon boxTy dynamicTy =
      .tcons "arrow" [.tcons "bool" [], .tcons "bool" []] := by
    simp [LSort.renCon, LSort.renCon.map, boxTy]
  rw [h2]
  rfl
/-- A name whose first character is not followed by `Any` is not a `$Any…` name. -/
private theorem noAny (n : String) (h : ¬ "$Any".toList <+: n.toList) :
    n.startsWith "$Any" = false := by
  rw [String.startsWith_string_eq_false_iff]
  exact h

/-- The output's factory: the functions of the input's, and the pulled-back model. -/
private noncomputable abbrev fac' : Core.Expression.Factory :=
  HeapModel.fac apiNames carrier' opI' opI'_not

/-- The output's factory pulls back the input's; the input's has no constructor. -/
private theorem facRen : FacRen boxTy dynamicTy boxOp fac fac' where
  model :=
    { tc := rfl
      op := fun _ _ => cast_heq _ _
      tyVar := fun _ => by
        show LSort.bool = LSort.bool.renCon boxTy dynamicTy
        simp [LSort.bool, LSort.renCon, LSort.renCon.map, boxTy] }
  funcs := rfl
  ctors c hc hcon := by simp [(funcs_shape (mem_funcs hc)).1] at hcon
  safe := safeValues_of_nullary (fun c hc hcon => by simp [(funcs_shape (mem_funcs hc)).1] at hcon)
    nullable_null

/-- The output's heap the runs start from: the input's, its sort read in the output. -/
private def heap₀' : SemValue :=
  ⟨carrier', .tcons "Heap" [], cast (sortDenote_pullTc box_reserved.1 carrier _).symm heap₀.val⟩

/-- The output's heap has the element of the input's. -/
private theorem heap_heq : HEq heap₀.val heap₀'.val := by
  simp only [heap₀']
  exact (cast_heq _ _).symm

/-- The output's initial environment: `$entryHeap` bound to `heap₀'`. -/
private noncomputable def env₀' : Imperative.Env Core.Expression :=
  ⟨fun x => if x = entryHeapVar then some heap₀' else none, fac'⟩

/-- The initial environments are related. -/
private theorem rin : DynRin env₀ env₀' := by
  refine ⟨facRen, fun x => ?_,
    get_funcs funcs_nodup (g := (boolNotFunc (T := Core.CoreLParams)).func)
    (by simp [funcs])⟩
  simp only [env₀, env₀']
  split
  · refine .some ⟨rfl, rfl, by decide, ?_, heap_heq⟩
    show LSort.tcons "Heap" [] = (LSort.tcons "Heap" []).renCon boxTy dynamicTy
    simp [LSort.renCon, LSort.renCon.map, boxTy]
  · exact .none

/-- **The premises of `lowerDynamic_overapproximates` hold together.** On `noComposites`: the
pass succeeds, the input reads back after it, `$Box` and `$Dynamic` name no type, and the
program has no field and no composite; the entry of `main` is an entry of `main` with a
lowering; the initial environments are related and the input's is well formed. The theorem then
gives that the output's initial environment is well formed for the lowered entry. -/
theorem lowerDynamic_nonvacuous (params : Core.Logic.InitEnvWFParams) :
    ∃ p' st', run noComposites = .ok p' ∧ CtxReady (Program.unordered noComposites).ctx ∧
      NamesFree boxTy dynamicTy (Program.unordered noComposites).ctx ∧
      MangleStable dynamicTy boxTy (Program.unordered noComposites).ctx ∧
      BoxNamesFree (Program.unordered noComposites).ctx ∧
      dynFrame mainEntry = some st' ∧ DynFramePre (Program.unordered noComposites).ctx mainEntry ∧
      DynRin env₀ env₀' ∧
      (EventLang.cortex (.unordered noComposites)).initEnvWF params mainEntry env₀ ∧
      (EventLang.cortex (.unordered p')).initEnvWF params st' env₀' := by
  obtain ⟨p', hrun⟩ : ∃ p', run noComposites = .ok p' := ⟨_, rfl⟩
  have hready : CtxReady (Program.unordered noComposites).ctx := by
    refine ⟨nofun, nofun, nofun, fun pr hpr => ?_, nofun, nofun⟩
    simp only [Program.ctx, noComposites, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl <;> refine ⟨nofun, nofun, nofun, fun b hb => ?_⟩ <;> cases hb <;>
      constructor <;>
      simp [bodyExprs, oneBlock, mainBody, LowerGlobals.cmdExprs, LowerGlobals.eOrN,
        TransferCmd.guards, BoxReady, CmdReady, cmdTys, ltyHasCon, Expr.hasCon,
        Expr.opNames, dynAnnotated, MetaData.exprs, MetaData.empty, LConst.hasCon,
        LConst.dataNames, LMonoTy.int, LMonoTy.hasCon, LMonoTy.hasCon.list, boxTy]
  have hnames : NamesFree boxTy dynamicTy (Program.unordered noComposites).ctx :=
    ⟨nofun, nofun, nofun, ⟨noAny boxTy (by simp [boxTy]), noAny dynamicTy (by simp [dynamicTy])⟩,
      by decide, by decide, by decide⟩
  have hmangle : MangleStable dynamicTy boxTy (Program.unordered noComposites).ctx := nofun
  have hbox : BoxNamesFree (Program.unordered noComposites).ctx := nofun
  have hpre : DynFramePre (Program.unordered noComposites).ctx mainEntry :=
    ⟨_, rfl, rfl, rfl⟩
  have hwf : CortexInitEnvWF (Program.unordered noComposites).ctx params mainFrame env₀ :=
    initEnvWF_of params (by decide) nofun (by decide) (by simp [programFields, Program.ctx,
      noComposites]) (procsWF rfl) (by simp [Program.ctx, noComposites]) rfl
  exact ⟨p', _, hrun, hready, hnames, hmangle, hbox, rfl, hpre, rin, hwf,
    (lowerDynamic_overapproximates hrun hready hnames hmangle hbox params mainEntry _ rfl hpre
      env₀ env₀' rin hwf).2.2.2⟩

/-! ## A program that boxes a value -/

/-- The body of `g`: `init d : $Dynamic := $toDynamic(1)`, boxing an `int`. -/
private def boxBody : Body :=
  oneBlock [.cmd (.init ⟨"d", ()⟩ (.forAll [] (tcon dynamicTy))
    (.det (toDynamic .int (.intConst Core.coreLoc 1))) .empty)]

/-- `noComposites` with `g` boxing the integer `1`. -/
private def boxed : UnorderedProgram :=
  { composites := [],
    procedures := [
      { name := "g", inputs := [], outputs := [], throws := none, body := some boxBody },
      { name := "main", inputs := [], outputs := [], throws := none, body := some mainBody }] }

/-- `LowerDynamic` lowers the boxing of `g` to the constructor `$Box$int`. -/
private def boxedRhs (Γ : UnorderedProgram) : Option Expr := do
  let b ← (← Γ.findProcedure? "g").body
  let (_, blk) ← b.cfg.blocks.head?
  match blk.cmds.head? with
  | some (IRCmd.cmd (.init _ _ (.det e) _)) => some e
  | _ => none

/-- **The premises of `lowerDynamic_overapproximates` hold together on a program that boxes a
value.** On `boxed`: the pass succeeds and lowers `$toDynamic(1)` to `$Box$int(1)`, the input
reads back after it, `$Box` and `$Dynamic` name no type, and the program has no field and no
composite; the entry of `main`, which calls `g`, is an entry of `main` with a lowering; the
initial environments are related and the input's is well formed. The theorem then gives that the
output's initial environment is well formed for the lowered entry. -/
theorem lowerDynamic_boxed_nonvacuous (params : Core.Logic.InitEnvWFParams) :
    ∃ p' st', run boxed = .ok p' ∧
      boxedRhs p' = some (.app Core.coreLoc
        (mkOpAt "$Box$int" (.arrow .int (tcon boxTy))) (.intConst Core.coreLoc 1)) ∧
      CtxReady (Program.unordered boxed).ctx ∧
      NamesFree boxTy dynamicTy (Program.unordered boxed).ctx ∧
      MangleStable dynamicTy boxTy (Program.unordered boxed).ctx ∧
      BoxNamesFree (Program.unordered boxed).ctx ∧
      dynFrame mainEntry = some st' ∧ DynFramePre (Program.unordered boxed).ctx mainEntry ∧
      DynRin env₀ env₀' ∧
      (EventLang.cortex (.unordered boxed)).initEnvWF params mainEntry env₀ ∧
      (EventLang.cortex (.unordered p')).initEnvWF params st' env₀' := by
  obtain ⟨p', hrun⟩ : ∃ p', run boxed = .ok p' := ⟨_, rfl⟩
  have hrhs : boxedRhs p' = some (.app Core.coreLoc
      (mkOpAt "$Box$int" (.arrow .int (tcon boxTy))) (.intConst Core.coreLoc 1)) := by
    cases hrun; rfl
  have hop : boxOp "$toDynamic" = "$toDynamic" := boxOp_eq_self (by decide) (by decide) (by decide)
  have hready : CtxReady (Program.unordered boxed).ctx := by
    refine ⟨nofun, nofun, nofun, fun pr hpr => ?_, nofun, nofun⟩
    simp only [Program.ctx, boxed, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl <;> refine ⟨nofun, nofun, nofun, fun b hb => ?_⟩ <;> cases hb <;>
      constructor <;>
      simp [bodyExprs, oneBlock, mainBody, boxBody, toDynamic, LowerGlobals.cmdExprs,
        LowerGlobals.eOrN, TransferCmd.guards, BoxReady, CmdReady, cmdTys, ltyHasCon,
        Expr.hasCon, Expr.opNames, dynAnnotated, MetaData.exprs, MetaData.empty, LConst.hasCon,
        LConst.dataNames, LMonoTy.int, LMonoTy.hasCon, LMonoTy.hasCon.list, boxTy, dynamicTy,
        toDynamicOp, fromDynamicOp, tcon, hop]
  have hnames : NamesFree boxTy dynamicTy (Program.unordered boxed).ctx :=
    ⟨nofun, nofun, nofun, ⟨noAny boxTy (by simp [boxTy]), noAny dynamicTy (by simp [dynamicTy])⟩,
      by decide, by decide, by decide⟩
  have hmangle : MangleStable dynamicTy boxTy (Program.unordered boxed).ctx := nofun
  have hbox : BoxNamesFree (Program.unordered boxed).ctx := nofun
  have hpre : DynFramePre (Program.unordered boxed).ctx mainEntry :=
    ⟨_, rfl, rfl, rfl⟩
  have hwf : CortexInitEnvWF (Program.unordered boxed).ctx params mainFrame env₀ :=
    initEnvWF_of params (by decide) nofun (by decide) (by simp [programFields, Program.ctx,
      boxed]) (fun p hp b hb => by
        simp only [Program.ctx, boxed, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> cases hb <;> exact ⟨.nil, .nil, rfl⟩)
      (by simp [Program.ctx, boxed]) rfl
  exact ⟨p', _, hrun, hrhs, hready, hnames, hmangle, hbox, rfl, hpre, rin, hwf,
    (lowerDynamic_overapproximates hrun hready hnames hmangle hbox params mainEntry _ rfl hpre
      env₀ env₀' rin hwf).2.2.2⟩

/-! ## A factory that declares `$NoBox` -/

/-- The constructor `$NoBox : $Box`. -/
private def noBox : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨"$NoBox", ()⟩ (isConstr := true) (inputs := []) (output := .tcons boxTy [])

/-- The factory that declares `$NoBox`. -/
private def noBoxFactory : Factory Core.CoreLParams := FactoryG.ofArray #[noBox]

/-- The one function of the factory is `$NoBox`. -/
private theorem mem_noBox {g : LFunc Core.CoreLParams} (h : g ∈ noBoxFactory.toArray) :
    g = noBox := by
  simpa using FactoryG.ofArray_mem h

/-- `$NoBox` is a function of the factory. -/
private theorem noBox_mem : noBox ∈ noBoxFactory.toArray := by
  have hg : noBoxFactory[noBox.name.name]? = some noBox :=
    FactoryG.get?_ofArray_of_mem (by simp) (by decide)
  have he := FactoryG.getElem_mem_toArray _ _ (FactoryG.getElem?_some_implies_mem hg)
  rwa [FactoryG.getElem?_some_getElem hg] at he

/-- `$NoBox` has no inputs. -/
private theorem noBox_inputs (vt : TyVarVal) :
    noBox.inputs.values.map (LMonoTy.substTyVars vt) = [] := rfl

/-- A model of the factory with the carriers `tc` and the operators `op`, in which `$Box` has
one element. -/
private noncomputable def noBoxInterp (tc : TyConstrInterp) [TyConstrInterp.AllInhabited tc]
    (op : OpInterp tc) (hs : ∀ v w : SortDenote tc (.tcons boxTy []), v = w) :
    Lambda.Interp noBoxFactory where
  tcInterp := tc
  opInterp := op
  allInhabited := inferInstance
  interpConsistent := by
    refine ⟨fun g hg body hb => ?_, fun g hg ceval hc => ?_⟩
    · rw [mem_noBox (FactoryG.getElem_mem_toArray _ _ hg)] at hb
      cases hb
    · rw [mem_noBox (FactoryG.getElem_mem_toArray _ _ hg)] at hc
      cases hc
  axiomsSatisfied g hg ax hax := by
    rw [mem_noBox (FactoryG.getElem_mem_toArray _ _ hg)] at hax
    cases hax
  constrConsistent := by
    refine ⟨fun f1 f2 h1 h2 _ _ hn => ?_, fun g hg _ vt a1 a2 _ => ?_, fun P hP s v hd => ?_⟩
    · exact absurd (by rw [mem_noBox h1, mem_noBox h2]) hn
    · obtain rfl := mem_noBox hg
      revert a1 a2
      rw [noBox_inputs]
      rintro ⟨⟩ ⟨⟩
      exact fun _ => rfl
    · obtain ⟨g, hg, -, vt, rfl⟩ := hd
      obtain rfl := mem_noBox hg
      rw [hs v (constrApp tc op noBox vt .nil)]
      exact hP noBox noBox_mem rfl vt .nil trivial

/-- The carriers of the input: every type constructor has one element. -/
private abbrev unitTc : TyConstrInterp := fun _ _ => Unit

private instance unitTc_inhabited : TyConstrInterp.AllInhabited unitTc where
  inhabited _ _ := ⟨()⟩

/-- The operators of the input: `NullableRef..isNull` holds of every value, and every other
operator is the default element of its sort. -/
private noncomputable def unitOp : OpInterp unitTc
  | "NullableRef..isNull", .tcons "arrow" [_, .tcons "bool" []] => fun _ => true
  | _, s => @default _ (SortDenote.inhabited unitTc unitTc_inhabited.inhabited s)

private instance unitTc'_inhabited : TyConstrInterp.AllInhabited (pullTc boxTy dynamicTy unitTc)
    where
  inhabited _ _ := SortDenote.inhabited unitTc unitTc_inhabited.inhabited _

/-- The operators of the output: the input's at the names and sorts read back. -/
private noncomputable def unitOp' : OpInterp (pullTc boxTy dynamicTy unitTc) := fun n s =>
  cast (sortDenote_pullTc box_reserved.1 unitTc s).symm
    (unitOp (boxOp n) (s.renCon boxTy dynamicTy))

/-- The input: the factory with one-element carriers. -/
private noncomputable def noBoxF : Fac :=
  ⟨noBoxFactory, noBoxInterp unitTc unitOp fun _ _ => rfl, fun _ => .bool⟩

/-- The output: the factory with the carriers and operators pulled back. -/
private noncomputable def noBoxF' : Fac :=
  ⟨noBoxFactory, noBoxInterp (pullTc boxTy dynamicTy unitTc) unitOp' fun v w =>
    eq_of_heq ((cast_heq (sortDenote_box unitTc) v).symm.trans
      ((heq_of_eq rfl).trans (cast_heq (sortDenote_box unitTc) w))), fun _ => .bool⟩

/-- `NullableRef..isNull` holds of the value of the nullable type `t` in the input's model. -/
private theorem unit_isNull (t : LMonoTy) (ht : isNullableTy t = true) :
    apiHolds noBoxF [("$o", ⟨unitTc, t.substTyVars fun _ => .bool, default⟩)]
      (isNullT t (apiVar "$o")) := by
  unfold apiHolds isNullT nullableName
  apply (LExpr.denoteEval_eq_mk_iff (M := noBoxF) (τ := .bool) rfl).mpr
  rcases nullable_cases ht with rfl | rfl
  all_goals
    refine ⟨defines_of (by simp [noBoxF, noBoxInterp]) (by simp [apiCall, apiVar, LExpr.mkApp,
      LExpr.LExpr.getVars]), LExpr.typeCheck_to_HasTypeA rfl, ?_⟩
    apply denote_eq_of_Denotes
    case hd =>
      dsimp (config := {decide := true}) only [apiCall, apiVar, mkApp, mkFvar, List.foldl,
        List.foldr, LExpr.annotateFvars, ValStore.ann, bindStore, List.lookup, Option.map]
      repeat (any_goals (first | exact LExpr.typeCheck_to_HasTypeA rfl |
        exact Denotes.fvar_bind rfl rfl | denotes_step))
    case hv =>
      rw [show toString "NullableRef" ++ toString "..isNull" = "NullableRef..isNull" by decide]
      rfl

/-- Every nullable type has a null value in the input's model, `()`. -/
private theorem unit_null (t : LMonoTy) (ht : isNullableTy t = true) :
    ∃ v, IsOfTy noBoxF v t ∧ apiHolds noBoxF [("$o", v)] (isNullT t (apiVar "$o")) :=
  ⟨_, ⟨rfl, by rcases nullable_cases ht with rfl | rfl <;> rfl⟩, unit_isNull t ht⟩

/-- **`FacRen` holds of a factory that declares `$NoBox`**: `boxOp` reads `$NoBox` as itself,
and the constant `$NoBox` is the one constructor. -/
theorem noBox_facRen : FacRen boxTy dynamicTy boxOp noBoxF noBoxF' where
  model :=
    { tc := rfl
      op := fun _ _ => cast_heq _ _
      tyVar := fun _ => by
        show LSort.bool = LSort.bool.renCon boxTy dynamicTy
        simp [LSort.bool, LSort.renCon, LSort.renCon.map, boxTy] }
  funcs := rfl
  ctors c hc _ := by
    obtain rfl := mem_noBox hc
    exact ⟨nofun, .inr (.inl ⟨boxOp_eq_self (by decide) (by decide) (by decide), rfl, rfl⟩)⟩
  safe := safeValues_of_nullary (fun c hc _ => by rw [mem_noBox hc]; rfl) unit_null

end Cortex.LowerDynamic.Examples
