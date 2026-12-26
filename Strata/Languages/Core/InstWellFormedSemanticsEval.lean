/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.StmtSemantics
public import Strata.DL.Imperative.CFGSemantics
public import Strata.Languages.Core.Procedure
public import Strata.Languages.Core.Factory
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import Strata.Util.ListMapProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Util.FuncAttr
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.Logic.SeparationUsingMapHeap
public import Strata.Languages.Core.FactoryWF

/-!
## `Imperative.WellFormedSemanticEval*` instances for Core

Core's evaluator is denotational (`Lambda.LExpr.denoteEval`, see `Core.Expression`).  This
module proves the `WellFormedSemanticEvalVal`/`Var`/`ExprCongr`/`Mono`/`Rename`/`Bool`/`Int`
/`SubstLits` laws for it, from the generic laws of `denoteEval`, and bundles them as
`coreEvaluator_WellFormedSemanticEval`.  Only the negation law needs a hypothesis on the
factory: that it resolves `Bool.Not` to Core's built-in negation, so that every consistent
interpretation interprets it as `!`.

It also provides the factory-membership facts `coreFactory_boolNot`, `coreFactory_intLt`,
`coreFactory_intLe`, `coreFactory_intGe`, `coreFactory_intGt`, `coreFactory_intAdd`,
`coreFactory_intSub`, `coreFactory_intMul`, `coreFactory_intDiv`, `coreFactory_intMod`,
`coreFactory_boolAnd`, `coreFactory_boolOr`, `coreFactory_boolImplies`, `coreFactory_strLt`,
`coreFactory_update`, `coreFactory_mapConst`, `coreFactory_mapSplit`, `coreFactory_mapSepConj`
and `coreFactory_mapSepImp`, sharing the generic `coreFactory_get?_of_mem`, and the operator
expressions `coreIntLeOpExpr` / `coreIntAddOpExpr`.

For operators with a concrete evaluator, `opInterp_of_concreteEval_subst` says that every
consistent model interprets the operator, at any instance of its type, as its concrete evaluator
computes (`opInterp_of_concreteEval` at the declared type), and `eval_op`, `eval_app1_op`,
`eval_app2_op`, `eval_app3_op` and `eval_app4_op` evaluate an operator applied to zero to four
values to its interpretation at them; `eval_app2_op_of_sort` says that any operator of type
`s → s → s` applied to two values of sort `s` evaluates to one.

For a function defined by a body whose formals and output have ground types,
`eval_call_of_interpConsistentBody` evaluates a saturated call to what the body evaluates to with
each formal bound to its actual's value; for a factory member and its stored body,
`Lambda.FactoryG.InterpConsistent.interpConsistentBody` supplies its consistency premise.
-/

---------------------------------------------------------------------

public section

namespace Core

open Imperative

abbrev CoreEval := SemanticEval Expression
abbrev CoreStore := SemanticStore Expression

/-- Core's evaluator is denotational evaluation. -/
theorem Expression.eval_eq (f : Expression.Factory) (σ : CoreStore) (e : Expression.Expr) :
    Expression.eval f σ e = Lambda.LExpr.denoteEval f σ e := rfl

/-- The free variables of a Core expression are the names of its `freeVars`. -/
private theorem mem_getFvars_iff {e : Expression.Expr} {x : CoreIdent} :
    x ∈ HasFvars.getFvars (P := Expression) e ↔ ∃ ty, (x, ty) ∈ e.freeVars := by
  show x ∈ Lambda.LExpr.LExpr.getVars e ↔ _
  rw [Lambda.getVars_eq_freeVars_idents]
  simp

/-- The Core evaluator produces only values of the factory and evaluates the Boolean
    constants to the factory's Booleans. -/
theorem coreEvaluator_WellFormedSemanticEvalVal (f : Expression.Factory) :
    WellFormedSemanticEvalVal (P := Expression) f where
  outputsAreValues := fun _ _ _ _ heval => Lambda.LExpr.denoteEval_tc heval
  eval_tt := fun _ => Lambda.LExpr.denoteEval_boolConst
  eval_ff := fun _ => Lambda.LExpr.denoteEval_boolConst

/-- The Core evaluator resolves free variables via the store: evaluating a free
    variable yields its store binding (on well-formed stores). -/
theorem coreEvaluator_WellFormedSemanticEvalVar (f : Expression.Factory) :
    WellFormedSemanticEvalVar (P := Expression) f := by
  intro e v σ hwfs hget
  cases e with
  | read m x ty =>
    simp only [HasFvar.getFvar, Option.some.injEq] at hget
    subst hget
    show Lambda.LExpr.denoteEval f σ (.read m x ty) = σ x
    cases hx : σ x with
    | none => exact Lambda.LExpr.denoteEval_fvar_none hx
    | some w => exact Lambda.LExpr.denoteEval_fvar hx (hwfs x w hx)
  | _ => simp [HasFvar.getFvar] at hget

/-- The Core evaluator agrees on stores that agree on the free variables of the
    expression. -/
theorem coreEvaluator_WellFormedSemanticEvalExprCongr (f : Expression.Factory) :
    WellFormedSemanticEvalExprCongr (P := Expression) f := by
  intro e σ σ' _ _ hagree
  exact Lambda.LExpr.denoteEval_congr e fun x ty hx => hagree x (mem_getFvars_iff.mpr ⟨ty, hx⟩)

/-- The Core evaluator is monotone under store extension. -/
theorem coreEvaluator_WellFormedSemanticEvalMono (f : Expression.Factory) :
    WellFormedSemanticEvalMono (P := Expression) f :=
  fun _ _ _ _ hext heval => Lambda.LExpr.denoteEval_mono hext heval

/-- The Core evaluator commutes with substituting variables for variables
    (`WellFormedSemanticEvalRename`): the substituted variables are re-annotated from the
    store, so renaming by a variable-only map is reading the store through it. -/
theorem coreEvaluator_WellFormedSemanticEvalRename (f : Expression.Factory) :
    WellFormedSemanticEvalRename (P := Expression) f := by
  intro e σ' sm _ hVarsDef
  show Lambda.LExpr.denoteEval f σ' (Lambda.LExpr.substFvars e sm) =
    Lambda.LExpr.denoteEval f (substStoreExpr σ' sm) e
  rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)]
  refine Lambda.LExpr.denoteEval_substFvarsBy _ e (fun x _ r _ hr => ?_) (fun x _ _ hn => ?_)
  · obtain ⟨y, hy, -⟩ := hVarsDef x r hr
    cases r with
    | read m z ty =>
      simp only [HasFvar.getFvar, Option.some.injEq] at hy
      subst hy
      refine .inl ⟨m, z, ty, rfl, ?_⟩
      simp [substStoreExpr, hr, HasFvar.getFvar]
    | _ => simp [HasFvar.getFvar] at hy
  · simp [substStoreExpr, hn]

/-- The Core evaluator commutes with a by-name free-variable rename
    (`WellFormedSemanticEvalRenameFvars`). -/
theorem coreEvaluator_WellFormedSemanticEvalRenameFvars (f : Expression.Factory) :
    WellFormedSemanticEvalRenameFvars (P := Expression) f := by
  intro e σ' subst _ _
  have hmap : ∀ g (e : Expression.Expr),
      Expression.mapFvarNames g e = Lambda.LExpr.mapFvarNames g e := by
    intro g e
    induction e <;> simp_all [Expression.mapFvarNames]
  show Lambda.LExpr.denoteEval f σ' (Expression.renameFvars e subst) = _
  rw [Expression.renameFvars, hmap, Lambda.LExpr.denoteEval_mapFvarNames (T := CoreLParams)]
  rfl

/-- The Core evaluator satisfies the well-formedness conditions that do not involve the Boolean
    or integer operations (variables, values, agreement on free variables, renaming). -/
theorem coreEvaluator_WellFormedSemanticEvalBase (f : Expression.Factory) :
    WellFormedSemanticEvalBase (P := Expression) f :=
  ⟨coreEvaluator_WellFormedSemanticEvalVar f, coreEvaluator_WellFormedSemanticEvalVal f,
    coreEvaluator_WellFormedSemanticEvalExprCongr f,
    coreEvaluator_WellFormedSemanticEvalRename f⟩

/-- Substituting variables by variables holding the same value, or by Boolean literals equal to
    the value, preserves evaluation (`WellFormedSemanticEvalSubstLits`). -/
theorem coreEvaluator_WellFormedSemanticEvalSubstLits (F : Expression.Factory) :
    WellFormedSemanticEvalSubstLits (P := Expression) F := by
  intro σ σ' _ _ sm e hsm hrest
  show Lambda.LExpr.denoteEval F σ' (Lambda.LExpr.substFvars e sm) = Lambda.LExpr.denoteEval F σ e
  rw [Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)]
  refine Lambda.LExpr.denoteEval_substFvarsBy _ e (fun x _ r _ hr => ?_)
    (fun x ty hx hn => hrest x (mem_getFvars_iff.mpr ⟨ty, hx⟩) hn)
  rcases hsm x r hr with ⟨y, hv | ⟨_, hv⟩, hy, -⟩ | ⟨rfl, hσ⟩ | ⟨rfl, hσ⟩
  · exact .inl ⟨_, y, _, hv, hy⟩
  · exact .inl ⟨_, y, _, hv, hy⟩
  · exact .inr ⟨_, true, rfl, hσ⟩
  · exact .inr ⟨_, false, rfl, hσ⟩

/-!
## `WellFormedSemanticEvalBool` for Core
-/

/-- In every consistent interpretation of a factory that resolves `Bool.Not` to Core's
    built-in negation, `Bool.Not` is interpreted as `!`. -/
theorem boolNot_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (b : Bool) :
    (model.opInterp "Bool.Not" (Lambda.LSort.mkArrow .bool [.bool]) b : Bool) = !b := by
  have hmem : "Bool.Not" ∈ factory :=
    Lambda.FactoryG.getElem?_some_implies_mem hlookup
  have hget : factory["Bool.Not"]'hmem = (Lambda.boolNotFunc (T := CoreLParams)).func :=
    Lambda.FactoryG.getElem?_some_getElem hlookup
  have hsome : (factory["Bool.Not"]'hmem).concreteEval.isSome = true := by rw [hget]; rfl
  obtain ⟨ceval, h_ceval_eq⟩ := Option.isSome_iff_exists.mp hsome
  have h_ic := model.interpConsistent.2 "Bool.Not" hmem ceval h_ceval_eq
  rw [hget] at h_ic h_ceval_eq
  unfold Lambda.LFuncG.InterpConsistentEval at h_ic
  have h_eval : ∀ opTy, ceval coreLoc opTy [.boolConst coreLoc b] = some (.boolConst coreLoc (!b)) := by
    intro opTy
    have key : (Lambda.boolNotFunc (T := CoreLParams)).func.concreteEval.bind
        (fun ce => ce coreLoc opTy [.boolConst coreLoc b]) = some (.boolConst coreLoc (!b)) := by
      cases b <;> rfl
    rw [h_ceval_eq, Option.bind_some] at key
    exact key
  have vt : Lambda.TyVarVal := fun _ => .bool
  have fv : Lambda.FreeVarVal CoreLParams model.tcInterp := fun _ s =>
    @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s)
  have h_inst :=
    h_ic vt fv coreLoc Lambda.Subst.empty [.boolConst coreLoc b] (.boolConst coreLoc (!b)) (h_eval _)
  have h_args : List.Rel₂ (Lambda.LExpr.HasTypeA (T := CoreLParams) (L := Lambda.Identifier CoreLParams.IDMeta) (I := CoreLParams.IDMeta) [])
      [.boolConst coreLoc b] [Lambda.LMonoTy.bool] := .cons (.const rfl) .nil
  have h_result : Lambda.LExpr.HasTypeA (T := CoreLParams) (L := Lambda.Identifier CoreLParams.IDMeta) (I := CoreLParams.IDMeta) [] (.boolConst coreLoc (!b)) .bool :=
    .const rfl
  have h_eq := h_inst (Lambda.LExpr.ctorsIn_all (by simp [Lambda.LExpr.ctorsIn, Lambda.LExpr.boolConst, Lambda.LConst.ctorsIn]))
    ((Lambda.LExpr.ctorsIn_iff _ _).1 (by simp [Lambda.LExpr.ctorsIn, Lambda.LExpr.boolConst, Lambda.LConst.ctorsIn])) h_args h_result
  have e1 : Lambda.LExpr.denote model.tcInterp model.opInterp fv vt HList.nil
      (Lambda.LExpr.boolConst (T := CoreLParams.mono) coreLoc (!b))
      (Lambda.LMonoTy.subst Lambda.Subst.empty (Lambda.boolNotFunc (T := CoreLParams)).func.output)
      h_result = !b :=
    Lambda.denote_boolConst _ _ _ _ _ _
  rw [e1] at h_eq
  change (!b) = model.opInterp "Bool.Not" (Lambda.LSort.mkArrow .bool [.bool])
    (Lambda.LExpr.denote model.tcInterp model.opInterp fv vt HList.nil
      (Lambda.LExpr.boolConst (T := CoreLParams.mono) coreLoc b) Lambda.LMonoTy.bool (.const rfl)) at h_eq
  have e2 : Lambda.LExpr.denote model.tcInterp model.opInterp fv vt HList.nil
      (Lambda.LExpr.boolConst (T := CoreLParams.mono) coreLoc b) Lambda.LMonoTy.bool (.const rfl) = b :=
    Lambda.denote_boolConst _ _ _ _ _ _
  rw [e2] at h_eq
  exact h_eq.symm

/-- `boolNotFunc`'s operator expression is the `Bool.Not` operator at `bool → bool`. -/
private theorem boolNot_opExpr :
    (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
      Lambda.LExpr.op (default : CoreExprMetadata) ⟨"Bool.Not", ()⟩ (some (Lambda.LMonoTy.arrow .bool .bool)) := rfl

/-- The Core evaluator respects Boolean negation when the factory resolves `Bool.Not`
    to Core's built-in negation. -/
theorem coreEvaluator_WellFormedSemanticEvalBool (f : Expression.Factory)
    (hBN : f.factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func) :
    Imperative.WellFormedSemanticEvalBool (P := Expression) f := by
  intro σ e
  have hevT : Expression.eval f σ Core.true = some (HasBool.ttVal f) :=
    Lambda.LExpr.denoteEval_boolConst
  have hevF : Expression.eval f σ Core.false = some (HasBool.ffVal f) :=
    Lambda.LExpr.denoteEval_boolConst
  have hTF : (some (HasBool.ttVal f) : Option Expression.Val) ≠ some (HasBool.ffVal f) :=
    fun h => HasBool.ttVal_ne_ffVal f (Option.some.inj h)
  have hApp : ∀ (e0 : Expression.Expr),
      (Expression.eval f σ e0 = some (HasBool.ttVal f) ↔
        Expression.eval f σ (Lambda.LExpr.app coreLoc (Lambda.boolNotFunc (T := CoreLParams)).opExpr e0)
          = some (HasBool.ffVal f)) ∧
      (Expression.eval f σ e0 = some (HasBool.ffVal f) ↔
        Expression.eval f σ (Lambda.LExpr.app coreLoc (Lambda.boolNotFunc (T := CoreLParams)).opExpr e0)
          = some (HasBool.ttVal f)) := by
    intro e0
    have key : ∀ b', Expression.eval f σ
        (Lambda.LExpr.app coreLoc (Lambda.boolNotFunc (T := CoreLParams)).opExpr e0) =
          some (Lambda.SemValue.ofBool f.model.tcInterp b') ↔
        Expression.eval f σ e0 = some (Lambda.SemValue.ofBool f.model.tcInterp (!b')) := by
      intro b'
      show Lambda.LExpr.denoteEval f σ _ = _ ↔ Lambda.LExpr.denoteEval f σ e0 = _
      rw [boolNot_opExpr, Lambda.LExpr.denoteEval_app_op_bool_iff (T := CoreLParams)]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have := boolNot_opInterp_of_lookup f.model hBN b
        simp only at this ⊢
        rw [this, Bool.not_not]
        exact hb
      · intro h
        refine ⟨!b', h, ?_⟩
        have := boolNot_opInterp_of_lookup f.model hBN (!b')
        simp only at this ⊢
        rw [this, Bool.not_not]
    exact ⟨(key false).symm, (key true).symm⟩
  cases e with
  | const m c =>
    cases c with
    | boolConst b =>
      -- `not` of a literal keeps the literal's metadata, so use metadata-`m`
      -- evaluation facts (denotation ignores metadata) rather than `Core.true`/`false`.
      have hevTm : Expression.eval f σ (.const m (.boolConst true)) = some (HasBool.ttVal f) :=
        Lambda.LExpr.denoteEval_boolConst
      have hevFm : Expression.eval f σ (.const m (.boolConst false)) = some (HasBool.ffVal f) :=
        Lambda.LExpr.denoteEval_boolConst
      cases b with
      | true =>
        exact ⟨⟨fun _ => hevFm, fun _ => hevTm⟩,
               ⟨fun h => absurd (hevTm.symm.trans h) hTF,
                fun h => absurd (hevFm.symm.trans h) hTF.symm⟩⟩
      | false =>
        exact ⟨⟨fun h => absurd (hevFm.symm.trans h) hTF.symm,
                fun h => absurd (hevTm.symm.trans h) hTF⟩,
               ⟨fun _ => hevTm, fun _ => hevFm⟩⟩
    | intConst i => exact hApp _
    | strConst c s => exact hApp _
    | rationalConst r => exact hApp _
    | bitvecConst n bv => exact hApp _
    | mapConst k v d es => exact hApp _
    | sequenceConst a es => exact hApp _
    | dataConst n as s es => exact hApp _
  | op m o ty => exact hApp _
  | bvar m i => exact hApp _
  | read m x ty => exact hApp _
  | abs m pn ty b => exact hApp _
  | quant m k pn ty tr b => exact hApp _
  | app m fn arg => exact hApp _
  | ite m cc t el => exact hApp _
  | eq m e1 e2 => exact hApp _

/-- `Bool.Not` resolves in the concrete `Core.Factory` to `boolNotFunc`. -/
theorem coreFactory_boolNot :
    (Core.Factory)["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func := by
  have hname : (Lambda.boolNotFunc (T := CoreLParams)).func.name.name = "Bool.Not" := rfl
  have hCoreFactory : Core.Factory
      = Lambda.FactoryG.ofArray (WFFactoryArray.map (·.func)) := rfl
  have hmem : (Lambda.boolNotFunc (T := CoreLParams)).func ∈ WFFactoryArray.map (·.func) := by
    refine Array.mem_map.mpr ⟨Lambda.boolNotFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  have hnodup : List.Nodup ((WFFactoryArray.map (·.func)).toList.map (·.name.name)) :=
    WFFactoryArray_func_name_nodup
  rw [hCoreFactory, ← hname]
  exact Lambda.FactoryG.get?_ofArray_of_mem hmem hnodup


/-!
## `WellFormedSemanticEvalInt` for Core
-/

/-- `intLtFunc`'s operator expression is the `Int.Lt` operator at `int → int → bool`. -/
private theorem intLt_opExpr :
    (Lambda.intLtFunc (T := CoreLParams)).opExpr =
      Lambda.LExpr.op (default : CoreExprMetadata) ⟨"Int.Lt", ()⟩
        (some (Lambda.LMonoTy.arrow .int (Lambda.LMonoTy.arrow .int .bool))) := rfl

/-- The Core evaluator reduces the comparison of two integer values to a Boolean. -/
theorem coreEvaluator_WellFormedSemanticEvalInt (f : Expression.Factory) :
    Imperative.WellFormedSemanticEvalInt (P := Expression) f where
  ltReduces := by
    intro σ x y nx ny hx hnx hy hny
    have hint : ∀ {v : Expression.Val}, HasInt.isNumeralVal v = Bool.true →
        v.sort = Lambda.LMonoTy.int.substTyVars f.tyVarVal := by
      intro v hv
      obtain ⟨tc, s, val⟩ := v
      simp only [HasInt.isNumeralVal] at hv
      cases s with
      | tcons n args =>
        simp only [Lambda.LSort.isInt] at hv
        split at hv
        · rename_i h; exact h.trans rfl
        · simp at hv
      | bitvec => simp [Lambda.LSort.isInt] at hv
    obtain ⟨v, hv, hvs⟩ := Lambda.LExpr.denoteEval_app2_op (m := coreLoc) (m' := coreLoc) (m'' := (default : CoreExprMetadata))
      (o := ⟨"Int.Lt", ()⟩) (c := .bool) rfl rfl rfl hx (hint hnx) hy (hint hny)
    have hvtc := Lambda.LExpr.denoteEval_tc hv
    obtain ⟨tc, s, val⟩ := v
    simp only at hvs hvtc
    subst hvs hvtc
    show Lambda.LExpr.denoteEval f σ
          (.app coreLoc (.app coreLoc (Lambda.intLtFunc (T := CoreLParams)).opExpr x) y) = _ ∨
        Lambda.LExpr.denoteEval f σ
          (.app coreLoc (.app coreLoc (Lambda.intLtFunc (T := CoreLParams)).opExpr x) y) = _
    rw [intLt_opExpr, hv]
    cases val
    · exact .inr rfl
    · exact .inl rfl

/-- A function in `WFFactoryArray` resolves in `Core.Factory` under its own name
    when supplied with its array-membership witness. -/
private theorem coreFactory_get?_of_mem {wf : Lambda.WFLFunc CoreLParams}
    (hmem : wf.func ∈ WFFactoryArray.map (·.func)) :
    (Core.Factory)[wf.func.name.name]? = some wf.func := by
  have hCoreFactory : Core.Factory
      = Lambda.FactoryG.ofArray (WFFactoryArray.map (·.func)) := rfl
  have hnodup : List.Nodup ((WFFactoryArray.map (·.func)).toList.map (·.name.name)) :=
    WFFactoryArray_func_name_nodup
  rw [hCoreFactory]
  exact Lambda.FactoryG.get?_ofArray_of_mem hmem hnodup

/-- `Int.Lt` resolves in the concrete `Core.Factory` to `intLtFunc`. -/
theorem coreFactory_intLt :
    (Core.Factory)["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intLtFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intLtFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Le` resolves in the concrete `Core.Factory` to `intLeFunc`. -/
theorem coreFactory_intLe :
    (Core.Factory)["Int.Le"]? = some (Lambda.intLeFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intLeFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intLeFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Add` resolves in the concrete `Core.Factory` to `intAddFunc`. -/
theorem coreFactory_intAdd :
    (Core.Factory)["Int.Add"]? = some (Lambda.intAddFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intAddFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intAddFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Sub` resolves in the concrete `Core.Factory` to `intSubFunc`. -/
theorem coreFactory_intSub :
    (Core.Factory)["Int.Sub"]? = some (Lambda.intSubFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intSubFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intSubFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `update` resolves in the concrete `Core.Factory` to `mapUpdateFunc`. -/
theorem coreFactory_update : (Core.Factory)["update"]? = some mapUpdateFunc.func :=
  (show mapUpdateFunc.func.name.name = "update" from rfl) ▸
  coreFactory_get?_of_mem (wf := mapUpdateFunc) (by
    refine Array.mem_map.mpr ⟨mapUpdateFunc, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `mapConst` resolves in the concrete `Core.Factory` to `mapConstFunc`. -/
theorem coreFactory_mapConst : (Core.Factory)["mapConst"]? = some mapConstFunc.func :=
  (show mapConstFunc.func.name.name = "mapConst" from rfl) ▸
  coreFactory_get?_of_mem (wf := mapConstFunc) (by
    refine Array.mem_map.mpr ⟨mapConstFunc, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Map.split` resolves in the concrete `Core.Factory` to `mapSplitFunc`. -/
theorem coreFactory_mapSplit : (Core.Factory)["Map.split"]? = some mapSplitFunc.func :=
  (show mapSplitFunc.func.name.name = "Map.split" from rfl) ▸
  coreFactory_get?_of_mem (wf := mapSplitFunc) (by
    refine Array.mem_map.mpr ⟨mapSplitFunc, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Map.sepConj` resolves in the concrete `Core.Factory` to `mapSepConjFunc`. -/
theorem coreFactory_mapSepConj : (Core.Factory)["Map.sepConj"]? = some mapSepConjFunc.func :=
  (show mapSepConjFunc.func.name.name = "Map.sepConj" from rfl) ▸
  coreFactory_get?_of_mem (wf := mapSepConjFunc) (by
    refine Array.mem_map.mpr ⟨mapSepConjFunc, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Map.sepImp` resolves in the concrete `Core.Factory` to `mapSepImpFunc`. -/
theorem coreFactory_mapSepImp : (Core.Factory)["Map.sepImp"]? = some mapSepImpFunc.func :=
  (show mapSepImpFunc.func.name.name = "Map.sepImp" from rfl) ▸
  coreFactory_get?_of_mem (wf := mapSepImpFunc) (by
    refine Array.mem_map.mpr ⟨mapSepImpFunc, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Ge` resolves in the concrete `Core.Factory` to `intGeFunc`. -/
theorem coreFactory_intGe :
    (Core.Factory)["Int.Ge"]? = some (Lambda.intGeFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intGeFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intGeFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Gt` resolves in the concrete `Core.Factory` to `intGtFunc`. -/
theorem coreFactory_intGt :
    (Core.Factory)["Int.Gt"]? = some (Lambda.intGtFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intGtFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intGtFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Str.Lt` resolves in the concrete `Core.Factory` to `strLtFunc`. -/
theorem coreFactory_strLt : (Core.Factory)["Str.Lt"]? = some strLtFunc.func :=
  (show strLtFunc.func.name.name = "Str.Lt" from rfl) ▸
  coreFactory_get?_of_mem (wf := strLtFunc) (by
    refine Array.mem_map.mpr ⟨strLtFunc, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Mul` resolves in the concrete `Core.Factory` to `intMulFunc`. -/
theorem coreFactory_intMul :
    (Core.Factory)["Int.Mul"]? = some (Lambda.intMulFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intMulFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intMulFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Div` resolves in the concrete `Core.Factory` to `intDivFunc`. -/
theorem coreFactory_intDiv :
    (Core.Factory)["Int.Div"]? = some (Lambda.intDivFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intDivFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intDivFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Int.Mod` resolves in the concrete `Core.Factory` to `intModFunc`. -/
theorem coreFactory_intMod :
    (Core.Factory)["Int.Mod"]? = some (Lambda.intModFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.intModFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.intModFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Bool.And` resolves in the concrete `Core.Factory` to `boolAndFunc`. -/
theorem coreFactory_boolAnd :
    (Core.Factory)["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.boolAndFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.boolAndFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Bool.Or` resolves in the concrete `Core.Factory` to `boolOrFunc`. -/
theorem coreFactory_boolOr :
    (Core.Factory)["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.boolOrFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.boolOrFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `Bool.Implies` resolves in the concrete `Core.Factory` to `boolImpliesFunc`. -/
theorem coreFactory_boolImplies :
    (Core.Factory)["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func :=
  coreFactory_get?_of_mem (wf := Lambda.boolImpliesFunc (T := CoreLParams)) (by
    refine Array.mem_map.mpr ⟨Lambda.boolImpliesFunc (T := CoreLParams), ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- The concrete `Int.Le` operator expression on `Core.Factory`.  Exposed as a plain
    `def` (not `intLeFunc.opExpr` inline) so downstream modules — e.g. tests that are not
    `module`s — can name it without re-triggering the `String → Identifier` coercion that
    would demand an `Inhabited CoreLParams.IDMeta` instance. -/
def coreIntLeOpExpr : Expression.Expr := (Lambda.intLeFunc (T := CoreLParams)).opExpr

/-- The concrete `Int.Add` operator expression on `Core.Factory`; see `coreIntLeOpExpr`. -/
def coreIntAddOpExpr : Expression.Expr := (Lambda.intAddFunc (T := CoreLParams)).opExpr


/-!
## Instance of the full `WellFormedSemanticEval` bundle
--/

/-- The Core evaluator satisfies every well-formedness condition for a factory that resolves
    `Bool.Not` to Core's built-in negation. -/
theorem coreEvaluator_WellFormedSemanticEval (f : Expression.Factory)
    (hBN : f.factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func) :
    Imperative.WellFormedSemanticEval (P := Expression) f where
  bool := coreEvaluator_WellFormedSemanticEvalBool f hBN
  val := coreEvaluator_WellFormedSemanticEvalVal f
  var := coreEvaluator_WellFormedSemanticEvalVar f
  exprCongr := coreEvaluator_WellFormedSemanticEvalExprCongr f
  int := coreEvaluator_WellFormedSemanticEvalInt f
  mono := coreEvaluator_WellFormedSemanticEvalMono f
  rename := coreEvaluator_WellFormedSemanticEvalRename f

/-- Specialization of `coreEvaluator_WellFormedSemanticEval` to runtime factories over the
    concrete `Core.Factory`, which resolves `Bool.Not` to `boolNotFunc`. -/
theorem coreFactory_WellFormedSemanticEval (f : Expression.Factory)
    (hf : f.factory = Core.Factory) :
    Imperative.WellFormedSemanticEval (P := Expression) f :=
  coreEvaluator_WellFormedSemanticEval f (hf ▸ coreFactory_boolNot)

/-! ## Operators interpreted by their concrete evaluators -/

open _root_.Lambda

/-- **Interpretation of a concretely evaluated function at an instance of its type.**  If the
    concrete evaluator of the function `name` maps the argument expressions `args`, well typed at
    the input types of `name` instantiated by the type substitution `S`, to `res`, well typed at
    the output type instantiated by `S`, every consistent model interprets `name` at that
    instance and the argument denotations as the denotation of `res`, when the datatype values
    of `args` and `res` name constructors of the factory (`LExpr.CtorsIn`). -/
theorem opInterp_of_concreteEval_subst {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) {name : String} {fn : Lambda.LFunc CoreLParams}
    (hlookup : factory[name]? = some fn) (hname : fn.name.name = name)
    {args : List Expression.Expr} {res : Expression.Expr}
    (S : Lambda.Subst)
    (heval : fn.concreteEval.bind (fun ce => ce coreLoc
      (some (Lambda.LMonoTy.mkArrow' (fn.output.subst S)
        ((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst S)))) args) = some res)
    (vt : Lambda.TyVarVal) (fv : Lambda.FreeVarVal CoreLParams model.tcInterp)
    (h_args : List.Rel₂ (Lambda.LExpr.HasTypeA []) args
      ((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst S)))
    (h_result : Lambda.LExpr.HasTypeA [] res (fn.output.subst S))
    (h_argsG : ∀ a ∈ args, a.CtorsIn factory) (h_resG : res.CtorsIn factory) :
    Lambda.LExpr.denote model.tcInterp model.opInterp fv vt .nil res _ h_result =
      Lambda.SortDenote.applyArgs model.tcInterp
        (model.opInterp name (Lambda.LSort.mkArrow
          ((fn.output.subst S).substTyVars vt)
          (((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst S)).map
            (Lambda.LMonoTy.substTyVars vt))))
        (Lambda.denoteArgs model.tcInterp model.opInterp fv vt .nil args _ h_args) := by
  obtain ⟨ceval, hce, heval⟩ := Option.bind_eq_some_iff.1 heval
  have hget := Lambda.FactoryG.getElem?_some_getElem hlookup
  have h_ic := model.interpConsistent.2 name (Lambda.FactoryG.getElem?_some_implies_mem hlookup)
    ceval (by rw [hget]; exact hce)
  rw [hget] at h_ic
  rw [← hname]
  exact h_ic vt fv coreLoc S args res heval h_argsG h_resG h_args h_result

/-- **Interpretation of a concretely evaluated function.**  If the concrete evaluator of the
    function `name` maps the well-typed argument expressions `args` to `res`, every consistent
    model interprets `name` at the argument denotations as the denotation of `res`, when the
    datatype values of `args` and `res` name constructors of the factory
    (`LExpr.CtorsIn`). -/
theorem opInterp_of_concreteEval {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) {name : String} {fn : Lambda.LFunc CoreLParams}
    (hlookup : factory[name]? = some fn) (hname : fn.name.name = name)
    {args : List Expression.Expr} {res : Expression.Expr}
    (heval : fn.concreteEval.bind (fun ce => ce coreLoc (some (fn.instTy Lambda.Subst.empty)) args) =
      some res)
    (vt : Lambda.TyVarVal) (fv : Lambda.FreeVarVal CoreLParams model.tcInterp)
    (h_args : List.Rel₂ (Lambda.LExpr.HasTypeA []) args
      ((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty)))
    (h_result : Lambda.LExpr.HasTypeA [] res (fn.output.subst Lambda.Subst.empty))
    (h_argsG : ∀ a ∈ args, a.CtorsIn factory) (h_resG : res.CtorsIn factory) :
    Lambda.LExpr.denote model.tcInterp model.opInterp fv vt .nil res _ h_result =
      Lambda.SortDenote.applyArgs model.tcInterp
        (model.opInterp name (Lambda.LSort.mkArrow
          ((fn.output.subst Lambda.Subst.empty).substTyVars vt)
          (((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty)).map
            (Lambda.LMonoTy.substTyVars vt))))
        (Lambda.denoteArgs model.tcInterp model.opInterp fv vt .nil args _ h_args) :=
  opInterp_of_concreteEval_subst model hlookup hname _ heval vt fv h_args h_result h_argsG h_resG

/-- **Unary operator evaluation.**  An operator annotated `a → c`, at ground types, applied to
    an argument with value `va` evaluates to `w` when the model interprets the operator at `va`
    as `w`. -/
theorem eval_app1_op {f : Expression.Factory} (name : String) {m m' : ExpressionMetadata}
    {a c : LMonoTy} (ha : a.IsGround) (hc : c.IsGround)
    {σ : CoreStore} {x : Expression.Expr}
    {va : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal)}
    {w : SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)}
    (hx : Expression.eval f σ x = some ⟨f.model.tcInterp, a.substTyVars f.tyVarVal, va⟩)
    (hop : (f.model.opInterp name ((LMonoTy.arrow a c).substTyVars f.tyVarVal)
      : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)) va = w) :
    Expression.eval f σ (.app m (.op m' ⟨name, ()⟩ (some (LMonoTy.arrow a c))) x) =
      some ⟨f.model.tcInterp, c.substTyVars f.tyVarVal, w⟩ := by
  rw [← hop]
  exact LExpr.denoteEval_app1_op_val (T := CoreLParams) ha hc hx

/-- **Constant operator evaluation.**  An operator annotated with a ground type `a`
    evaluates to the model's interpretation of the operator at `a`. -/
theorem eval_op {f : Expression.Factory} (name : String) {m : ExpressionMetadata}
    {a : LMonoTy} (ha : a.IsGround) (σ : CoreStore) :
    Expression.eval f σ (.op m ⟨name, ()⟩ (some a)) =
      some ⟨f.model.tcInterp, a.substTyVars f.tyVarVal,
        f.model.opInterp name (a.substTyVars f.tyVarVal)⟩ :=
  LExpr.denoteEval_op_val (T := CoreLParams) ha

/-- **Binary operator evaluation.**  An operator annotated `a → b → c`, at ground types,
    applied to arguments with values `va` and `vb` evaluates to `w` when the model interprets
    the operator at `va` and `vb` as `w`. -/
theorem eval_app2_op {f : Expression.Factory} (name : String) {m m' m'' : ExpressionMetadata}
    {a b c : LMonoTy}
    (ha : a.IsGround) (hb : b.IsGround) (hc : c.IsGround)
    {σ : CoreStore} {x y : Expression.Expr}
    {va : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal)}
    {vb : SortDenote f.model.tcInterp (b.substTyVars f.tyVarVal)}
    {w : SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)}
    (hx : Expression.eval f σ x = some ⟨f.model.tcInterp, a.substTyVars f.tyVarVal, va⟩)
    (hy : Expression.eval f σ y = some ⟨f.model.tcInterp, b.substTyVars f.tyVarVal, vb⟩)
    (hop : (f.model.opInterp name
        ((LMonoTy.arrow a (LMonoTy.arrow b c)).substTyVars f.tyVarVal)
      : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (b.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)) va vb = w) :
    Expression.eval f σ
        (.app m (.app m' (.op m'' ⟨name, ()⟩ (some (LMonoTy.arrow a (LMonoTy.arrow b c)))) x) y) =
      some ⟨f.model.tcInterp, c.substTyVars f.tyVarVal, w⟩ := by
  rw [← hop]
  exact LExpr.denoteEval_app2_op_val (T := CoreLParams) ha hb hc hx hy

/-- **Evaluation of a call of a defined function.**  Where the model interprets the function
    `g` as its body `body` (`LFuncG.InterpConsistentBody`), `g`'s formals and output have ground
    types (its output no free type variable), the body is typed at `g`'s output, its free
    variables are formals of `g`, each named once and annotated at its type, and the actuals `us`
    evaluate to values of the formals' types: the saturated application of `g`, annotated at its
    type, evaluates to what the body evaluates to with each formal bound to its actual's
    value. -/
theorem eval_call_of_interpConsistentBody (F : Expression.Factory) (σ : CoreStore)
    (g : LFunc CoreLParams) (body : Expression.Expr) (us : List Expression.Expr)
    (m m' : ExpressionMetadata) (w : Expression.Val)
    (hc : LFuncG.InterpConsistentBody F.model.tcInterp F.model.opInterp g body)
    (ht : LExpr.HasTypeA [] body g.output) (ground : g.output.freeVars = [])
    (hn : (g.inputs.map (·.1)).Nodup)
    (hb : ∀ x ty, (x, ty) ∈ body.freeVars → ∃ τ, (x, τ) ∈ g.inputs.toList ∧ ty = some τ)
    (ha : List.Rel₂ (fun u (p : CoreIdent × LMonoTy) =>
      ∃ v, Expression.eval F σ u = some v ∧ HasVal.valueOfTy F v (.forAll [] p.2)) us g.inputs)
    (he : Expression.eval F
      (fun z => ((Map.find? ((g.inputs.map (·.1)).zip us) z).bind (Expression.eval F σ))) body =
        some w) :
    Expression.eval F σ (us.foldl (.app m · ·)
      (.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2)))))) = some w := by
  rw [← LExpr.mkApp_eq_foldl]
  refine LExpr.denoteEval_call_of_interpConsistentBody hc ht
    (LMonoTy.IsGround.of_freeVars_eq_nil ground) hn hb ?_ he
  refine List.Rel₂.imp (fun u p ⟨v, hv, htc, hty⟩ => ⟨v, hv, htc, ?_⟩) ha
  exact (Option.some.inj hty).symm

/-- A semantic value of a sort `t` equal to `s` is the value of sort `s` it is cast from. -/
private theorem SemValue.mk_cast {tc : TyConstrInterp} {s t : LSort} (h : t = s)
    (val : SortDenote tc s) :
    (⟨tc, t, cast (congrArg (SortDenote tc) h.symm) val⟩ : SemValue) = ⟨tc, s, val⟩ := by
  subst h; rfl

/-- **Binary operator evaluation at a sort.**  An operator annotated `s → s → s`, for a sort
    `s`, applied to two expressions evaluating to values of the factory of sort `s`, evaluates
    to a value of the factory of sort `s`, whatever the operator. -/
theorem eval_app2_op_of_sort {f : Expression.Factory} (name : String)
    {m m' m'' : ExpressionMetadata} {s : LSort} {σ : CoreStore} {x y : Expression.Expr}
    {vx vy : Expression.Val} (hx : Expression.eval f σ x = some vx)
    (hy : Expression.eval f σ y = some vy) (htx : vx.tc = f.model.tcInterp)
    (hty : vy.tc = f.model.tcInterp) (hsx : vx.sort = s) (hsy : vy.sort = s) :
    ∃ w, Expression.eval f σ (.app m (.app m' (.op m'' ⟨name, ()⟩
        (some (LMonoTy.arrow s.toMonoTy (LMonoTy.arrow s.toMonoTy s.toMonoTy)))) x) y) =
        some w ∧ w.tc = f.model.tcInterp ∧ w.sort = s := by
  obtain ⟨tcx, sx, valx⟩ := vx
  obtain ⟨tcy, sy, valy⟩ := vy
  simp only at htx hty hsx hsy
  subst htx hty hsy
  subst hsx
  have hg := LSort.toMonoTy_substTyVars f.tyVarVal sx
  have hx' : Expression.eval f σ x = some ⟨f.model.tcInterp,
      (sx.toMonoTy).substTyVars f.tyVarVal,
      cast (congrArg (SortDenote f.model.tcInterp) hg.symm) valx⟩ := by rw [hx, SemValue.mk_cast hg]
  have hy' : Expression.eval f σ y = some ⟨f.model.tcInterp,
      (sx.toMonoTy).substTyVars f.tyVarVal,
      cast (congrArg (SortDenote f.model.tcInterp) hg.symm) valy⟩ := by rw [hy, SemValue.mk_cast hg]
  exact ⟨_, eval_app2_op (m := m) (m' := m') (m'' := m'') name (LSort.toMonoTy_isGround sx)
    (LSort.toMonoTy_isGround sx) (LSort.toMonoTy_isGround sx) hx' hy' rfl, rfl, hg⟩

/-- **Ternary operator evaluation.**  An operator annotated `a → b → c → d`, at ground types,
    applied to arguments with values `va`, `vb` and `vc` evaluates to `w` when the model
    interprets the operator at `va`, `vb` and `vc` as `w`. -/
theorem eval_app3_op {f : Expression.Factory} (name : String)
    {m m₁ m₂ m₃ : ExpressionMetadata} {a b c d : LMonoTy}
    (ha : a.IsGround) (hb : b.IsGround) (hc : c.IsGround) (hd : d.IsGround)
    {σ : CoreStore} {x y z : Expression.Expr}
    {va : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal)}
    {vb : SortDenote f.model.tcInterp (b.substTyVars f.tyVarVal)}
    {vc : SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)}
    {w : SortDenote f.model.tcInterp (d.substTyVars f.tyVarVal)}
    (hx : Expression.eval f σ x = some ⟨f.model.tcInterp, a.substTyVars f.tyVarVal, va⟩)
    (hy : Expression.eval f σ y = some ⟨f.model.tcInterp, b.substTyVars f.tyVarVal, vb⟩)
    (hz : Expression.eval f σ z = some ⟨f.model.tcInterp, c.substTyVars f.tyVarVal, vc⟩)
    (hop : (f.model.opInterp name
        ((LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c d))).substTyVars f.tyVarVal)
      : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (b.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (d.substTyVars f.tyVarVal)) va vb vc = w) :
    Expression.eval f σ
        (.app m (.app m₁ (.app m₂ (.op m₃ ⟨name, ()⟩
          (some (LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c d))))) x) y) z) =
      some ⟨f.model.tcInterp, d.substTyVars f.tyVarVal, w⟩ := by
  rw [← hop]
  exact LExpr.denoteEval_app3_op_val (T := CoreLParams) ha hb hc hd hx hy hz

/-- **Quaternary operator evaluation.**  An operator annotated `a → b → c → d → e`, at ground
    types, applied to arguments with values `va`, `vb`, `vc` and `vd` evaluates to `w` when the
    model interprets the operator at them as `w`. -/
theorem eval_app4_op {f : Expression.Factory} (name : String)
    {m m₁ m₂ m₃ m₄ : ExpressionMetadata} {a b c d e : LMonoTy}
    (ha : a.IsGround) (hb : b.IsGround) (hc : c.IsGround) (hd : d.IsGround) (he : e.IsGround)
    {σ : CoreStore} {x y z u : Expression.Expr}
    {va : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal)}
    {vb : SortDenote f.model.tcInterp (b.substTyVars f.tyVarVal)}
    {vc : SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)}
    {vd : SortDenote f.model.tcInterp (d.substTyVars f.tyVarVal)}
    {w : SortDenote f.model.tcInterp (e.substTyVars f.tyVarVal)}
    (hx : Expression.eval f σ x = some ⟨f.model.tcInterp, a.substTyVars f.tyVarVal, va⟩)
    (hy : Expression.eval f σ y = some ⟨f.model.tcInterp, b.substTyVars f.tyVarVal, vb⟩)
    (hz : Expression.eval f σ z = some ⟨f.model.tcInterp, c.substTyVars f.tyVarVal, vc⟩)
    (hu : Expression.eval f σ u = some ⟨f.model.tcInterp, d.substTyVars f.tyVarVal, vd⟩)
    (hop : (f.model.opInterp name
        ((LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c (LMonoTy.arrow d e)))).substTyVars
          f.tyVarVal)
      : SortDenote f.model.tcInterp (a.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (b.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (d.substTyVars f.tyVarVal) →
        SortDenote f.model.tcInterp (e.substTyVars f.tyVarVal)) va vb vc vd = w) :
    Expression.eval f σ
        (.app m (.app m₁ (.app m₂ (.app m₃ (.op m₄ ⟨name, ()⟩
          (some (LMonoTy.arrow a (LMonoTy.arrow b (LMonoTy.arrow c (LMonoTy.arrow d e))))))
            x) y) z) u) =
      some ⟨f.model.tcInterp, e.substTyVars f.tyVarVal, w⟩ := by
  rw [← hop]
  exact LExpr.denoteEval_app4_op_val (T := CoreLParams) ha hb hc hd he hx hy hz hu

end Core

end -- public section
