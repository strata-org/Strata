/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.PassiveVCGen
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Factory
public import Strata.DL.Imperative.PassiveVCGen
public import Strata.Languages.Core.FactoryOpsEvalProps.BoolEvalProps
public import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
public import Strata.Transform.RewritePassesProps

/-! # The Boolean connectives of the obligation programs

The definitional obligations (`PassiveVCGen.defObligations`) combine Boolean conditions with
`Bool.And`, `Bool.Or`, `Bool.Implies`. This file states when a factory resolves these
connectives to the Core ones (`BoolConnectivesResolved`), how the connectives then evaluate
(`EvB`), and that every extension of `Core.Factory` resolves them.

Key definitions: `BoolConnectivesResolved`, `EvB`.

Key theorems: `evB_and`, `evB_imp`, `evB_disjoin`, `evB_conjoin` (the connectives evaluate
to the Boolean connectives of their arguments' values), `addFactory_boolConnectives`. -/

namespace Core.PassiveVC
public section
open Imperative Imperative.PassiveVCGen Lambda

/-- The factory resolves the Boolean connectives the obligations build to Core's built-ins. -/
structure BoolConnectivesResolved (F : Expression.Factory) : Prop where
  and_ : F.factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func
  or_ : F.factory["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func
  imp : F.factory["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func

/-- `e` evaluates in `σ` to the Boolean `b`. -/
@[expose] def EvB (F : Expression.Factory) (σ : SemanticStore Expression) (e : Expression.Expr)
    (b : Bool) : Prop :=
  Expression.eval F σ e = some (SemValue.ofBool F.model.tcInterp b)

section
variable {F : Expression.Factory} {σ : SemanticStore Expression}

/-- `true` evaluates to `true`. -/
theorem evB_tt : EvB F σ (HasBool.tt (P := Expression)) true := LExpr.denoteEval_boolConst
/-- `false` evaluates to `false`. -/
private theorem evB_ff : EvB F σ (HasBool.ff (P := Expression)) false := LExpr.denoteEval_boolConst

/-- The conjunction of two Boolean expressions evaluates to the conjunction of their values. -/
theorem evB_and (h : BoolConnectivesResolved F) {a b : Expression.Expr} {p q : Bool}
    (ha : EvB F σ a p) (hb : EvB F σ b q) : EvB F σ (HasBoolOps.and a b) (p && q) :=
  eval_boolAnd h.and_ ha hb

/-- The disjunction of two Boolean expressions evaluates to the disjunction of their values. -/
private theorem evB_or (h : BoolConnectivesResolved F) {a b : Expression.Expr} {p q : Bool}
    (ha : EvB F σ a p) (hb : EvB F σ b q) : EvB F σ (HasBoolOps.or a b) (p || q) :=
  eval_boolOr h.or_ ha hb

/-- The implication of two Boolean expressions evaluates to the implication of their values. -/
theorem evB_imp (h : BoolConnectivesResolved F) {a b : Expression.Expr} {p q : Bool}
    (ha : EvB F σ a p) (hb : EvB F σ b q) : EvB F σ (HasBoolOps.imp a b) (!p || q) :=
  eval_boolImplies h.imp ha hb

/-- The disjunction `disjoin es` of Boolean expressions evaluates to whether some of them is
    true. -/
theorem evB_disjoin (h : BoolConnectivesResolved F) (bv : Expression.Expr → Bool) :
    ∀ es : List Expression.Expr, (∀ e ∈ es, EvB F σ e (bv e)) → EvB F σ (disjoin es) (es.any bv)
  | [], _ => by simpa [disjoin] using evB_ff
  | [e], he => by simpa [disjoin] using he e (by simp)
  | e :: e' :: es, he => by
    simpa [disjoin] using evB_or h (he e (by simp))
      (evB_disjoin h bv (e' :: es) fun x hx => he x (List.mem_cons_of_mem _ hx))

/-- The conjunction `conjoin es` of Boolean expressions evaluates to whether all of them are
    true. -/
theorem evB_conjoin (h : BoolConnectivesResolved F) (bv : Expression.Expr → Bool) :
    ∀ es : List Expression.Expr, (∀ e ∈ es, EvB F σ e (bv e)) → EvB F σ (conjoin es) (es.all bv)
  | [], _ => by simpa [conjoin] using evB_tt
  | [e], he => by simpa [conjoin] using he e (by simp)
  | e :: e' :: es, he => by
    simpa [conjoin] using evB_and h (he e (by simp))
      (evB_conjoin h bv (e' :: es) fun x hx => he x (List.mem_cons_of_mem _ hx))
end

/-- A function of the Core factory array is found in `Core.Factory` under its name. -/
private theorem coreFactory_bool_get {wf : Lambda.WFLFunc CoreLParams}
    (hmem : wf.func ∈ WFFactoryArray.map (·.func)) :
    (Core.Factory)[wf.func.name.name]? = some wf.func := by
  have hCoreFactory : Core.Factory = Lambda.FactoryG.ofArray (WFFactoryArray.map (·.func)) := rfl
  rw [hCoreFactory]
  exact Lambda.FactoryG.get?_ofArray_of_mem hmem WFFactoryArray_func_name_nodup


/-- Every extension of `Core.Factory` resolves the connectives. -/
theorem addFactory_boolConnectives {moreFns fac : Lambda.Factory CoreLParams}
    (h : Core.Factory.addFactory moreFns = .ok fac) :
    fac["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func ∧
    fac["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func ∧
    fac["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func := by
  refine ⟨DefInline.addFactory_get h (coreFactory_bool_get (wf := Lambda.boolAndFunc) ?_),
    DefInline.addFactory_get h (coreFactory_bool_get (wf := Lambda.boolOrFunc) ?_),
    DefInline.addFactory_get h (coreFactory_bool_get (wf := Lambda.boolImpliesFunc) ?_)⟩ <;>
  · refine Array.mem_map.mpr ⟨_, ?_, rfl⟩
    rw [Array.mem_def]
    unfold WFFactoryArray
    simp only [Array.toList_appendList]
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
end
end Core.PassiveVC
