/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.LExprWFProps

/-! # Factory Wellformedness Proof

  This file contains the proof that the Strata Core Factory is well-formed
  (`Factory_wf`), that none of its functions is a
  constructor producing a Boolean (`Factory_constrsNotBool`), and that its axioms are
  closed (`Factory_axioms_closed`).
-/

namespace Core

public theorem Factory_wf : Lambda.FactoryWF Factory := by simp [Factory]

/-- No function of the Core factory is a constructor, so no constructor produces
a Boolean. -/
public theorem Factory_constrsNotBool : Lambda.Factory.ConstrsNotBool Factory := by
  have hall : (WFFactoryArray.toList.all fun w => !w.func.isConstr) = true := by
    simp only [WFFactoryArray, Array.toList_appendList]
    decide +kernel
  intro fn hmem hc
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp (Lambda.Factory.ofArray_mem hmem)
  have hw' := List.all_eq_true.mp hall w (Array.mem_toList_iff.mpr hw)
  simp [hc] at hw'

/-- Renaming an operator into another (as `Sequence.select` into `Sequence.select!`) keeps the
    free variables. -/
private theorem freeVars_substOps_rename (e : Expression.Expr) (k o : CoreIdent)
    (m : ExprSourceLoc) :
    (e.substOps (Strata.Util.HMap.ofList
      [(k, fun ty => (.op m o ty : Expression.Expr))])).freeVars = e.freeVars := by
  refine Lambda.LExpr.freeVars_substOps _ (fun n mk hf ty => ?_) e
  have hv := Strata.Util.HMap.mem_values_ofList _ _ (Strata.Util.HMap.find?_mem_values _ hf)
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
  subst hv
  rfl

/-- Every axiom of the Core factory is closed: it has no free variable. The axioms that
rename `Sequence.select` (`withSelectBang`) are built with hash maps, which the kernel does not
reduce, so they are read through `freeVars_substOps_rename`. -/
public theorem Factory_axioms_closed :
    ∀ fn ∈ Factory.toArray, ∀ ax ∈ fn.axioms, ax.freeVars = [] := by
  have hall : ∀ w ∈ WFFactoryArray.toList,
      w.func.axioms.all (fun ax => ax.freeVars.isEmpty) = true := by
    simp only [WFFactoryArray, Array.toList_appendList, List.forall_mem_append]
    repeat' apply And.intro
    all_goals
      repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
      exact List.forall_mem_nil _
    all_goals
      first
      | decide +kernel
      | (simp only [seqAppendFunc, seqBuildFunc, seqContainsFunc, seqDropFunc,
            seqDropUnsafeFunc, seqTakeFunc, seqTakeUnsafeFunc, seqUpdateFunc, seqUpdateUnsafeFunc,
            polyLitOp, withSelectBang, renameOpIn, List.all_append, List.all_map,
            Function.comp_def, List.dropLast_append_cons, List.dropLast_singleton,
            List.append_nil, List.map_append, freeVars_substOps_rename]
         decide +kernel)
  intro fn hmem ax hax
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp (Lambda.Factory.ofArray_mem hmem)
  have hw' := List.all_eq_true.mp (hall w (Array.mem_toList_iff.mpr hw)) ax hax
  simpa using hw'

end Core
