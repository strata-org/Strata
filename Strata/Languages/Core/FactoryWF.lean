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
  constructor producing a Boolean (`Factory_constrsNotBool`), that its axioms are
  closed (`Factory_axioms_closed`), that its expressions name only its own functions
  (`Factory_exprsClosed`, with `Factory_mem_of_mem_WFFactoryArray`), and that the type variables
  of its functions are their type parameters (`Factory_typeParamsScoped`), and that no axiom
  holds a datatype value (`Factory_axioms_noDataLits`).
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

/-- Renaming an operator into another keeps the constants. -/
private theorem getConsts_substOps_rename (e : Expression.Expr) (k o : CoreIdent)
    (m : ExprSourceLoc) :
    (e.substOps (Strata.Util.HMap.ofList
      [(k, fun ty => (.op m o ty : Expression.Expr))])).getConsts = e.getConsts := by
  unfold Lambda.LExpr.substOps
  split
  · rfl
  induction e with
  | op m' x ty =>
    have hf : (Strata.Util.HMap.ofList [(k, fun ty => (.op m o ty : Expression.Expr))]).find? x =
        if k == x then some (fun ty => .op m o ty) else none := by
      rw [Strata.Util.HMap.find?_ofList_findSome?]
      by_cases hx : k = x
      · subst hx; simp
      · simpa [beq_false_of_ne hx] using hx
    simp only [Lambda.LExpr.substOps.substOpsAux, hf]
    by_cases hx : k = x
    · subst hx; simp only [beq_self_eq_true, ↓reduceIte]; rfl
    · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
  | _ => simp_all [Lambda.LExpr.substOps.substOpsAux, Lambda.LExpr.getConsts]

/-- Renaming the operator `k` into `o` renames it in the list of operators. -/
private theorem getOps_substOps_rename (e : Expression.Expr) (k o : CoreIdent)
    (m : ExprSourceLoc) :
    (e.substOps (Strata.Util.HMap.ofList
      [(k, fun ty => (.op m o ty : Expression.Expr))])).getOps =
      e.getOps.map fun x => if x.name == k.name then o else x := by
  unfold Lambda.LExpr.substOps
  split
  · rename_i h
    have h1 := Strata.Util.HMap.find?_of_isEmpty _ k h
    rw [Strata.Util.HMap.find?_ofList_findSome?] at h1
    simp at h1
  induction e with
  | op m' x ty =>
    have hf : (Strata.Util.HMap.ofList [(k, fun ty => (.op m o ty : Expression.Expr))]).find? x =
        if k == x then some (fun ty => .op m o ty) else none := by
      rw [Strata.Util.HMap.find?_ofList_findSome?]
      by_cases hx : k = x
      · subst hx; simp
      · simpa [beq_false_of_ne hx] using hx
    simp only [Lambda.LExpr.substOps.substOpsAux, hf]
    by_cases hx : k = x
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte]
      show [o] = [if (k.name == k.name) = true then o else k]
      simp
    · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
      have hn : x.name ≠ k.name := fun h => hx (by cases k; cases x; simp_all)
      show [x] = [if (x.name == k.name) = true then o else x]
      simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]
  | _ => simp_all [Lambda.LExpr.substOps.substOpsAux, Lambda.LExpr.getOps]

/-- Renaming the operator `k` into `o` keeps the annotations of the operators, renaming `k`. -/
private theorem opAnnots_substOps_rename (e : Expression.Expr) (k o : CoreIdent)
    (m : ExprSourceLoc) :
    (e.substOps (Strata.Util.HMap.ofList
      [(k, fun ty => (.op m o ty : Expression.Expr))])).opAnnots =
      e.opAnnots.map fun x => (if x.1.name == k.name then o else x.1, x.2) := by
  unfold Lambda.LExpr.substOps
  split
  · rename_i h
    have h1 := Strata.Util.HMap.find?_of_isEmpty _ k h
    rw [Strata.Util.HMap.find?_ofList_findSome?] at h1
    simp at h1
  induction e with
  | op m' x ty =>
    have hf : (Strata.Util.HMap.ofList [(k, fun ty => (.op m o ty : Expression.Expr))]).find? x =
        if k == x then some (fun ty => .op m o ty) else none := by
      rw [Strata.Util.HMap.find?_ofList_findSome?]
      by_cases hx : k = x
      · subst hx; simp
      · simpa [beq_false_of_ne hx] using hx
    simp only [Lambda.LExpr.substOps.substOpsAux, hf]
    by_cases hx : k = x
    · subst hx
      cases ty <;> simp [Lambda.LExpr.opAnnots]
    · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
      have hn : x.name ≠ k.name := fun h => hx (by cases k; cases x; simp_all)
      cases ty <;> simp [Lambda.LExpr.opAnnots, hn]
  | _ => simp_all [Lambda.LExpr.substOps.substOpsAux, Lambda.LExpr.opAnnots]

/-- Splits a check over the list `WFFactoryArray.toList` into one goal per built-in. -/
local macro "split_per_builtin" : tactic => `(tactic| (
  simp only [WFFactoryArray, Array.toList_appendList, List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
    exact List.forall_mem_nil _))

/-- Decides the check on one built-in by `decide +kernel`. The `Sequence` axioms that rename
    `Sequence.select` (`withSelectBang`) are built with hash maps, which the kernel does not
    reduce, so for them the given rewrites (one per collector of the check, e.g.
    `freeVars_substOps_rename`) first read the renaming off. -/
local macro "decide_builtin" "[" rws:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | decide +kernel
    | (simp only [seqAppendFunc, seqBuildFunc, seqContainsFunc, seqDropFunc,
          seqDropUnsafeFunc, seqTakeFunc, seqTakeUnsafeFunc, seqUpdateFunc, seqUpdateUnsafeFunc,
          polyLitOp, withSelectBang, renameOpIn, List.all_append, List.all_map,
          Function.comp_def, List.dropLast_append_cons, List.dropLast_singleton,
          List.append_nil, List.map_append, $rws,*]
       decide +kernel))

/-- Every axiom of the Core factory is closed: it has no free variable. The axioms that
rename `Sequence.select` (`withSelectBang`) are built with hash maps, which the kernel does not
reduce, so they are read through `freeVars_substOps_rename` (`decide_builtin`). -/
public theorem Factory_axioms_closed :
    ∀ fn ∈ Factory.toArray, ∀ ax ∈ fn.axioms, ax.freeVars = [] := by
  have hall : ∀ w ∈ WFFactoryArray.toList,
      w.func.axioms.all (fun ax => ax.freeVars.isEmpty) = true := by
    split_per_builtin
    all_goals decide_builtin [freeVars_substOps_rename]
  intro fn hmem ax hax
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp (Lambda.Factory.ofArray_mem hmem)
  have hw' := List.all_eq_true.mp (hall w (Array.mem_toList_iff.mpr hw)) ax hax
  simpa using hw'


/-- The name of a function of the built-in array is in `Core.Factory`. -/
public theorem Factory_mem_of_mem_WFFactoryArray {wf : Lambda.WFLFunc CoreLParams}
    (h : wf ∈ WFFactoryArray.toList) : wf.func.name.name ∈ Factory :=
  Lambda.Factory.getElem?_some_implies_mem (Lambda.Factory.get?_ofArray_of_mem
    (Array.mem_map_of_mem (f := (·.func)) (Array.mem_toList_iff.mp h))
    WFFactoryArray_func_name_nodup)

/-- No axiom of the Core factory holds a datatype value (`LConst.hasData`). -/
public theorem Factory_axioms_noDataLits :
    ∀ fn ∈ Factory.toArray, ∀ ax ∈ fn.axioms, ∀ c ∈ ax.getConsts, c.hasData = Bool.false := by
  have hall : ∀ w ∈ WFFactoryArray.toList,
      w.func.axioms.all (fun ax => ax.getConsts.all (!·.hasData)) = true := by
    split_per_builtin
    all_goals decide_builtin [getConsts_substOps_rename]
  intro fn hmem ax hax c hc
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp (Lambda.Factory.ofArray_mem hmem)
  have hw' := List.all_eq_true.mp
    (List.all_eq_true.mp (hall w (Array.mem_toList_iff.mpr hw)) ax hax) c hc
  simpa using hw'

set_option maxHeartbeats 800000 in
-- One goal per built-in (about 200), each unfolding the list of all their names.
/-- The check behind `Factory_exprsClosed`, on every entry of the built-in array: each operator
    and data-literal constructor of a built-in's expressions names a built-in. -/
private theorem factory_exprsClosed_check : ∀ w ∈ WFFactoryArray.toList,
    ((Strata.DL.Util.Func.exprs w.func.toFunc).all fun e =>
      (e.getOps.all fun o => (WFFactoryArray.toList.map (·.func.name.name)).contains o.name) &&
        e.getConsts.all fun c => c.dataOps.all fun d =>
          (WFFactoryArray.toList.map (·.func.name.name)).contains d.1) = true := by
  -- Keep the names folded while splitting, so that `simp` does not unfold them in every goal.
  generalize hN : WFFactoryArray.toList.map (·.func.name.name) = N
  split_per_builtin
  all_goals
    subst hN
    simp only [WFFactoryArray, Array.toList_appendList]
    decide_builtin [Strata.DL.Util.Func.exprs, getOps_substOps_rename, getConsts_substOps_rename]

/-- **The expressions of the Core factory name only its own functions**
    (`Lambda.Factory.ExprsClosed`): every operator, and every constructor of a datatype value,
    in the body, axioms, preconditions and measure of a built-in is a built-in. Checked by the
    kernel on the built-in array; the axioms built with hash maps are read through
    `getOps_substOps_rename` and `getConsts_substOps_rename` (`decide_builtin`). -/
public theorem Factory_exprsClosed : Lambda.Factory.ExprsClosed Factory := by
  have hname : ∀ n, (WFFactoryArray.toList.map (·.func.name.name)).contains n = true →
      n ∈ Factory := by
    intro n hn
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hn)
    exact Factory_mem_of_mem_WFFactoryArray hw
  intro n f hf e he
  obtain ⟨w, hw, rfl⟩ :=
    Array.mem_map.mp (Lambda.Factory.ofArray_mem (Lambda.Factory.getElem?_is_some_implies_mem hf))
  have h := List.all_eq_true.mp (factory_exprsClosed_check w (Array.mem_toList_iff.mpr hw)) e he
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun o ho => hname _ (h.1 o ho), fun c hc d hd => hname _ (h.2 c hc d hd)⟩

set_option maxHeartbeats 800000 in
-- One goal per built-in (about 200).
/-- The check behind `Factory_typeParamsScoped`, on every entry of the built-in array: each
    type parameter of a built-in occurs in its signature, and each operator annotation of its
    expressions mentions only its type parameters. -/
private theorem factory_typeParamsScoped_check : ∀ w ∈ WFFactoryArray.toList,
    (w.func.typeArgs.all fun a =>
      (Lambda.LMonoTy.mkArrow' w.func.output w.func.inputs.values).freeVars.contains a) &&
    ((Strata.DL.Util.Func.exprs w.func.toFunc).all fun e =>
      e.opAnnots.all fun ot => ot.2.freeVars.all fun v => w.func.typeArgs.contains v) = true := by
  split_per_builtin
  all_goals decide_builtin [Strata.DL.Util.Func.exprs, opAnnots_substOps_rename]

/-- **The type variables of the Core factory's functions are their type parameters**
    (`Lambda.Factory.TypeParamsScoped`): each type parameter of a built-in occurs in its
    signature, and each operator annotation in its body, axioms, preconditions and measure
    mentions only its type parameters. Checked by the kernel on the built-in array. -/
public theorem Factory_typeParamsScoped : Lambda.Factory.TypeParamsScoped Factory := by
  intro f hf
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp (Lambda.Factory.ofArray_mem hf)
  have h := factory_typeParamsScoped_check w (Array.mem_toList_iff.mpr hw)
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  exact ⟨fun a ha => h.1 a ha, fun e he ot hot v hv => h.2 e he ot hot v hv⟩

end Core
