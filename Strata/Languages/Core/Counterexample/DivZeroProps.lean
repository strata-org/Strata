/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.DivZero
import all Strata.Languages.Core.Counterexample.DivZero
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps

/-! # The factory extended at a zero divisor

`extendDivZero F` gives the bitvector divisions and remainders SMT-LIB's value at a zero divisor,
as a fallback of their concrete evaluators. It keeps a factory well-formed (`divZeroFunc_wf`,
`extendDivZero_wf`) and without Boolean constructors (`extendDivZero_constrsNotBool`), the
premises the end-to-end soundness theorem takes of the factory the lift replays with. -/

namespace Core
open Lambda

public section

/-- `divZeroEval` succeeds only on two arguments, with a result without free variables. -/
private theorem divZeroEval_some {name : String} {md : CoreExprMetadata} {ty : Option LMonoTy}
    {args : List (LExpr CoreLParams.mono)} {r : LExpr CoreLParams.mono}
    (h : divZeroEval name md ty args = some r) :
    args.length = 2 ∧ LExpr.LExpr.getVars r = [] := by
  unfold divZeroEval at h
  split at h
  · split at h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- `divZeroEval` gives metadata-equivalent results on metadata-equivalent arguments, whatever
    the metadata parameter. -/
private theorem divZeroEval_eraseMetadata {name : String} {md1 md2 : CoreExprMetadata}
    {ty : Option LMonoTy} {args1 args2 : List (LExpr CoreLParams.mono)}
    {r1 : LExpr CoreLParams.mono}
    (he : args1.map LExpr.eraseMetadata = args2.map LExpr.eraseMetadata)
    (h : divZeroEval name md1 ty args1 = some r1) :
    ∃ r2, divZeroEval name md2 ty args2 = some r2 ∧
      LExpr.eraseMetadata r1 = LExpr.eraseMetadata r2 := by
  unfold divZeroEval at h
  split at h
  · split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      match args2, he with
      | [a, b], he =>
        cases a <;> cases b <;>
          simp only [List.map_cons, List.map_nil, LExpr.eraseMetadata, LExpr.replaceMetadata,
            List.cons.injEq, LExpr.const.injEq, and_true, true_and, reduceCtorEq, false_and,
            and_false] at he
        obtain ⟨h1, h2⟩ := he
        cases h1; cases h2
        exact ⟨.const md2 (.bitvecConst _ v), by simp [divZeroEval, *],
          by simp [LExpr.eraseMetadata, LExpr.replaceMetadata]⟩
      | [], he => simp at he
      | [_], he => simp at he
      | _ :: _ :: _ :: _, he => simp at he
    · cases h
  · cases h

/-- `divZeroFunc` keeps a function well-formed. -/
theorem divZeroFunc_wf {f : LFunc CoreLParams} (h : LFuncWF f) : LFuncWF (divZeroFunc f) := by
  unfold divZeroFunc
  split
  · rename_i ce hce
    split
    · rename_i hc
      obtain ⟨h2, hcon, hsc⟩ := hc
      exact {
        toFuncWF := h.toFuncWF
        constr_no_eval := by simp [hcon]
        typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
        concreteEval_argmatch := by
          intro fn md opTy args res hfn hres
          cases hfn
          cases hr : ce md opTy args with
          | some r => exact h.concreteEval_argmatch ce md opTy args r hce hr
          | none =>
            simp only [hr, Option.orElse] at hres
            exact (divZeroEval_some hres).1.trans h2.symm
        body_or_concreteEval := by
          have := h.body_or_concreteEval; simp_all
        concreteEval_eraseMetadata := by
          intro fn hfn md1 md2 opTy args1 args2 res1 he hres
          cases hfn
          cases hr1 : ce md1 opTy args1 with
          | some r =>
            simp only [hr1, Option.orElse] at hres; cases hres
            obtain ⟨r2, hr2, heq⟩ :=
              h.concreteEval_eraseMetadata ce hce md1 md2 opTy args1 args2 res1 he hr1
            exact ⟨r2, by simp [hr2, Option.orElse], heq⟩
          | none =>
            simp only [hr1, Option.orElse] at hres
            cases hr2 : ce md2 opTy args2 with
            | some r =>
              obtain ⟨r', hr', -⟩ := h.concreteEval_eraseMetadata ce hce md2 md1 opTy args2 args1 r
                he.symm hr2
              simp [hr'] at hr1
            | none =>
              obtain ⟨r2, hr2', heq⟩ := divZeroEval_eraseMetadata (md2 := md2) he hres
              exact ⟨r2, by simp [hr2, Option.orElse, hr2'], heq⟩
        concreteEval_freeVars := by
          intro fn hfn md opTy args res hres z hz
          cases hfn
          cases hr : ce md opTy args with
          | some r =>
            simp only [hr, Option.orElse] at hres; cases hres
            exact h.concreteEval_freeVars ce hce md opTy args res hr z hz
          | none =>
            simp only [hr, Option.orElse] at hres
            simp [(divZeroEval_some hres).2] at hz
        shortCircuit_substFvars := by intro hs; simp [hsc] at hs }
    · exact h
  · exact h

/-- Extending a well-formed factory at a zero divisor keeps it well-formed. -/
theorem extendDivZero_wf {F : @Lambda.Factory CoreLParams} (h : FactoryWF F) :
    FactoryWF (extendDivZero F) :=
  ⟨fun lf hlf => by
    simp only [extendDivZero, Factory.map] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    exact divZeroFunc_wf (h.lfuncs_wf g hg)⟩

/-- Extending a factory at a zero divisor keeps its constructors, so a factory with no Boolean
    constructor keeps none. -/
theorem extendDivZero_constrsNotBool {F : @Lambda.Factory CoreLParams}
    (h : F.ConstrsNotBool) : (extendDivZero F).ConstrsNotBool := by
  intro fn hfn hc S
  simp only [extendDivZero, Factory.map] at hfn
  obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hfn
  have hgc : g.isConstr = true ∧ (divZeroFunc g).output = g.output := by
    unfold divZeroFunc at hc ⊢; split at hc <;> (try split at hc) <;> simp_all
  rw [hgc.2]; exact h g hg hgc.1 S

end -- public section

end Core
