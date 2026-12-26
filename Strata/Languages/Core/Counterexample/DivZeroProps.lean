/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.DivZero
import all Strata.Languages.Core.Counterexample.DivZero
import all Strata.Languages.Core.Counterexample.Probes
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps

/-! # The factory extended at a zero divisor

`extendDivZero F` gives the bitvector divisions and remainders SMT-LIB's value at a zero divisor,
and the integer divisions and remainders Lean's value there, as a fallback of their concrete
evaluators. `extendModelDivZero table F` gives the integer divisions and remainders the solver
model's value at a zero divisor, where the probe table `table` holds one, before their concrete
evaluators. Both keep a factory well-formed (`divZeroFunc_wf`, `extendDivZero_wf`,
`modelDivZeroFunc_wf`, `extendModelDivZero_wf`) and without Boolean constructors
(`extendDivZero_constrsNotBool`, `extendModelDivZero_constrsNotBool`), the premises the
end-to-end soundness theorem takes of the factory the lift replays with. The model's value
applies only to two integer literals with a zero divisor (`modelDivZeroEval_eq_some`). The
three layers together evaluate an integer division or remainder by zero to the replay's value
(`replayFunc_eval_divZero`). -/

namespace Core
open Lambda

public section

/-- `divZeroEval` succeeds only on two arguments, with a result without free variables. -/
private theorem divZeroEval_some {ints : Bool} {name : String} {md : CoreExprMetadata}
    {ty : Option LMonoTy} {args : List (Core.CoreExpr)} {r : Core.CoreExpr}
    (h : divZeroEval ints name md ty args = some r) :
    args.length = 2 ∧ LExpr.LExpr.getVars r = [] := by
  unfold divZeroEval at h
  split at h
  · split at h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, by simp⟩
    · cases h
  · split at h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, by simp⟩
    · cases h
  · cases h

/-- Two argument lists equal up to metadata, the first of two literals `c1` and `c2`, are two
    literals `c1` and `c2`. -/
private theorem args_eraseMetadata_consts {m1 m2 : CoreExprMetadata} {c1 c2 : LConst}
    {args2 : List (Core.CoreExpr)}
    (he : [LExpr.const m1 c1, LExpr.const m2 c2].map LExpr.eraseMetadata =
      args2.map LExpr.eraseMetadata) :
    ∃ m1' m2', args2 = [.const m1' c1, .const m2' c2] := by
  match args2, he with
  | [a, b], he =>
    cases a <;> cases b <;>
      simp only [List.map_cons, List.map_nil, LExpr.eraseMetadata, LExpr.replaceMetadata,
        List.cons.injEq, LExpr.const.injEq, and_true, true_and, reduceCtorEq, false_and,
        and_false] at he
    obtain ⟨h1, h2⟩ := he
    cases h1; cases h2
    exact ⟨_, _, rfl⟩
  | [], he => simp at he
  | [_], he => simp at he
  | _ :: _ :: _ :: _, he => simp at he

/-- `divZeroEval` gives metadata-equivalent results on metadata-equivalent arguments, whatever
    the metadata parameter. -/
private theorem divZeroEval_eraseMetadata {ints : Bool} {name : String}
    {md1 md2 : CoreExprMetadata} {ty : Option LMonoTy} {args1 args2 : List (Core.CoreExpr)}
    {r1 : Core.CoreExpr}
    (he : args1.map LExpr.eraseMetadata = args2.map LExpr.eraseMetadata)
    (h : divZeroEval ints name md1 ty args1 = some r1) :
    ∃ r2, divZeroEval ints name md2 ty args2 = some r2 ∧
      LExpr.eraseMetadata r1 = LExpr.eraseMetadata r2 := by
  unfold divZeroEval at h
  split at h
  · split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨m1', m2', rfl⟩ := args_eraseMetadata_consts he
      exact ⟨.const md2 (.bitvecConst _ v), by simp [divZeroEval, *],
        by simp [LExpr.eraseMetadata, LExpr.replaceMetadata]⟩
    · cases h
  · split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨m1', m2', rfl⟩ := args_eraseMetadata_consts he
      exact ⟨.const md2 (.intConst v), by simp [divZeroEval, *],
        by simp [LExpr.eraseMetadata, LExpr.replaceMetadata]⟩
    · cases h
  · cases h

/-- `divZeroFunc` keeps a function well-formed. -/
theorem divZeroFunc_wf {ints : Bool} {f : LFunc CoreLParams} (h : LFuncWF f) :
    LFuncWF (divZeroFunc ints f) := by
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
theorem extendDivZero_wf {F : @Lambda.Factory CoreLParams} {ints : Bool} (h : FactoryWF F) :
    FactoryWF (extendDivZero F ints) :=
  ⟨fun lf hlf => by
    simp only [extendDivZero, FactoryG.map] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    exact divZeroFunc_wf (h.lfuncs_wf g hg)⟩

/-- Extending a factory at a zero divisor keeps its constructors, so a factory with no Boolean
    constructor keeps none. -/
theorem extendDivZero_constrsNotBool {F : @Lambda.Factory CoreLParams} {ints : Bool}
    (h : F.ConstrsNotBool) : (extendDivZero F ints).ConstrsNotBool := by
  intro fn hfn hc S
  simp only [extendDivZero, FactoryG.map] at hfn
  obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hfn
  have hgc : g.isConstr = true ∧ (divZeroFunc ints g).output = g.output := by
    unfold divZeroFunc at hc ⊢; split at hc <;> (try split at hc) <;> simp_all
  rw [hgc.2]; exact h g hg hgc.1 S

/-! ## The model's value at a zero divisor -/

/-- `modelDivZeroEval` succeeds only on two arguments, with a result without free variables. -/
private theorem modelDivZeroEval_some {table : ProbeTable} {name : String}
    {md : CoreExprMetadata} {ty : Option LMonoTy} {args : List (Core.CoreExpr)}
    {r : Core.CoreExpr} (h : modelDivZeroEval table name md ty args = some r) :
    args.length = 2 ∧ LExpr.LExpr.getVars r = [] := by
  unfold modelDivZeroEval at h
  split at h
  · split at h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, by simp⟩
    · cases h
  · cases h

/-- **`modelDivZeroEval` gives a value only at an integer zero divisor**: on two integer literals
    `x` and `0`, for a function whose integer operator kind `op` has a value of the table there
    (`modelIntDivZeroValue table op x`), and that value is its result. So `extendModelDivZero`
    changes a factory's evaluators only at such applications. -/
theorem modelDivZeroEval_eq_some {table : ProbeTable} {name : String}
    {md : CoreExprMetadata} {ty : Option LMonoTy} {args : List (Core.CoreExpr)}
    {r : Core.CoreExpr} (h : modelDivZeroEval table name md ty args = some r) :
    ∃ m1 m2 x op v, args = [.const m1 (.intConst x), .const m2 (.intConst 0)] ∧
      CoreOp.ofString name = .numeric ⟨.int, op⟩ ∧ modelIntDivZeroValue table op x = some v ∧
      r = .const md (.intConst v) := by
  unfold modelDivZeroEval at h
  split at h
  · rename_i m1 x m2 y op hop
    split at h
    · rename_i hy
      subst hy
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨m1, m2, x, op, v, rfl, hop, hv, rfl⟩
    · cases h
  · cases h

/-- `modelDivZeroEval` gives metadata-equivalent results on metadata-equivalent arguments,
    whatever the metadata parameter. -/
private theorem modelDivZeroEval_eraseMetadata {table : ProbeTable} {name : String}
    {md1 md2 : CoreExprMetadata} {ty : Option LMonoTy} {args1 args2 : List (Core.CoreExpr)}
    {r1 : Core.CoreExpr}
    (he : args1.map LExpr.eraseMetadata = args2.map LExpr.eraseMetadata)
    (h : modelDivZeroEval table name md1 ty args1 = some r1) :
    ∃ r2, modelDivZeroEval table name md2 ty args2 = some r2 ∧
      LExpr.eraseMetadata r1 = LExpr.eraseMetadata r2 := by
  unfold modelDivZeroEval at h
  split at h
  · split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨m1', m2', rfl⟩ := args_eraseMetadata_consts he
      exact ⟨.const md2 (.intConst v), by simp [modelDivZeroEval, *],
        by simp [LExpr.eraseMetadata, LExpr.replaceMetadata]⟩
    · cases h
  · cases h

/-- `modelDivZeroFunc` keeps a function well-formed. -/
theorem modelDivZeroFunc_wf {table : ProbeTable} {f : LFunc CoreLParams} (h : LFuncWF f) :
    LFuncWF (modelDivZeroFunc table f) := by
  unfold modelDivZeroFunc
  split
  · rename_i ce hce
    split
    · rename_i hc
      obtain ⟨h2, hcon, hsc, -⟩ := hc
      exact {
        toFuncWF := h.toFuncWF
        constr_no_eval := by simp [hcon]
        typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
        concreteEval_argmatch := by
          intro fn md opTy args res hfn hres
          cases hfn
          cases hm : modelDivZeroEval table f.name.name md opTy args with
          | some r =>
            exact (modelDivZeroEval_some hm).1.trans h2.symm
          | none =>
            simp only [hm, Option.orElse] at hres
            exact h.concreteEval_argmatch ce md opTy args res hce hres
        body_or_concreteEval := by
          have := h.body_or_concreteEval; simp_all
        concreteEval_eraseMetadata := by
          intro fn hfn md1 md2 opTy args1 args2 res1 he hres
          cases hfn
          cases hm1 : modelDivZeroEval table f.name.name md1 opTy args1 with
          | some r =>
            simp only [hm1, Option.orElse] at hres; cases hres
            obtain ⟨r2, hr2, heq⟩ := modelDivZeroEval_eraseMetadata (md2 := md2) he hm1
            exact ⟨r2, by simp [hr2, Option.orElse], heq⟩
          | none =>
            simp only [hm1, Option.orElse] at hres
            cases hm2 : modelDivZeroEval table f.name.name md2 opTy args2 with
            | some r =>
              obtain ⟨r', hr', -⟩ := modelDivZeroEval_eraseMetadata (md2 := md1) he.symm hm2
              simp [hr'] at hm1
            | none =>
              obtain ⟨r2, hr2, heq⟩ :=
                h.concreteEval_eraseMetadata ce hce md1 md2 opTy args1 args2 res1 he hres
              exact ⟨r2, by simp [hm2, Option.orElse, hr2], heq⟩
        concreteEval_freeVars := by
          intro fn hfn md opTy args res hres z hz
          cases hfn
          cases hm : modelDivZeroEval table f.name.name md opTy args with
          | some r =>
            simp only [hm, Option.orElse] at hres; cases hres
            simp [(modelDivZeroEval_some hm).2] at hz
          | none =>
            simp only [hm, Option.orElse] at hres
            exact h.concreteEval_freeVars ce hce md opTy args res hres z hz
        shortCircuit_substFvars := by intro hs; simp [hsc] at hs }
    · exact h
  · exact h

/-- Extending a well-formed factory with the model's values at a zero divisor keeps it
    well-formed. -/
theorem extendModelDivZero_wf {table : ProbeTable} {F : @Lambda.Factory CoreLParams}
    (h : FactoryWF F) : FactoryWF (extendModelDivZero table F) := by
  unfold extendModelDivZero
  split
  · exact h
  · exact ⟨fun lf hlf => by
      simp only [FactoryG.map] at hlf
      obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
      exact modelDivZeroFunc_wf (h.lfuncs_wf g hg)⟩

/-- Extending a factory with the model's values at a zero divisor keeps its constructors, so a
    factory with no Boolean constructor keeps none. -/
theorem extendModelDivZero_constrsNotBool {table : ProbeTable} {F : @Lambda.Factory CoreLParams}
    (h : F.ConstrsNotBool) : (extendModelDivZero table F).ConstrsNotBool := by
  unfold extendModelDivZero
  split
  · exact h
  · intro fn hfn hc S
    simp only [FactoryG.map] at hfn
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hfn
    have hgc : g.isConstr = true ∧ (modelDivZeroFunc table g).output = g.output := by
      unfold modelDivZeroFunc at hc ⊢; split at hc <;> (try split at hc) <;> simp_all
    rw [hgc.2]; exact h g hg hgc.1 S

/-! ## The replay factory at an integer zero divisor -/

/-- `isModelDivZeroOp` is `false` exactly where `modelIntDivZeroValue` gives no value whatever
    the table. -/
private theorem modelIntDivZeroValue_of_not_isModelDivZeroOp {table : ProbeTable}
    {name : String} {op : NumericOpKind} (hop : CoreOp.ofString name = .numeric ⟨.int, op⟩)
    (h : isModelDivZeroOp name = false) (x : Int) : modelIntDivZeroValue table op x = none := by
  unfold isModelDivZeroOp at h
  rw [hop] at h
  cases op <;> simp_all [modelIntDivZeroValue]

/-- **The replay's factory evaluates an integer division or remainder by zero to the replay's
    value.** For a function `f` that is not a constructor, is not short-circuit, has two inputs
    and an evaluator `ce` that declines the integer literals `x` and `0`, and whose name parses
    as an integer division or remainder operator `op` (one `intDivZeroValue` gives a value):
    the function the replay evaluates it as, `f` extended at a zero divisor (`divZeroFunc`),
    then with the probe table (`probeFunc`), then with the model's values
    (`modelDivZeroFunc`), evaluates `x` and `0` to the model's value where the table gives one,
    Lean's elsewhere: the value `replayDivZeroValue_eq_replayOpInterp` shows is that of
    `replayOpInterp table`. The probe layer runs the function's own evaluator first, so it never
    reads the table here. The step from `op` to the operator's name is `CoreOp.ofString`'s
    parse, which the kernel cannot evaluate on a string literal, so it is a premise. -/
theorem replayFunc_eval_divZero (table : ProbeTable) {f : LFunc CoreLParams}
    {ce : ConcreteEval CoreLParams} {op : NumericOpKind} (hce : f.concreteEval = some ce)
    (h2 : f.inputs.length = 2) (hcon : f.isConstr = false)
    (hsc : Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false)
    (hop : CoreOp.ofString f.name.name = .numeric ⟨.int, op⟩)
    (hint : (intDivZeroValue op 0).isSome)
    {md : CoreExprMetadata} {ty : Option LMonoTy} {m1 m2 : CoreExprMetadata} {x : Int}
    (hdecl : ce md ty [.const m1 (.intConst x), .const m2 (.intConst 0)] = none) :
    ∃ ce', (modelDivZeroFunc table (probeFunc table (divZeroFunc true f))).concreteEval =
        some ce' ∧
      ce' md ty [.const m1 (.intConst x), .const m2 (.intConst 0)] =
        ((modelIntDivZeroValue table op x).orElse fun _ => intDivZeroValue op x).map
          fun v => .const md (.intConst v) := by
  let args : List (Core.CoreExpr) := [.const m1 (.intConst x), .const m2 (.intConst 0)]
  -- `op` is an integer division or remainder, so Lean's value at `x` and `0` exists.
  obtain ⟨w, hw⟩ : ∃ w, intDivZeroValue op x = some w := by
    cases op <;> simp_all [intDivZeroValue]
  -- Step 1: `divZeroFunc f` evaluates the arguments to Lean's value.
  have hdz : (divZeroFunc true f).concreteEval = some (fun md ty args =>
      (ce md ty args).orElse fun _ => divZeroEval true f.name.name md ty args) := by
    simp [divZeroFunc, hce, h2, hcon, hsc]
  have hdzv : divZeroEval true f.name.name md ty args = some (.const md (.intConst w)) := by
    simp [args, divZeroEval, hop, hw]
  -- Step 2: the probe layer keeps that value: it runs the function's own evaluator first.
  have hpr : ∃ cp, (probeFunc table (divZeroFunc true f)).concreteEval = some cp ∧
      cp md ty args = some (.const md (.intConst w)) := by
    unfold probeFunc
    split
    · exact ⟨_, rfl, by simp [hdz, args, hdecl, Option.orElse, hdzv]⟩
    · exact ⟨_, hdz, by simp [args, hdecl, Option.orElse, hdzv]⟩
  obtain ⟨cp, hcp, hcpv⟩ := hpr
  -- The probe layer keeps the function's shape and name.
  have hkeep : (probeFunc table (divZeroFunc true f)).inputs.length = 2 ∧
      (probeFunc table (divZeroFunc true f)).isConstr = false ∧
      Strata.DL.Util.FuncAttr.hasShortCircuit (probeFunc table (divZeroFunc true f)).attr = false ∧
      (probeFunc table (divZeroFunc true f)).name.name = f.name.name := by
    unfold probeFunc divZeroFunc; simp only [hce]; split <;> split <;> simp_all
  obtain ⟨k2, kcon, ksc, kname⟩ := hkeep
  -- Step 3: the model's layer reads the table first, where it may answer.
  unfold modelDivZeroFunc
  rw [hcp]
  dsimp only
  split
  · refine ⟨_, rfl, ?_⟩
    show (modelDivZeroEval table (probeFunc table (divZeroFunc true f)).name.name md ty args).orElse
      (fun _ => cp md ty args) = _
    rw [kname, hcpv, hw]
    simp only [args, modelDivZeroEval, hop, ↓reduceIte]
    cases modelIntDivZeroValue table op x <;> simp [Option.orElse]
  · rename_i hc
    have hm : isModelDivZeroOp f.name.name = false := by
      cases h : isModelDivZeroOp f.name.name
      · rfl
      · exact absurd ⟨k2, kcon, ksc, kname ▸ h⟩ hc
    refine ⟨cp, hcp, ?_⟩
    rw [hcpv, modelIntDivZeroValue_of_not_isModelDivZeroOp hop hm, hw]
    simp [Option.orElse]

end -- public section

end Core
