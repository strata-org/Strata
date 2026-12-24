/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.UnspecifiedValues
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.FactoryWF
import all Strata.Languages.Core.UnspecifiedValues
import all Strata.Languages.Core.Counterexample.DivZero
import Strata.Languages.Core.Counterexample.DivZeroProps
import Strata.DL.Lambda.LTyUnify
import all Strata.Languages.Core.DataLitsProps
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
public import Strata.DL.Lambda.FactoryProps
public import Strata.DL.Lambda.Denote.FactoryMapProps
public import Strata.DL.Lambda.LExprEvalAnnotateProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.DL.Lambda.Denote.LExprAnnotated
public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.Assumptions

/-! # Well-formedness of the factories that value unspecified applications

`extendUnspecified dflt ops F` and `evalDivZero ints F` (`Strata.Languages.Core.UnspecifiedValues`)
extend the evaluators of the destructors, and of the division and remainder operators, of `F`
with a constant where Core leaves their value unspecified. Each keeps a well-formed factory
well-formed, and keeps the conditions under which evaluation preserves denotation
(`FactoryG.EvalSoundWF`): the constant it answers with is well typed at the instantiated result
type, has operator annotations consistent with the factory, and has no free variables. Each keeps
short-circuit functions, and every function it does not extend, as they are.

Both are a map of the factory that changes evaluators only (`LFuncG.EvalOnly`);
`FactoryG.evalSoundWF_map` proves the conditions for any such map from the conditions on the
results its evaluators add. Both extend the evaluators they change, so a model of the extended
factory is a model of `F` (`Interp.ofExtendUnspecified`, `Interp.ofEvalDivZero`).

Key theorems: `unspecifiedFunc_wf`, `extendUnspecified_wf`, `extendUnspecified_evalSoundWF`,
`extendUnspecified_shortCircuitAnnotates`, `extendUnspecified_bindsTo`, `evalDivZero_evalSoundWF`,
`evalDivZero_shortCircuitAnnotates`, `evalDivZero_bindsTo`, `Interp.ofExtendUnspecified`,
`Interp.ofEvalDivZero`. -/

namespace Core
open Lambda

public section

/-! ## Destructors applied to another constructor -/

variable {F : @Lambda.Factory CoreLParams} {dflt : LMonoTy → Option LConst} {ops : List String}

/-- A successful `unspecifiedEval` run is the run of the original evaluator, or, where that gives
    nothing, the constant `unspecifiedConst` gives as an expression with the metadata of the
    call (`dataLitsConst`), on `n` arguments, well typed at the result type of the annotation
    after `n` arguments, and whose datatype values name constructors of `F`. -/
private theorem unspecifiedEval_some {name : String} {n : Nat} {ce : ConcreteEval CoreLParams}
    {md : CoreExprMetadata} {ty : Option LMonoTy} {args : List (LExprM CoreLParams)}
    {r : LExprM CoreLParams} (h : unspecifiedEval F dflt name n ce md ty args = some r) :
    ce md ty args = some r ∨ (ce md ty args = none ∧ ∃ c, r = dataLitsConst F md c ∧
      unspecifiedConst F dflt name ty args = some c ∧ args.length = n ∧ c.wt = true ∧
      ty.map (LMonoTy.arrowResult n) = some c.ty ∧ c.ctorsIn F = true) := by
  unfold unspecifiedEval at h
  cases hc : ce md ty args with
  | some r' => exact .inl (by simpa [hc] using h)
  | none =>
    simp only [hc, Option.orElse_none, Option.bind_eq_some_iff] at h
    obtain ⟨c, hu, hif⟩ := h
    split at hif
    · rename_i hg
      exact .inr ⟨rfl, c, (Option.some.inj hif).symm, hu, hg⟩
    · cases hif

/-- `unspecifiedFunc F dflt ops f` differs from `f` in its concrete evaluator only. -/
private theorem unspecifiedFunc_eq (f : LFunc CoreLParams) :
    unspecifiedFunc F dflt ops f =
      { f with concreteEval := (unspecifiedFunc F dflt ops f).concreteEval } := by
  unfold unspecifiedFunc; split <;> (try split) <;> rfl

/-- The concrete evaluator of `unspecifiedFunc F dflt ops f`: `f`'s, extended by `unspecifiedEval`
    when `f` is an operator whose value Core leaves unspecified and `ops` does not name, neither a
    constructor nor short-circuit. -/
private theorem unspecifiedFunc_concreteEval (f : LFunc CoreLParams) :
    (unspecifiedFunc F dflt ops f).concreteEval = f.concreteEval.map fun ce =>
      if isUnspecifiedOp ops f = true ∧ f.isConstr = false ∧
          Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = false then
        unspecifiedEval F dflt f.name.name f.inputs.length ce
      else ce := by
  unfold unspecifiedFunc; split <;> (try split) <;> simp_all

/-- `unspecifiedFunc F dflt ops` keeps a function that is not an operator whose value Core leaves
    unspecified and `ops` does not name, a constructor, or a short-circuit function as it is. -/
private theorem unspecifiedFunc_of_not {f : LFunc CoreLParams}
    (h : isUnspecifiedOp ops f = false ∨ f.isConstr = true ∨
      Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = true) :
    unspecifiedFunc F dflt ops f = f := by
  unfold unspecifiedFunc; split <;> (try split) <;> simp_all

/-- **`unspecifiedFunc` keeps a function well-formed**: the constant it adds is returned on as
    many arguments as the function has inputs, depends on the arguments only up to their
    metadata, and has no free variables. -/
theorem unspecifiedFunc_wf {f : LFunc CoreLParams} (h : LFuncWF f) :
    LFuncWF (unspecifiedFunc F dflt ops f) := by
  unfold unspecifiedFunc
  split
  · rename_i ce hce
    split
    · rename_i hc
      obtain ⟨-, hcon, hsc⟩ := hc
      exact {
        toFuncWF := h.toFuncWF
        constr_no_eval := by simp [hcon]
        typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
        concreteEval_argmatch := by
          intro fn md opTy args res hfn hres
          cases hfn
          rcases unspecifiedEval_some hres with hr | ⟨-, c, -, -, hlen, -⟩
          · exact h.concreteEval_argmatch ce md opTy args res hce hr
          · exact hlen
        body_or_concreteEval := by
          have hb := h.body_or_concreteEval
          simp_all
        concreteEval_eraseMetadata := by
          intro fn hfn md1 md2 opTy args1 args2 res1 he hres
          cases hfn
          rcases unspecifiedEval_some hres with hr | ⟨hn1, c, rfl, hu, hlen, hwt, hty, hci⟩
          · obtain ⟨r2, hr2, heq⟩ :=
              h.concreteEval_eraseMetadata ce hce md1 md2 opTy args1 args2 _ he hr
            exact ⟨r2, by simp [unspecifiedEval, hr2], heq⟩
          · cases hc2 : ce md2 opTy args2 with
            | some r =>
              obtain ⟨r', hr', -⟩ :=
                h.concreteEval_eraseMetadata ce hce md2 md1 opTy args2 args1 r he.symm hc2
              simp [hr'] at hn1
            | none =>
              have hu2 : unspecifiedConst F dflt f.name.name opTy args2 = some c := by
                rw [← hu, unspecifiedConst, unspecifiedConst, he]
              have hlen2 : args2.length = f.inputs.length := by
                rw [← hlen, ← List.length_map (f := LExpr.eraseMetadata) (as := args2), ← he,
                  List.length_map]
              exact ⟨dataLitsConst F md2 c,
                by simp [unspecifiedEval, hc2, hu2, hlen2, hwt, hty, hci],
                eraseMetadata_dataLitsConst md1 md2 c⟩
        concreteEval_freeVars := by
          intro fn hfn md opTy args res hres z hz
          cases hfn
          rcases unspecifiedEval_some hres with hr | ⟨-, c, rfl, -⟩
          · exact h.concreteEval_freeVars ce hce md opTy args _ hr z hz
          · simpa [LExpr.LExpr.getVars] using getVars_decideChain (F := F) (.const md c) rfl z hz
        shortCircuit_substFvars := by intro hs; simp [hsc] at hs }
    · exact h
  · exact h

/-- **Extending a well-formed factory with values for unspecified destructor applications keeps
    it well-formed.** -/
theorem extendUnspecified_wf (h : FactoryWF F) : FactoryWF (extendUnspecified dflt ops F) :=
  ⟨fun lf hlf => by
    simp only [extendUnspecified, FactoryG.map] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    exact unspecifiedFunc_wf (h.lfuncs_wf g hg)⟩

/-- **Extending a factory with values for unspecified destructor applications keeps the
    conditions under which evaluation preserves denotation** (`FactoryG.EvalSoundWF`): an added
    result is a constant well typed at the instantiated output type, whose datatype values name
    constructors of `F`, and which has no free variables. -/
theorem extendUnspecified_evalSoundWF (h : FactoryG.EvalSoundWF F) :
    FactoryG.EvalSoundWF (extendUnspecified dflt ops F) := by
  refine FactoryG.evalSoundWF_map unspecifiedFunc_eq
    (fun f hc => unspecifiedFunc_of_not (.inr (.inl hc)))
    (fun f hf => unspecifiedFunc_wf hf) (fun f _ ce' hce' => ?_) h
  rw [unspecifiedFunc_concreteEval] at hce'
  obtain ⟨ce, hce, rfl⟩ := Option.map_eq_some_iff.1 hce'
  refine ⟨ce, hce, fun md ty args r hr => ?_⟩
  split at hr
  · rcases unspecifiedEval_some hr with hr | ⟨-, c, rfl, -, -, hcwt, hty, hci⟩
    · exact .inl hr
    · refine .inr ⟨List.eq_nil_iff_forall_not_mem.2 fun z hz => by
        simpa [LExpr.LExpr.getVars] using getVars_decideChain (F := F) (.const md c) rfl z hz,
        opsConsistent_dataLitsConst h.wf.choose_spec.factoryWF md hci, fun S hS _ => ?_⟩
      subst hS
      simp only [Option.map_some, Option.some.injEq] at hty
      exact (hty.symm.trans (arrowResult_instTy _ S)) ▸
        decideChain_hasTypeA (F := F) (.const md c) rfl (LExpr.HasTypeA.const hcwt)
  · exact .inl hr

/-- Extending a factory with values for unspecified destructor applications keeps its
    short-circuit functions as they are, so it keeps `FactoryG.ShortCircuitAnnotates`. -/
theorem extendUnspecified_shortCircuitAnnotates (h : FactoryG.ShortCircuitAnnotates F) :
    FactoryG.ShortCircuitAnnotates (extendUnspecified dflt ops F) :=
  FactoryG.shortCircuitAnnotates_map unspecifiedFunc_eq
    (fun _ hs => unspecifiedFunc_of_not (.inr (.inr hs))) h

/-- Extending a factory with values for unspecified destructor applications keeps a binding to a
    function that is not an operator whose value Core leaves unspecified (`isUnspecifiedOp`). -/
theorem extendUnspecified_bindsTo {n : String} {f : LFunc CoreLParams} (h : F.BindsTo n f)
    (hf : isUnspecifiedOp ops f = false) : (extendUnspecified dflt ops F).BindsTo n f :=
  h.map (unspecifiedFunc_of_not (.inl hf))

/-! ## Division and remainder by zero -/

/-- `divZeroFunc ints f` differs from `f` in its concrete evaluator only. -/
private theorem divZeroFunc_eq {ints : Bool} (f : LFunc CoreLParams) :
    divZeroFunc ints f = { f with concreteEval := (divZeroFunc ints f).concreteEval } := by
  unfold divZeroFunc; split <;> (try split) <;> rfl

/-- `divZeroFunc ints` keeps a function without two inputs, a constructor, or a short-circuit
    function as it is. -/
private theorem divZeroFunc_of_not {ints : Bool} {f : LFunc CoreLParams}
    (h : f.inputs.length ≠ 2 ∨ f.isConstr = true ∨
      Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = true) :
    divZeroFunc ints f = f := by
  unfold divZeroFunc; split <;> (try split) <;> simp_all

/-- A result `divZeroEval` gives a function `f` with the signature `divZeroTyped` asks for is a
    bitvector or integer literal with the call's metadata, well typed at every instance of `f`'s
    output on arguments well typed at the same instance of its inputs. -/
private theorem divZeroEval_typed {ints : Bool} {f : LFunc CoreLParams}
    (ht : divZeroTyped f = true) {md : CoreExprMetadata} {ty : Option LMonoTy}
    {args : List (LExprM CoreLParams)} {r : LExprM CoreLParams}
    (h : divZeroEval ints f.name.name md ty args = some r) :
    (∃ c, r = .const md c ∧ c.ctorsIn F = true) ∧ ∀ S,
      List.Rel₂ (LExpr.HasTypeA []) args ((f.inputs.map Prod.snd).map (LMonoTy.subst S)) →
      LExpr.HasTypeA [] r (LMonoTy.subst S f.output) := by
  unfold divZeroEval at h
  unfold divZeroTyped at ht
  split at h
  · rename_i n x _ y _ op hop
    rw [hop] at ht
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨⟨_, rfl, rfl⟩, fun S ha => ?_⟩
      have hs : (bvDivZeroValue op (0 : BitVec 0)).isNone = false := by
        cases op <;> simp_all [bvDivZeroValue]
      simp only [hs, Bool.false_or] at ht
      split at ht
      · rename_i a b c hin hout
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        rw [hin] at ha
        simp only [List.map_cons, List.map_nil, LMonoTy.subst_bitvec] at ha
        rcases ha with _ | ⟨(_ | _), _⟩
        rw [hout, LMonoTy.subst_bitvec]
        exact LExpr.HasTypeA.const rfl
      · cases ht
    · cases h
  · rename_i x y op hop
    rw [hop] at ht
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨⟨_, rfl, rfl⟩, fun S _ => ?_⟩
      have hs : (intDivZeroValue op 0).isNone = false := by
        cases op <;> simp_all [intDivZeroValue]
      simp only [hs, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ht
      rw [ht.2, LMonoTy.int, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, List.map_nil]
      exact LExpr.HasTypeA.const rfl
    · cases h
  · cases h

/-- **Giving division and remainder by zero a value keeps the conditions under which evaluation
    preserves denotation** (`FactoryG.EvalSoundWF`): `evalDivZero` extends a factory only when
    each of its division and remainder operators has the signature of Core's (`divZeroTyped`),
    and the literal an extended evaluator adds then has the instantiated output type, no
    datatype value and no free variable. -/
theorem evalDivZero_evalSoundWF {ints : Bool} (h : FactoryG.EvalSoundWF F) :
    FactoryG.EvalSoundWF (evalDivZero ints F) := by
  unfold evalDivZero
  split
  · rename_i hall
    refine FactoryG.evalSoundWF_map divZeroFunc_eq
      (fun f hc => divZeroFunc_of_not (.inr (.inl hc)))
      (fun f hf => divZeroFunc_wf hf) (fun f hf ce' hce' => ?_) h
    have ht : divZeroTyped f = true := Array.all_eq_true_iff_forall_mem.1 hall f hf
    cases hce : f.concreteEval with
    | none => simp [divZeroFunc, hce] at hce'
    | some ce =>
      refine ⟨ce, rfl, fun md ty args r hr => ?_⟩
      simp only [divZeroFunc, hce] at hce'
      split at hce'
      · cases hce'
        cases hc : ce md ty args with
        | some r' => exact .inl (by simpa [hc, Option.orElse] using hr)
        | none =>
          simp only [hc, Option.orElse] at hr
          obtain ⟨⟨c, rfl, hci⟩, hty⟩ := divZeroEval_typed (F := F) ht hr
          exact .inr ⟨by simp, hci, fun S _ ha => hty S ha⟩
      · exact .inl (Option.some.inj (hce.symm.trans hce') ▸ hr)
  · exact h

/-- Giving division and remainder by zero a value keeps short-circuit functions as they are, so
    it keeps `FactoryG.ShortCircuitAnnotates`. -/
theorem evalDivZero_shortCircuitAnnotates {ints : Bool} (h : FactoryG.ShortCircuitAnnotates F) :
    FactoryG.ShortCircuitAnnotates (evalDivZero ints F) := by
  unfold evalDivZero
  split
  · exact FactoryG.shortCircuitAnnotates_map divZeroFunc_eq
      (fun _ hs => divZeroFunc_of_not (.inr (.inr hs))) h
  · exact h

/-- Giving division and remainder by zero a value keeps a binding to a function without two
    inputs. -/
theorem evalDivZero_bindsTo {ints : Bool} {n : String} {f : LFunc CoreLParams}
    (h : F.BindsTo n f) (hf : f.inputs.length ≠ 2) : (evalDivZero ints F).BindsTo n f := by
  unfold evalDivZero
  split
  · exact h.map (divZeroFunc_of_not (.inl hf))
  · exact h

/-! ## Models -/

/-- **A model of `extendUnspecified dflt ops F` is a model of `F`**, with the same
    interpretation: each extended evaluator gives the result of the evaluator it extends
    wherever that one gives one. -/
def Interp.ofExtendUnspecified (M : Interp (extendUnspecified dflt ops F)) : Interp F :=
  Interp.ofMap unspecifiedFunc_eq (fun _ hc => unspecifiedFunc_of_not (.inr (.inl hc)))
    (fun f _ ce hce => ⟨_, by rw [unspecifiedFunc_concreteEval, hce]; rfl,
      fun md ty args r hr => by
        dsimp only
        split
        · show (ce md ty args).orElse _ = _
          rw [hr]
          rfl
        · exact hr⟩) M

/-- **A model of `evalDivZero ints F` is a model of `F`**, with the same interpretation: each
    extended evaluator gives the result of the evaluator it extends wherever that one gives
    one. -/
def Interp.ofEvalDivZero {ints : Bool} (M : Interp (evalDivZero ints F)) : Interp F := by
  unfold evalDivZero at M
  split at M
  · refine Interp.ofMap divZeroFunc_eq (fun _ hc => divZeroFunc_of_not (.inr (.inl hc)))
      (fun f _ ce hce => ?_) M
    unfold divZeroFunc
    rw [hce]
    dsimp only
    split
    · exact ⟨_, rfl, fun md ty args r hr => by
        show (ce md ty args).orElse _ = _
        rw [hr]
        rfl⟩
    · exact ⟨ce, hce, fun _ _ _ _ h => h⟩
  · exact M

end -- public section
end Core
