/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Factory
import Strata.Languages.Core.AggregateTypesFactoryProps
public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
public import Strata.DL.Lambda.LExprEvalAnnotateProps
public import Strata.DL.Lambda.OperationalSemanticsProps
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.FactoryInterp
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Factory
import Strata.Util.ListMapProps
import Strata.DL.Lambda.LExprProps

/-! # Program factories meet the conditions of evaluator soundness

A well-formed factory each of whose functions is a function of `Core.Factory` or a user function
meeting `UserFuncWF` (no concrete evaluator, not a constructor, a body that is well typed at its
signature, annotates its parameters with their declared types, and is `OpsConsistent` at the type
substitutions inlining uses) satisfies the conditions under which `LExpr.eval` preserves
denotation (`Lambda.Factory.EvalSoundWF`), and its short-circuit evaluators commute with
re-annotating free variables (`Lambda.Factory.ShortCircuitAnnotates`). `Core.Factory` is such a
factory. When the user functions' bodies call only functions of the factory, the factory also
brings in only its own operators (`Lambda.Factory.OpsClosed`), since `Core.Factory`'s concrete
evaluators return a constant or one of their arguments.

Key definitions: `Core.UserFuncWF`. Key theorems: `Core.programFactory_evalSoundWF`,
`Core.programFactory_shortCircuitAnnotates`, `Core.programFactory_opsClosed`,
`Core.factory_evalSoundWF`, `Core.factory_shortCircuitAnnotates`, `Core.factory_opsClosed`,
`Core.Factory_evalKeepsCtorsIn`.
-/

namespace Core

public section

/-- The shape of the results of a factory function's concrete evaluator: a well-typed constant
    of the function's output type or of the result type of the operator's type annotation, the
    second of exactly two arguments when both inputs and the output have type `bool`, or the `ite`
    chain `AggregateLitEval.selectChain` of a well-typed map literal and key whose value sort is
    the result type of the operator's type annotation. -/
private def EvalShape (fn : Lambda.LFunc CoreLParams) : Prop :=
  ∀ ceval, fn.concreteEval = some ceval → ∀ md opTy args r, ceval md opTy args = some r →
    (∃ m c, r = .const m c ∧ c.wt = true ∧
      (c.ty = fn.output ∨ opTy.map (Lambda.LMonoTy.arrowResult fn.inputs.length) = some c.ty)) ∨
    (∃ x, args = [x, r] ∧ fn.inputs.map Prod.snd = [.bool, .bool] ∧ fn.output = .bool) ∨
    (∃ m key d es k v, r = AggregateLitEval.selectChain m key d es ∧ key.wt = true ∧
      key.sort = k ∧ (Lambda.LConst.mapConst k v d ⟨es⟩).wt = true ∧
      opTy.map (Lambda.LMonoTy.arrowResult fn.inputs.length) = some v.toMonoTy)

/-- The concrete evaluator of a short-circuit factory function commutes with re-annotating the
    free variables of the arguments after the first. -/
private def SCShape (fn : Lambda.LFunc CoreLParams) : Prop :=
  Strata.DL.Util.FuncAttr.hasShortCircuit fn.attr = true →
    ∀ ceval, fn.concreteEval = some ceval →
    ∀ md opTy (a : Lambda.LExpr CoreLParams.mono) rest A,
      ceval md opTy (a :: rest.map (Lambda.LExpr.annotateFvars A)) =
        (ceval md opTy (a :: rest)).map (Lambda.LExpr.annotateFvars A)

open Lambda in
/-- A `unaryOp` evaluator returns a constant of its output type, provided the literal builder
    of the output type builds constants of that type; it is not a short-circuit function. -/
private theorem unaryOp_shape {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {f : InV → OutV} {guard pre hI hO hp}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩) :
    EvalShape (unaryOp n f guard pre hI hO hp).func ∧
      SCShape (unaryOp n f guard pre hI hO hp).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, fun h => nomatch h⟩
  cases hce
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
        obtain ⟨m, c, h1, h2, h3⟩ := hmk md (f _)
        exact ⟨m, c, h1, h2, .inl h3⟩
      · cases h
    · cases h
  · cases h

open Lambda in
/-- A `binaryOp` evaluator returns a constant of its output type, provided the literal builder
    of the output type builds constants of that type; it is not a short-circuit function. -/
private theorem binaryOp_shape {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV → InV → OutV} {guard pre hI hO hp}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩) :
    EvalShape (binaryOp n g guard pre hI hO hp).func ∧
      SCShape (binaryOp n g guard pre hI hO hp).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, fun h => nomatch h⟩
  cases hce
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
        obtain ⟨m, c, h1, h2, h3⟩ := hmk md (g _ _)
        exact ⟨m, c, h1, h2, .inl h3⟩
      · cases h
    · cases h
  · cases h

open Lambda in
/-- A `heteroBinaryOp` evaluator returns a constant of its output type, provided the literal builder
    of the output type builds constants of that type; it is not a short-circuit function. -/
private theorem heteroBinaryOp_shape {inTy1 inTy2 outTy : LMonoTy} {InV1 InV2 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → OutV} {guard pre hI1 hI2 hO hp}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩) :
    EvalShape (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func ∧
      SCShape (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, fun h => nomatch h⟩
  cases hce
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
        obtain ⟨m, c, h1, h2, h3⟩ := hmk md (g _ _)
        exact ⟨m, c, h1, h2, .inl h3⟩
      · cases h
    · cases h
  · cases h

open Lambda in
/-- A `ternaryOp` evaluator returns a constant of its output type, provided the literal builder
    of the output type builds constants of that type; it is not a short-circuit function. -/
private theorem ternaryOp_shape {inTy1 inTy2 inTy3 outTy : LMonoTy} {InV1 InV2 InV3 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType inTy3 InV3] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → InV3 → OutV} {hI1 hI2 hI3 hO nm hnm}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩) :
    EvalShape (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func ∧
      SCShape (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, fun h => nomatch h⟩
  cases hce
  simp only at h
  split at h
  · split at h
    · cases h
      obtain ⟨m, c, h1, h2, h3⟩ := hmk md _
      exact ⟨m, c, h1, h2, .inl h3⟩
    · cases h
  · cases h

open Lambda in
/-- A `shortCircuitOp` evaluator returns a Boolean constant or its second argument, and commutes
    with re-annotating the free variables of the arguments after the first. -/
private theorem shortCircuitOp_shape {n : CoreLParams.Identifier} {absorb decided : Bool} :
    EvalShape (shortCircuitOp n absorb decided).func ∧
      SCShape (shortCircuitOp n absorb decided).func := by
  refine ⟨fun ceval hce md opTy args r h => ?_, fun _ ceval hce md opTy a rest A => ?_⟩
  · cases hce
    simp only at h
    split at h
    · split at h
      · split at h
        · cases h
          exact .inl ⟨_, _, rfl, rfl, .inl rfl⟩
        · cases h
          exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
      · cases h
    · cases h
  · cases hce
    rcases rest with _ | ⟨y, _ | ⟨z, t⟩⟩
    · rfl
    · simp only [List.map]
      split <;> (try split) <;> rfl
    · rfl

open Lambda in
/-- A `polyLitOp` evaluator returns a well-typed constant of the result type of the operator's
    type annotation; it is not a short-circuit function. -/
private theorem polyLitOp_shape {n : CoreLParams.Identifier}
    {ta inputs output ev axs pre atr hat}
    {h1 h2 h3 h4 h5 h6} :
    EvalShape (polyLitOp n ta inputs output ev axs pre atr hat h1 h2 h3 h4 h5 h6).func ∧
      SCShape (polyLitOp n ta inputs output ev axs pre atr hat h1 h2 h3 h4 h5 h6).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, fun h => by
    simp [polyLitOp, hat] at h⟩
  cases hce
  simp only at h
  split at h
  · obtain ⟨c, _, hres⟩ := Option.bind_eq_some_iff.mp h
    split at hres
    · rename_i hchk
      simp only [Option.some.injEq] at hres; subst hres
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨md, c, rfl, hchk.1.1, .inr hchk.1.2⟩
    · cases hres
  · cases h

open Lambda in
/-- The evaluator of `select` returns a literal of the result type of the operator's type
    annotation, or the `ite` chain of a well-typed map literal and key; it is not a short-circuit
    function. -/
private theorem mapSelect_shape : EvalShape mapSelectFunc.func ∧ SCShape mapSelectFunc.func := by
  refine ⟨fun ceval hce md opTy args r h => ?_, fun h => by
    simp [Strata.DL.Util.FuncAttr.hasShortCircuit, mapSelectFunc, mapSelectLitFunc, polyLitOp] at h⟩
  cases hce
  simp only [mapSelectEval] at h
  cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
  | some r' =>
    rw [hr] at h; cases h
    have hlit : EvalShape mapSelectLitFunc.func := by unfold mapSelectLitFunc; exact polyLitOp_shape.1
    rcases hlit _ rfl md opTy args _ hr with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr h1)
  | none =>
    rw [hr] at h
    simp only [Option.orElse] at h
    obtain ⟨k, v, d, es, key, -, -, hw, hkw, hks, hty, rfl⟩ :=
      AggregateLitEval.selectChainEval_some h
    exact .inr (.inr ⟨md, key, d, es, k, v, rfl, hkw, hks, hw, hty⟩)

/-- Every function of `Core.Factory`'s underlying array has an evaluator of the shape
    `EvalShape` and, if it is a short-circuit function, one that commutes with re-annotation. -/
private theorem all_shape :
    ∀ wf ∈ Core.WFFactoryArray.toList, EvalShape wf.func ∧ SCShape wf.func := by
  unfold Core.WFFactoryArray
  simp only [Array.toList_appendList, List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
    exact List.forall_mem_nil _
  all_goals
    first
    | exact unaryOp_shape
    | exact binaryOp_shape
    | exact heteroBinaryOp_shape
    | exact ternaryOp_shape
    | exact shortCircuitOp_shape
    | exact polyLitOp_shape
    | exact mapSelect_shape
    | exact unaryOp_shape (inTy := .bitvec _) (outTy := .int) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)
    | exact unaryOp_shape (inTy := .int) (outTy := .bitvec _) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)
    | exact ⟨fun _ hce => (nomatch hce), fun _ _ hce => (nomatch hce)⟩

/-- Every function of `Core.Factory` has an evaluator of the shape `EvalShape` and, if it is a
    short-circuit function, one that commutes with re-annotation. -/
private theorem shape_of_mem {fn : Lambda.LFunc CoreLParams} (h : fn ∈ Core.Factory.toArray) :
    EvalShape fn ∧ SCShape fn := by
  obtain ⟨wf, hwf, rfl⟩ :=
    Array.mem_map.mp (Lambda.Factory.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) h)
  exact all_shape wf (Array.mem_def.mp hwf)

/-- The type of a constant has no type variables, so type substitution leaves it unchanged. -/
private theorem LConst_ty_subst (c : Lambda.LConst) (S : Lambda.Subst) :
    c.ty.subst S = c.ty :=
  Lambda.LMonoTy.subst_no_relevant_keys _ _ (by
    intro x hx; rw [Lambda.LConst.ty_freeVars] at hx; cases hx)

/-- A concrete evaluator of a `Core.Factory` function returns, on arguments well typed at the
    input types instantiated by `S`, a result well typed at the output type instantiated by `S`. -/
private theorem evalWt_of_mem {fn : Lambda.LFunc CoreLParams} (hfn : fn ∈ Core.Factory.toArray)
    {ceval md args r} (hce : fn.concreteEval = some ceval) (S : Lambda.Subst)
    (h : ceval md (some (fn.instTy S)) args = some r)
    (hargs : List.Rel₂ (Lambda.LExpr.HasTypeA [])
      args ((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst S))) :
    Lambda.LExpr.HasTypeA [] r (fn.output.subst S) := by
  rcases (shape_of_mem hfn).1 ceval hce md _ args r h with
    ⟨m, c, rfl, hw, hc | hc⟩ | ⟨x, rfl, hin, hout⟩ | ⟨m, key, d, es, k, v, rfl, hkw, hks, hw, hc⟩
  · rw [← hc, LConst_ty_subst]
    exact .const hw
  · simp only [Lambda.LFunc.instTy, Option.map_some, Option.some.injEq] at hc
    have hlen : fn.inputs.length = ((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst S)).length :=
      by
        simp only [List.length_map]
        exact (List.length_map (as := (fn.inputs : List (CoreLParams.Identifier × Lambda.LMonoTy)))
          (f := Prod.snd)).symm
    rw [hlen, Lambda.LMonoTy.arrowResult_mkArrow'] at hc
    rw [hc]
    exact .const hw
  · rw [hin] at hargs
    rw [hout]
    cases hargs with
    | cons _ h2 => cases h2 with
      | cons h3 _ => exact h3
  · simp only [Lambda.LFunc.instTy, Option.map_some, Option.some.injEq] at hc
    have hlen : fn.inputs.length = ((fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst S)).length :=
      by
        simp only [List.length_map]
        exact (List.length_map (as := (fn.inputs : List (CoreLParams.Identifier × Lambda.LMonoTy)))
          (f := Prod.snd)).symm
    rw [hlen, Lambda.LMonoTy.arrowResult_mkArrow'] at hc
    rw [hc]
    exact AggregateLitEval.selectChain_hasType m hkw hks hw

/-- A concrete evaluator of a `Core.Factory` function returns a result satisfying a property `P`
    of expressions that holds of every constant, on arguments that satisfy `P`. -/
private theorem evalPres_of_mem {fn : Lambda.LFunc CoreLParams} (hfn : fn ∈ Core.Factory.toArray)
    {ceval md opTy args r} (hce : fn.concreteEval = some ceval) (h : ceval md opTy args = some r)
    (P : Lambda.LExpr CoreLParams.mono → Prop) (hc : ∀ m c, P (.const m c))
    (heq : ∀ m a b, P a → P b → P (.eq m a b))
    (hite : ∀ m c t e, P c → P t → P e → P (.ite m c t e))
    (hargs : ∀ a ∈ args, P a) : P r := by
  rcases (shape_of_mem hfn).1 ceval hce md opTy args r h with
    ⟨m, c, rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨m, key, d, es, -, -, rfl, -⟩
  · exact hc m c
  · exact hargs r (by simp)
  · exact AggregateLitEval.selectChain_ind P hc heq hite m key d es

/-! ### `ctorsIn` datatype values

The concrete evaluators of `Core.Factory` return literals holding no datatype value, the second
argument of a short-circuit connective, literals built from parts of their argument literals, or
the `selectChain` of a map literal argument: each keeps `ctorsIn` at every factory. -/

open Lambda in
/-- A `unaryOp` evaluator keeps `ctorsIn`, provided the literal builder of the output type
    builds `ctorsIn` literals (those of Core's primitive types hold no datatype value). -/
private theorem unaryOp_keepsCtorsIn {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {f : InV → OutV} {guard pre hI hO hp}
    (hmk : ∀ G md (v : OutV),
      (LambdaLeanType.mkConst (ty := outTy) CoreLParams md v).CtorsIn G := by
      intro G md v
      exact Lambda.LExpr.ctorsIn_const.2 (by simp [Lambda.LConst.ctorsIn])) :
    Lambda.LFunc.EvalKeepsCtorsIn (unaryOp n f guard pre hI hO hp).func := by
  intro G ceval hce md opTy args r h _
  cases hce
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
        exact hmk G md _
      · cases h
    · cases h
  · cases h

open Lambda in
/-- A `binaryOp` evaluator keeps `ctorsIn`, provided the literal builder of the output type
    builds `ctorsIn` literals. -/
private theorem binaryOp_keepsCtorsIn {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV → InV → OutV} {guard pre hI hO hp}
    (hmk : ∀ G md (v : OutV),
      (LambdaLeanType.mkConst (ty := outTy) CoreLParams md v).CtorsIn G := by
      intro G md v
      exact Lambda.LExpr.ctorsIn_const.2 (by simp [Lambda.LConst.ctorsIn])) :
    Lambda.LFunc.EvalKeepsCtorsIn (binaryOp n g guard pre hI hO hp).func := by
  intro G ceval hce md opTy args r h _
  cases hce
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
        exact hmk G md _
      · cases h
    · cases h
  · cases h

open Lambda in
/-- A `heteroBinaryOp` evaluator keeps `ctorsIn`, provided the literal builder of the output
    type builds `ctorsIn` literals. -/
private theorem heteroBinaryOp_keepsCtorsIn {inTy1 inTy2 outTy : LMonoTy} {InV1 InV2 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → OutV} {guard pre hI1 hI2 hO hp}
    (hmk : ∀ G md (v : OutV),
      (LambdaLeanType.mkConst (ty := outTy) CoreLParams md v).CtorsIn G := by
      intro G md v
      exact Lambda.LExpr.ctorsIn_const.2 (by simp [Lambda.LConst.ctorsIn])) :
    Lambda.LFunc.EvalKeepsCtorsIn (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func := by
  intro G ceval hce md opTy args r h _
  cases hce
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
        exact hmk G md _
      · cases h
    · cases h
  · cases h

open Lambda in
/-- A `ternaryOp` evaluator keeps `ctorsIn`, provided the literal builder of the output type
    builds `ctorsIn` literals. -/
private theorem ternaryOp_keepsCtorsIn {inTy1 inTy2 inTy3 outTy : LMonoTy}
    {InV1 InV2 InV3 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType inTy3 InV3] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → InV3 → OutV} {hI1 hI2 hI3 hO nm hnm}
    (hmk : ∀ G md (v : OutV),
      (LambdaLeanType.mkConst (ty := outTy) CoreLParams md v).CtorsIn G := by
      intro G md v
      exact Lambda.LExpr.ctorsIn_const.2 (by simp [Lambda.LConst.ctorsIn])) :
    Lambda.LFunc.EvalKeepsCtorsIn (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func := by
  intro G ceval hce md opTy args r h _
  cases hce
  simp only at h
  split at h
  · split at h
    · cases h
      exact hmk G md _
    · cases h
  · cases h

open Lambda in
/-- A `shortCircuitOp` evaluator keeps `ctorsIn`: it returns a Boolean literal or its second
    argument. -/
private theorem shortCircuitOp_keepsCtorsIn {n : CoreLParams.Identifier} {absorb decided : Bool} :
    Lambda.LFunc.EvalKeepsCtorsIn (shortCircuitOp n absorb decided).func := by
  intro G ceval hce md opTy args r h hargs
  cases hce
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
        exact LExpr.ctorsIn_const.2 (by simp [LConst.ctorsIn])
      · cases h
        exact hargs _ (by simp)
    · cases h
  · cases h

open Lambda in
/-- A `polyLitOp` evaluator keeps `ctorsIn` when its literal evaluator does
    (`AggregateLitEval.KeepsCtorsIn`): it returns the literal that evaluator builds from the
    argument literals. -/
private theorem polyLitOp_keepsCtorsIn {n : CoreLParams.Identifier}
    {ta inputs output ev axs pre atr hat}
    {h1 h2 h3 h4 h5 h6} (hev : AggregateLitEval.KeepsCtorsIn ev) :
    Lambda.LFunc.EvalKeepsCtorsIn
      (polyLitOp n ta inputs output ev axs pre atr hat h1 h2 h3 h4 h5 h6).func := by
  intro G ceval hce md opTy args r h hargs
  cases hce
  simp only at h
  split at h
  · obtain ⟨c, hc, hres⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, hev'⟩ := Option.bind_eq_some_iff.mp hc
    split at hres
    · cases hres
      exact LExpr.ctorsIn_const.2
        (hev G _ _ _ hev' (AggregateLitEval.constArgs?_ctorsIn hcs hargs))
    · cases hres
  · cases h

open Lambda in
/-- The evaluator of `select` keeps `ctorsIn`: it returns the literal `mapSelect` builds or
    the `selectChain` of its map literal argument. -/
private theorem mapSelect_keepsCtorsIn : Lambda.LFunc.EvalKeepsCtorsIn mapSelectFunc.func := by
  intro G ceval hce md opTy args r h hargs
  cases hce
  simp only [mapSelectEval] at h
  cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
  | some r' =>
    rw [hr] at h
    cases h
    have hlit : Lambda.LFunc.EvalKeepsCtorsIn mapSelectLitFunc.func := by
      unfold mapSelectLitFunc
      exact polyLitOp_keepsCtorsIn AggregateLitEval.mapSelect_keepsCtorsIn
    exact hlit G _ rfl md opTy args _ hr hargs
  | none =>
    rw [hr] at h
    simp only [Option.orElse] at h
    exact AggregateLitEval.selectChainEval_ctorsIn h hargs

/-- Every function of `Core.Factory`'s underlying array keeps `ctorsIn`
    (`LFunc.EvalKeepsCtorsIn`). -/
private theorem all_keepsCtorsIn :
    ∀ wf ∈ Core.WFFactoryArray.toList, Lambda.LFunc.EvalKeepsCtorsIn wf.func := by
  unfold Core.WFFactoryArray
  simp only [Array.toList_appendList, List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
    exact List.forall_mem_nil _
  all_goals
    first
    | (intro _ _ hce; cases hce; done)
    | exact unaryOp_keepsCtorsIn
    | exact binaryOp_keepsCtorsIn
    | exact heteroBinaryOp_keepsCtorsIn
    | exact ternaryOp_keepsCtorsIn
    | exact shortCircuitOp_keepsCtorsIn
    | exact mapSelect_keepsCtorsIn
    | exact polyLitOp_keepsCtorsIn (by
        first
        | exact AggregateLitEval.mapConst_keepsCtorsIn
        | exact AggregateLitEval.mapUpdate_keepsCtorsIn
        | exact AggregateLitEval.seqEmpty_keepsCtorsIn
        | exact AggregateLitEval.seqLength_keepsCtorsIn
        | exact AggregateLitEval.seqAppend_keepsCtorsIn
        | exact AggregateLitEval.seqSelect_keepsCtorsIn
        | exact AggregateLitEval.seqBuild_keepsCtorsIn
        | exact AggregateLitEval.seqUpdate_keepsCtorsIn
        | exact AggregateLitEval.seqContains_keepsCtorsIn
        | exact AggregateLitEval.seqTake_keepsCtorsIn
        | exact AggregateLitEval.seqDrop_keepsCtorsIn)
    | exact unaryOp_keepsCtorsIn (inTy := .bitvec _) (outTy := .int) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)
    | exact unaryOp_keepsCtorsIn (inTy := .int) (outTy := .bitvec _) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)

/-- Every function of `Core.Factory` keeps `ctorsIn` (`LFunc.EvalKeepsCtorsIn`). -/
private theorem keepsCtorsIn_of_mem {fn : Lambda.LFunc CoreLParams}
    (h : fn ∈ Core.Factory.toArray) :
    Lambda.LFunc.EvalKeepsCtorsIn fn := by
  obtain ⟨wf, hwf, rfl⟩ :=
    Array.mem_map.mp (Lambda.Factory.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) h)
  exact all_keepsCtorsIn wf (Array.mem_def.mp hwf)

/-- **The concrete evaluators of `Core.Factory` keep datatype values naming constructors of any
    factory** (`LFunc.EvalKeepsCtorsIn`). -/
theorem Factory_evalKeepsCtorsIn : ∀ f ∈ Core.Factory.toArray, f.EvalKeepsCtorsIn :=
  fun _ h => keepsCtorsIn_of_mem h

/-- A function a factory names belongs to the factory's underlying array. -/
private theorem getElem_mem_toArray {F : Lambda.Factory CoreLParams} {f : String} (hf : f ∈ F) :
    F[f] ∈ F.toArray := by
  change Lambda.Factory.get F f hf ∈ F.toArray
  simp only [Lambda.Factory.get]
  exact Array.getElem_mem _

/-- Substituting the free variables of `e` simultaneously keeps free-variable annotations when
    the substitution binds every free variable of `e` to an expression annotated by `tyMap`. -/
private theorem fvars_annotated_by_go {tyMap : Map CoreIdent Lambda.LMonoTy}
    {sm : Map CoreIdent Expression.Expr}
    (hsm : ∀ k v, Map.find? sm k = some v → Lambda.fvars_annotated_by tyMap v) :
    ∀ (e : Expression.Expr) (d : Nat),
      (∀ x ∈ Lambda.LExpr.LExpr.getVars e, Map.find? sm x ≠ none) →
      Lambda.fvars_annotated_by tyMap (Lambda.LExpr.substFvarsLifting.go sm e d) := by
  intro e
  induction e with
  | fvar m x ty =>
    intro d h
    simp only [Lambda.LExpr.substFvarsLifting.go]
    split
    · next v hv => exact Lambda.fvars_annotated_by_replaceMetadata1 m (Lambda.fvars_annotated_by_liftBVars (hsm _ _ hv))
    · next hn => exact absurd hn (h x (by simp [Lambda.LExpr.LExpr.getVars]))
  | const | op | bvar => intro _ _; trivial
  | abs _ _ _ _ ih => exact fun d h => ih (d + 1) h
  | app _ _ _ ih1 ih2 =>
    intro d h
    exact ⟨ih1 d fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx]),
      ih2 d fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx])⟩
  | ite _ _ _ _ ih1 ih2 ih3 =>
    intro d h
    exact ⟨ih1 d fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx]),
      ih2 d fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx]),
      ih3 d fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx])⟩
  | eq _ _ _ ih1 ih2 =>
    intro d h
    exact ⟨ih1 d fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx]),
      ih2 d fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx])⟩
  | quant _ _ _ _ _ _ ih1 ih2 =>
    intro d h
    exact ⟨ih1 (d + 1) fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx]),
      ih2 (d + 1) fun x hx => h x (by simp [Lambda.LExpr.LExpr.getVars, hx])⟩

/-- Substituting with the empty map leaves an expression unchanged. -/
private theorem go_nil (e : Expression.Expr) (d : Nat) :
    Lambda.LExpr.substFvarsLifting.go [] e d = e := by
  induction e generalizing d <;> simp_all [Lambda.LExpr.substFvarsLifting.go, Map.find?]

/-- In a well-formed factory, inlining a function body keeps free-variable annotations at every
    type map: the body's free variables are its parameters, which inlining replaces by the
    arguments. -/
private theorem bodyInlineAnnotated_of_wf {F : Lambda.Factory CoreLParams}
    (hWF : Lambda.FactoryWF F) (tyMap : Map CoreIdent Lambda.LMonoTy) :
    Lambda.Factory.BodyInlineAnnotated F tyMap := by
  intro f hf body S args hb hlen hargs
  have hsm : ∀ k v, Map.find? (F[f].inputs.keys.zip args) k = some v →
      Lambda.fvars_annotated_by tyMap v :=
    fun _ v hv => hargs v (List.of_mem_zip (Map.find?_mem _ _ _ hv)).2
  have hfound : ∀ x ∈ Lambda.LExpr.LExpr.getVars (body.applyTypeSubst S),
      Map.find? (F[f].inputs.keys.zip args) x ≠ none := by
    intro x hx
    rw [Lambda.getVars_applyTypeSubst] at hx
    have hk := Lambda.lfunc_body_getVars_subset_keys (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl)
      _ (hWF.lfuncs_wf _ (getElem_mem_toArray hf)) body hb x hx
    apply Map_find?_ne_none_of_mem_keys
    have hle : F[f].inputs.keys.length ≤ args.length := by
      rw [hlen, ListMap.keys_eq_map_fst]
      exact Nat.le_of_eq (List.length_map _)
    rw [Map.keys_eq_map_fst (F[f].inputs.keys.zip args), List.map_fst_zip hle]
    exact hk
  unfold Lambda.LExpr.substFvarsLifting
  split
  · rename_i hne
    rw [← go_nil (body.applyTypeSubst S) 0]
    have he : F[f].inputs.keys.zip args = [] := by
      cases h : F[f].inputs.keys.zip args
      · rfl
      · simp [h, Map.isEmpty] at hne
    rw [he] at hfound
    exact fvars_annotated_by_go (fun _ _ h => by simp [Map.find?] at h) _ 0 hfound
  · exact fvars_annotated_by_go hsm _ 0 hfound

/-- The conditions on a function `fn` of a program factory `F` that is not a function of
    `Core.Factory` (a user function): it has no concrete evaluator and is not a constructor, and
    its body, if any, is well typed at the declared output type, annotates its parameters with
    their declared types, and satisfies `OpsConsistent` (its operators are annotated with
    instances of their types in `F`) at every type substitution inlining computes for a call. -/
def UserFuncWF (F : Lambda.Factory CoreLParams) (fn : Lambda.LFunc CoreLParams) : Prop :=
  fn.concreteEval = none ∧ fn.isConstr = false ∧
    ∀ body, fn.body = some body →
      Lambda.LExpr.HasTypeA [] body fn.output ∧ Lambda.fvars_annotated_by fn.inputs body ∧
      ∀ callee args S, fn.computeTypeSubst callee args = some S →
        Lambda.OpsConsistent F (body.applyTypeSubst S)

open FactoryInterpModel in
/-- A well-formed factory each of whose functions is a function of `Core.Factory` or a user
    function meeting `UserFuncWF` meets the conditions of `Lambda.eval_denote_soundAt`: it is well
    formed with the empty type factory, its bodies are well typed and `OpsConsistent` and stay
    annotated once inlined, and its concrete evaluators, all of `Core.Factory`, return well-typed
    results on well-typed arguments, literals or one of their arguments. -/
theorem programFactory_evalSoundWF (F : Lambda.Factory CoreLParams) (hWF : Lambda.FactoryWF F)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn) :
    Lambda.Factory.EvalSoundWF F := by
  have hc : ∀ f (hf : f ∈ F), F[f] ∈ Core.Factory.toArray ∨ UserFuncWF F (F[f]) := fun f hf =>
    hfns _ (getElem_mem_toArray hf)
  refine ⟨⟨#[], hWF, fun fn hfn hct => ?_, ⟨by simp [Lambda.TypeFactory.allDatatypes]⟩⟩,
    fun tyMap => ⟨fun f hf body hb => ?_, fun f hf _ hce _ _ _ S h hargs => ?_,
      fun f hf body callee args S hb hS => ?_, fun f hf _ _ _ _ _ hce h => ?_,
      bodyInlineAnnotated_of_wf hWF tyMap, fun f hf _ _ _ _ _ hce h => ?_⟩⟩
  · exact ((hfns fn hfn).elim (fun h => Bool.false_ne_true ((all_not_constr fn h).symm.trans hct))
      fun h => Bool.false_ne_true (h.2.1.symm.trans hct)).elim
  · exact (hc f hf).elim (fun h => nomatch (all_bodies_none _ h).symm.trans hb)
      fun h => ⟨(h.2.2 body hb).1, (h.2.2 body hb).2.1⟩
  · exact (hc f hf).elim (fun h' => evalWt_of_mem h' hce S h hargs)
      fun h' => nomatch h'.1.symm.trans hce
  · exact (hc f hf).elim (fun h => nomatch (all_bodies_none _ h).symm.trans hb)
      fun h => (h.2.2 body hb).2.2 callee args S hS
  · refine fun hargs => (hc f hf).elim (fun h' => ?_) fun h' => nomatch h'.1.symm.trans hce
    refine evalPres_of_mem h' hce h.symm (fun e => e.CtorsIn F → Lambda.OpsConsistent F e)
      (fun _ _ hg => Lambda.OpsConsistent.const (Lambda.LExpr.ctorsIn_const.1 hg))
      (fun _ _ _ ha hb hg => ?_) (fun _ _ _ _ hc ht he hg => ?_) (fun a ha _ => hargs a ha)
      (keepsCtorsIn_of_mem h' F _ hce _ _ _ _ h.symm fun a ha => (hargs a ha).ctorsIn)
    · obtain ⟨hga, hgb⟩ := Lambda.LExpr.ctorsIn_eq.1 hg
      exact ⟨ha hga, hb hgb⟩
    · obtain ⟨hgc, hgt, hge⟩ := Lambda.LExpr.ctorsIn_ite.1 hg
      exact ⟨hc hgc, ht hgt, he hge⟩
  · exact (hc f hf).elim (fun h' => evalPres_of_mem h' hce h.symm _ (fun _ _ => trivial)
      (fun _ _ _ ha hb => ⟨ha, hb⟩) (fun _ _ _ _ hc ht he => ⟨hc, ht, he⟩))
      fun h' => nomatch h'.1.symm.trans hce

/-- The short-circuit evaluators of a factory each of whose functions is a function of
    `Core.Factory` or a user function meeting `UserFuncWF` commute with re-annotating the free
    variables of their unevaluated arguments: they are those of `Core.Factory` (`Bool.And`,
    `Bool.Or`, `Bool.Implies`). -/
theorem programFactory_shortCircuitAnnotates (F : Lambda.Factory CoreLParams)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn) :
    Lambda.Factory.ShortCircuitAnnotates F :=
  fun lf hlf hsc ceval hce => (hfns lf hlf).elim (fun h => (shape_of_mem h).2 hsc ceval hce)
    fun h => nomatch h.1.symm.trans hce

/-- `Core.Factory` meets the conditions of `Lambda.eval_denote_soundAt`: it is well formed with
    the empty type factory, no function has a body, and its concrete evaluators return well-typed
    results on well-typed arguments, literals or one of their arguments. -/
theorem factory_evalSoundWF : Lambda.Factory.EvalSoundWF Core.Factory :=
  programFactory_evalSoundWF _ Core.WFFactory.toFactory_wf fun _ h => .inl h

/-- The short-circuit evaluators of `Core.Factory` (`Bool.And`, `Bool.Or`, `Bool.Implies`)
    commute with re-annotating the free variables of their unevaluated arguments. -/
theorem factory_shortCircuitAnnotates : Lambda.Factory.ShortCircuitAnnotates Core.Factory :=
  programFactory_shortCircuitAnnotates _ fun _ h => .inl h

/-- A program factory brings in only its own operators (`Lambda.Factory.OpsClosed`) when each of
    its functions is a function of `Core.Factory` or a user function meeting `UserFuncWF` whose
    body mentions only functions of the factory: `Core.Factory`'s functions have no body, and
    their concrete evaluators return a constant or one of their arguments. -/
theorem programFactory_opsClosed (F : Lambda.Factory CoreLParams)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn)
    (hbody : ∀ fn ∈ F.toArray, ∀ body, fn.body = some body →
      body.OpsIn (fun o => o.name ∈ F)) :
    Lambda.Factory.OpsClosed F := by
  refine ⟨hbody, fun fn hfn ceval hce md opTy args r hr => ?_⟩
  rcases hfns fn hfn with h | h
  · rcases (shape_of_mem h).1 ceval hce md opTy args r hr with
      ⟨m, c, rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨m, key, d, es, -, -, rfl, -⟩
    · exact Lambda.LExpr.OpsIn.const
    · exact fun o ho => .inr ⟨r, by simp, ho⟩
    · exact fun o ho => absurd ho (by simp [AggregateLitEval.selectChain_getOps])
  · exact nomatch h.1.symm.trans hce

/-- `Core.Factory` brings in only its own operators: its functions have no body, and their
    concrete evaluators return a constant or one of their arguments. -/
theorem factory_opsClosed : Lambda.Factory.OpsClosed Core.Factory :=
  programFactory_opsClosed _ (fun _ h => .inl h)
    fun fn h _ hb => nomatch (FactoryInterpModel.all_bodies_none fn h).symm.trans hb

end -- public section

end Core
