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
public import Strata.DL.Lambda.LExprEvalDenote
import all Strata.DL.Lambda.LExprEvalDenote
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.LExpr
import Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.FactoryInterp
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Factory
import Strata.Util.ListMapProps
import Strata.DL.Lambda.LExprProps
public import Strata.DL.Lambda.Denote.EvalParametric
import Strata.DL.Lambda.DatatypeFactoryParametric

/-! # Program factories meet the conditions of evaluator soundness

A well-formed factory each of whose functions is a function of `Core.Factory` or a user function
meeting `UserFuncWF` (no concrete evaluator, not a constructor, a body that is well typed at its
signature, annotates its parameters with their declared types, and is `OpsConsistent` at the type
substitutions inlining uses) satisfies the conditions under which `LExpr.eval` preserves
denotation (`Lambda.FactoryG.EvalSoundWF`), and its short-circuit evaluators commute with
re-annotating free variables (`Lambda.FactoryG.ShortCircuitAnnotates`). `Core.Factory` is such a
factory. When the user functions' bodies call only functions of the factory, the factory also
brings in only its own operators (`Lambda.FactoryG.OpsClosed`), since `Core.Factory`'s concrete
evaluators return a constant or one of their arguments. Its evaluators do not read the
annotations of free variables (`Lambda.FactoryG.EvalAnnotates`), since they read their arguments
only through constants and literals. Its evaluators read only literals, or a
literal first operand of a short-circuit connective, so they are parametric in every name
(`Lambda.FactoryG.EvalParametric`). The first two conditions also hold when the factory has, in
addition, the constructor functions of a well-formed type factory, which have no body and no
concrete evaluator.

Key definitions: `Core.UserFuncWF`. Key theorems: `Core.programFactory_evalSoundWF`,
`Core.programFactory_shortCircuitAnnotates`, `Core.programFactory_evalSoundWF_constrs`,
`Core.programFactory_shortCircuitAnnotates_of_none`, `Core.programFactory_opsClosed`,
`Core.factory_evalSoundWF`, `Core.factory_shortCircuitAnnotates`, `Core.factory_opsClosed`,
`Core.Factory_evalKeepsCtorsIn`, `Core.programFactory_evalAnnotates`, `Core.factory_evalAnnotates`,
`Core.ConnNames`, `Core.connNames_coreFactory`,
`Core.factory_evalParametric`, `Core.programFactory_evalParametric`.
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
    ∀ md opTy (a : Core.CoreExpr) rest A,
      ceval md opTy (a :: rest.map (Lambda.LExpr.annotateFvars A)) =
        (ceval md opTy (a :: rest)).map (Lambda.LExpr.annotateFvars A)

open Lambda in
/-- **A factory function's concrete evaluator is parametric** in every name: each successful
    evaluation on locally closed arguments is an instance, by substituting locally closed
    expressions for fresh annotated free variables, of one on arguments with no operator. -/
private def PShape (fn : Lambda.LFunc CoreLParams) : Prop :=
  ∀ ceval, fn.concreteEval = some ceval → ∀ md opTy args r, ceval md opTy args = some r →
    (∀ a ∈ args, LExpr.lcAt 0 a = true) →
    ∃ (look : CoreLParams.Identifier → Option (LExprM CoreLParams))
      (args₀ : List (LExprM CoreLParams)) (r₀ : LExprM CoreLParams),
      ceval md opTy args₀ = some r₀ ∧ args = args₀.map (·.substFvarsBy look) ∧
      r = r₀.substFvarsBy look ∧
      ∀ e ∈ r₀ :: args₀, e.opAnnots = [] ∧ ∀ x tyo q, (x, tyo) ∈ e.freeVars → look x = some q →
        LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo

open Lambda in
/-- The literal decoder of a type reads only literals. -/
private class CevalConst (ty : LMonoTy) (V : Type) [LambdaLeanType ty V] : Prop where
  const : ∀ (e : LExprM CoreLParams) (v : V),
    LambdaLeanType.cevalTy (ty := ty) CoreLParams e = some v → ∃ m c, e = .const m c

open Lambda in
private instance : CevalConst .int Int :=
  ⟨by intro e v h; cases e <;> simp_all [LambdaLeanType.cevalTy, LExpr.denoteInt]⟩
open Lambda in
private instance : CevalConst .bool Bool :=
  ⟨by intro e v h; cases e <;> simp_all [LambdaLeanType.cevalTy, LExpr.denoteBool]⟩
open Lambda in
private instance : CevalConst .string Strata.SmtStr :=
  ⟨by intro e v h; cases e <;> simp_all [LambdaLeanType.cevalTy, LExpr.denoteString]⟩
open Lambda in
private instance (n : Nat) : CevalConst (.bitvec n) (BitVec n) :=
  ⟨by intro e v h; cases e <;> simp_all [LambdaLeanType.cevalTy, LExpr.denoteBitVec]⟩
open Lambda in
private instance (c : Strata.Str.Carrier) (ty : LMonoTy) :
    @CevalConst ty (Strata.Str.StrOf c) (strOfLeanType c ty) :=
  @CevalConst.mk ty _ (strOfLeanType c ty)
    (by intro e v h; cases e <;> simp_all [LambdaLeanType.cevalTy, LExpr.denoteStrOf])

open Lambda in
/-- Arguments that `constArgs?` reads are literals. -/
private theorem constArgs_const : ∀ {args : List (LExprM CoreLParams)} {cs},
    LExpr.constArgs? args = some cs → ∀ a ∈ args, ∃ m c, a = (.const m c : LExprM CoreLParams)
  | [], _, _, _, ha => by cases ha
  | .const m c :: rest, cs, h, a, ha => by
    simp only [LExpr.constArgs?, Option.map_eq_some_iff] at h
    obtain ⟨cs', hcs', -⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨m, c, rfl⟩
    · exact constArgs_const hcs' a ha
  | .op .. :: _, _, h, _, _ | .bvar .. :: _, _, h, _, _ | .read .. :: _, _, h, _, _
  | .abs .. :: _, _, h, _, _ | .quant .. :: _, _, h, _, _ | .app .. :: _, _, h, _, _
  | .ite .. :: _, _, h, _, _ | .eq .. :: _, _, h, _, _ => by cases h

open Lambda in
/-- An evaluation on literals that returns an expression with no operator and no free variable is
    its own instance. -/
private theorem pshape_closed {ceval : ConcreteEval CoreLParams} {md opTy args r}
    (h : ceval md opTy args = some r)
    (hargs : ∀ a ∈ args, ∃ m c, a = (.const m c : LExprM CoreLParams))
    (hr : r.opAnnots = [] ∧ r.freeVars = []) :
    ∃ (look : CoreLParams.Identifier → Option (LExprM CoreLParams))
      (args₀ : List (LExprM CoreLParams)) (r₀ : LExprM CoreLParams),
      ceval md opTy args₀ = some r₀ ∧ args = args₀.map (·.substFvarsBy look) ∧
      r = r₀.substFvarsBy look ∧
      ∀ e ∈ r₀ :: args₀, e.opAnnots = [] ∧ ∀ x tyo q, (x, tyo) ∈ e.freeVars → look x = some q →
        LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo := by
  refine ⟨fun _ => none, args, r, h,
    (List.map_congr_left (fun a _ => LExpr.substFvarsBy_none a)).trans (List.map_id' args) |>.symm,
    (LExpr.substFvarsBy_none r).symm, fun e he => ⟨?_, fun _ _ _ _ hq => by cases hq⟩⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact hr.1
  · obtain ⟨m, c, rfl⟩ := hargs e he; simp

open Lambda in
/-- A constant has no operator and no free variable. -/
private theorem closed_of_const {r : LExprM CoreLParams}
    (h : ∃ m c, r = (.const m c : LExprM CoreLParams)) : r.opAnnots = [] ∧ r.freeVars = [] := by
  obtain ⟨m, c, rfl⟩ := h; simp

open Lambda in
/-- **An evaluation on a literal and any second operand**, that returns the operand or a
    literal and fires whatever the operand, is an instance of one on the literal and a fresh
    free variable at the operand's type. -/
private theorem pshape_sc {ceval : ConcreteEval CoreLParams} {md opTy}
    {x y r : LExprM CoreLParams} (hx : ∃ m c, x = (.const m c : LExprM CoreLParams))
    (hy : LExpr.lcAt 0 y = true)
    (hr : (r = y ∧ ∀ y', ceval md opTy [x, y'] = some y') ∨
      ((∃ m c, r = (.const m c : LExprM CoreLParams)) ∧
        ∀ y', ceval md opTy [x, y'] = some r)) :
    ∃ (look : CoreLParams.Identifier → Option (LExprM CoreLParams))
      (args₀ : List (LExprM CoreLParams)) (r₀ : LExprM CoreLParams),
      ceval md opTy args₀ = some r₀ ∧ [x, y] = args₀.map (·.substFvarsBy look) ∧
      r = r₀.substFvarsBy look ∧
      ∀ e ∈ r₀ :: args₀, e.opAnnots = [] ∧ ∀ z tyo q, (z, tyo) ∈ e.freeVars → look z = some q →
        LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo := by
  obtain ⟨m, c, rfl⟩ := hx
  let y₀ : CoreLParams.Identifier := ⟨"y", ()⟩
  let v : LExprM CoreLParams := .read y.metadata y₀ (LExpr.typeCheck [] y)
  let look : CoreLParams.Identifier → Option (LExprM CoreLParams) :=
    fun z => if z = y₀ then some y else none
  have hv : v.substFvarsBy look = y := by
    simp only [v, look, LExpr.substFvarsBy_read_identifier, ↓reduceIte]
    exact LExpr.replaceMetadata1_self y
  have hfv : ∀ z tyo q, (z, tyo) ∈ v.freeVars → look z = some q →
      LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo := by
    intro z tyo q hz hq
    simp only [v, LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    simp only [look, ↓reduceIte, Option.some.injEq] at hq
    subst hq
    exact ⟨hy, fun Δ' => typeCheck_of_lcAt hy⟩
  have hc : ∀ z tyo q, (z, tyo) ∈ (LExpr.const m c : LExprM CoreLParams).freeVars →
      look z = some q → LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo := by
    intro z tyo q hz; simp at hz
  rcases hr with ⟨rfl, hall⟩ | ⟨⟨m', c', rfl⟩, hall⟩
  · refine ⟨look, [.const m c, v], v, hall v, by simp [hv], hv.symm, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by simp [v], hfv⟩
    · exact ⟨by simp, hc⟩
    · exact ⟨by simp [v], hfv⟩
  · refine ⟨look, [.const m c, v], .const m' c', hall v, by simp [hv], by simp, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by simp, fun z tyo q hz => by simp at hz⟩
    · exact ⟨by simp, hc⟩
    · exact ⟨by simp [v], hfv⟩

open Lambda in
/-- A `unaryOp` evaluator returns a constant of its output type, provided the literal builder
    of the output type builds constants of that type; it is not a short-circuit function; and it
    is parametric: each evaluation on literals is its own instance (`PShape`). -/
private theorem unaryOp_shape {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {f : InV → OutV} {guard pre hI hO hp}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩)
    [hcv : CevalConst inTy InV] :
    EvalShape (unaryOp n f guard pre hI hO hp).func ∧
      SCShape (unaryOp n f guard pre hI hO hp).func ∧
      PShape (unaryOp n f guard pre hI hO hp).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, (fun h => nomatch h),
    fun ceval hce md opTy args r h _ => ?_⟩
  · cases hce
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
  · refine pshape_closed h ?_ (closed_of_const ?_) <;> (cases hce; simp only at h; split at h)
    all_goals
      first
        | (rename_i x
           split at h
           · rename_i a ha
             split at h
             · cases h
               first
                 | (intro e he
                    simp only [List.mem_singleton] at he
                    subst he
                    exact CevalConst.const (ty := inTy) _ _ ha)
                 | (obtain ⟨m, c, h1, -⟩ := hmk md (f a); exact ⟨m, c, h1⟩)
             · cases h
           · cases h)
        | cases h

open Lambda in
/-- A `binaryOp` evaluator returns a constant of its output type, provided the literal builder
    of the output type builds constants of that type; it is not a short-circuit function; and it
    is parametric: each evaluation on literals is its own instance (`PShape`). -/
private theorem binaryOp_shape {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV → InV → OutV} {guard pre hI hO hp}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩)
    [hcv : CevalConst inTy InV] :
    EvalShape (binaryOp n g guard pre hI hO hp).func ∧
      SCShape (binaryOp n g guard pre hI hO hp).func ∧
      PShape (binaryOp n g guard pre hI hO hp).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, (fun h => nomatch h),
    fun ceval hce md opTy args r h _ => ?_⟩
  rotate_left
  · refine pshape_closed h ?_ (closed_of_const ?_) <;> (cases hce; simp only at h; split at h)
    all_goals
      first
        | (split at h
           · split at h
             · cases h
               first
                 | (intro e he
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl <;>
                      exact CevalConst.const (ty := inTy) _ _ (by assumption))
                 | (obtain ⟨m, c, h1, -⟩ := hmk md (g _ _); exact ⟨m, c, h1⟩)
             · cases h
           · cases h)
        | cases h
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
/-- A `heteroBinaryOp` evaluator returns a constant of its output type, provided the literal
    builder of the output type builds constants of that type; it is not a short-circuit function;
    and it is parametric: each evaluation on literals is its own instance (`PShape`). -/
private theorem heteroBinaryOp_shape {inTy1 inTy2 outTy : LMonoTy} {InV1 InV2 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → OutV} {guard pre hI1 hI2 hO hp}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩)
    [hcv1 : CevalConst inTy1 InV1]
    [hcv2 : CevalConst inTy2 InV2] :
    EvalShape (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func ∧
      SCShape (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func ∧
      PShape (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, (fun h => nomatch h),
    fun ceval hce md opTy args r h _ => ?_⟩
  rotate_left
  · refine pshape_closed h ?_ (closed_of_const ?_) <;> (cases hce; simp only at h; split at h)
    all_goals
      first
        | (split at h
           · split at h
             · cases h
               first
                 | (intro e he
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl
                    · exact CevalConst.const (ty := inTy1) (V := InV1) _ _ (by assumption)
                    · exact CevalConst.const (ty := inTy2) (V := InV2) _ _ (by assumption))
                 | (obtain ⟨m, c, h1, -⟩ := hmk md (g _ _); exact ⟨m, c, h1⟩)
             · cases h
           · cases h)
        | cases h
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
    of the output type builds constants of that type; it is not a short-circuit function; and it
    is parametric: each evaluation on literals is its own instance (`PShape`). -/
private theorem ternaryOp_shape {inTy1 inTy2 inTy3 outTy : LMonoTy} {InV1 InV2 InV3 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType inTy3 InV3] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → InV3 → OutV} {hI1 hI2 hI3 hO nm hnm}
    (hmk : ∀ md (v : OutV), ∃ m c, LambdaLeanType.mkConst (ty := outTy) CoreLParams md v =
      .const m c ∧ c.wt = true ∧ c.ty = outTy := by intro md v; exact ⟨_, _, rfl, rfl, rfl⟩)
    [hcv1 : CevalConst inTy1 InV1]
    [hcv2 : CevalConst inTy2 InV2]
    [hcv3 : CevalConst inTy3 InV3] :
    EvalShape (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func ∧
      SCShape (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func ∧
      PShape (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, (fun h => nomatch h),
    fun ceval hce md opTy args r h _ => ?_⟩
  rotate_left
  · refine pshape_closed h ?_ (closed_of_const ?_) <;> (cases hce; simp only at h; split at h)
    all_goals
      first
        | (split at h
           · cases h
             first
               | (intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl
                  · exact CevalConst.const (ty := inTy1) (V := InV1) _ _ (by assumption)
                  · exact CevalConst.const (ty := inTy2) (V := InV2) _ _ (by assumption)
                  · exact CevalConst.const (ty := inTy3) (V := InV3) _ _ (by assumption))
               | (obtain ⟨m, c, h1, -⟩ := hmk md _; exact ⟨m, c, h1⟩)
           · cases h)
        | cases h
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
/-- A `shortCircuitOp` evaluator returns a Boolean constant or its second argument, commutes
    with re-annotating the free variables of the arguments after the first, and is parametric:
    each evaluation is an instance of one on the literal and a fresh variable. -/
private theorem shortCircuitOp_shape {n : CoreLParams.Identifier} {absorb decided : Bool} :
    EvalShape (shortCircuitOp n absorb decided).func ∧
      SCShape (shortCircuitOp n absorb decided).func ∧
      PShape (shortCircuitOp n absorb decided).func := by
  refine ⟨fun ceval hce md opTy args r h => ?_, (fun _ ceval hce md opTy a rest A => ?_),
    fun ceval hce md opTy args r h hlc => ?_⟩
  rotate_left 2
  · obtain ⟨x, y, rfl, hx, hr⟩ : ∃ x y, args = [x, y] ∧
        (∃ m c, x = (.const m c : LExprM CoreLParams)) ∧
        ((r = y ∧ ∀ y', ceval md opTy [x, y'] = some y') ∨
          ((∃ m c, r = (.const m c : LExprM CoreLParams)) ∧
            ∀ y', ceval md opTy [x, y'] = some r)) := by
      cases hce
      simp only at h
      split at h
      · rename_i x y
        split at h
        · rename_i a ha
          have hx : ∃ m c, x = (.const m c : LExprM CoreLParams) := by
            cases x <;> simp_all [LambdaLeanType.cevalTy, LExpr.denoteBool]
          refine ⟨x, y, rfl, hx, ?_⟩
          split at h
          · rename_i hab
            cases h
            exact .inr ⟨⟨_, _, rfl⟩, fun y' => by simp only [ha, hab, ↓reduceIte]⟩
          · rename_i hab
            cases h
            exact .inl ⟨rfl, fun y' => by simp only [ha, hab, Bool.false_eq_true, ↓reduceIte]⟩
        · cases h
      · cases h
    exact pshape_sc hx (hlc y (by simp)) hr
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
      split <;> (try split) <;> first | rfl | simp [LambdaLeanType.mkConst, Lambda.LExpr.boolConst]
    · rfl

open Lambda in
/-- A `polyLitOp` evaluator returns a well-typed constant of the result type of the operator's
    type annotation; it is not a short-circuit function; and it is parametric: each evaluation on
    literals is its own instance (`PShape`). -/
private theorem polyLitOp_shape {n : CoreLParams.Identifier}
    {ta inputs output ev axs pre atr hat}
    {h1 h2 h3 h4 h5 h6} :
    EvalShape (polyLitOp n ta inputs output ev axs pre atr hat h1 h2 h3 h4 h5 h6).func ∧
      SCShape (polyLitOp n ta inputs output ev axs pre atr hat h1 h2 h3 h4 h5 h6).func ∧
      PShape (polyLitOp n ta inputs output ev axs pre atr hat h1 h2 h3 h4 h5 h6).func := by
  refine ⟨fun ceval hce md opTy args r h => .inl ?_, (fun h => by
    simp [polyLitOp, hat] at h),
    fun ceval hce md opTy args r h _ => ?_⟩
  rotate_left
  · refine pshape_closed h ?_ (closed_of_const ?_) <;> (cases hce; simp only at h; split at h)
    all_goals
      first
        | (obtain ⟨c₀, hc₀, hres⟩ := Option.bind_eq_some_iff.mp h
           obtain ⟨cs, hcs, -⟩ := Option.bind_eq_some_iff.mp hc₀
           split at hres
           · simp only [Option.some.injEq] at hres
             first
               | exact constArgs_const hcs
               | exact ⟨md, _, hres.symm⟩
           · cases hres)
        | cases h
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

open Lambda in
/-- The `ite` chain of a map literal has no operator and no free variable. -/
private theorem selectChain_closed (md : CoreExprMetadata) (key d : LConst) :
    ∀ es, (AggregateLitEval.selectChain md key d es).opAnnots = [] ∧
      (AggregateLitEval.selectChain md key d es).freeVars = []
  | [] => by simp [AggregateLitEval.selectChain]
  | (k, v) :: rest => by
    simp only [AggregateLitEval.selectChain]
    split
    · simp
    · obtain ⟨h1, h2⟩ := selectChain_closed md key d rest
      simp [h1, h2]

open Lambda in
/-- **The evaluator of `select` is parametric**: on a literal key it is the literal evaluator's
    instance, and its `ite` chain over a map literal reads only constants. -/
private theorem mapSelect_pshape : PShape mapSelectFunc.func := by
  intro ceval hce md opTy args r h hlc
  cases hce
  simp only [mapSelectEval] at h
  cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
  | some r' =>
    rw [hr] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    have hP : PShape mapSelectLitFunc.func := by unfold mapSelectLitFunc; exact polyLitOp_shape.2.2
    have hce' : mapSelectLitFunc.func.concreteEval =
        some (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) := by
      unfold mapSelectLitFunc; rfl
    obtain ⟨look, args₀, r₀, h₀, ha, hrr, hok⟩ := hP _ hce' md opTy args r' hr hlc
    refine ⟨look, args₀, r₀, ?_, ha, hrr, hok⟩
    show ((mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args₀).orElse _ = _
    rw [h₀]; rfl
  | none =>
    rw [hr] at h
    simp only [Option.orElse] at h
    obtain ⟨k, v, d, es, key, hc, -, -, -, -, -, rfl⟩ := AggregateLitEval.selectChainEval_some h
    refine pshape_closed (ceval := mapSelectEval) ?_ (constArgs_const hc) (selectChain_closed _ _ _ _)
    simp only [mapSelectEval, hr, Option.orElse]
    exact h

/-- Every function of `Core.Factory`'s underlying array has an evaluator of the shape
    `EvalShape`, one that commutes with re-annotation if it is a short-circuit function, and one
    that is parametric (`PShape`). -/
private theorem all_shape :
    ∀ wf ∈ Core.WFFactoryArray.toList, EvalShape wf.func ∧ SCShape wf.func ∧ PShape wf.func := by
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
    | exact ⟨mapSelect_shape.1, mapSelect_shape.2, mapSelect_pshape⟩
    | exact unaryOp_shape (inTy := .bitvec _) (outTy := .int) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)
    | exact unaryOp_shape (inTy := .int) (outTy := .bitvec _) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)
    | (refine ⟨fun _ hce => ?_, fun _ _ hce => ?_, fun _ hce => ?_⟩ <;> (cases hce; done))

/-- Every function of `Core.Factory` has an evaluator of the shape `EvalShape`, one that commutes
    with re-annotation if it is a short-circuit function, and one that is parametric
    (`PShape`). -/
private theorem shape_of_mem {fn : Lambda.LFunc CoreLParams} (h : fn ∈ Core.Factory.toArray) :
    EvalShape fn ∧ SCShape fn ∧ PShape fn := by
  obtain ⟨wf, hwf, rfl⟩ :=
    Array.mem_map.mp (Lambda.FactoryG.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) h)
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
  · simp only [Lambda.LFuncG.instTy, Option.map_some, Option.some.injEq] at hc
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
  · simp only [Lambda.LFuncG.instTy, Option.map_some, Option.some.injEq] at hc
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
    (P : Lambda.LExprM CoreLParams → Prop) (hc : ∀ m c, P (.const m c))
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
    Lambda.LFuncG.EvalKeepsCtorsIn (unaryOp n f guard pre hI hO hp).func := by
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
    Lambda.LFuncG.EvalKeepsCtorsIn (binaryOp n g guard pre hI hO hp).func := by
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
    Lambda.LFuncG.EvalKeepsCtorsIn (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func := by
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
    Lambda.LFuncG.EvalKeepsCtorsIn (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func := by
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
    Lambda.LFuncG.EvalKeepsCtorsIn (shortCircuitOp n absorb decided).func := by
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
    Lambda.LFuncG.EvalKeepsCtorsIn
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
private theorem mapSelect_keepsCtorsIn : Lambda.LFuncG.EvalKeepsCtorsIn mapSelectFunc.func := by
  intro G ceval hce md opTy args r h hargs
  cases hce
  simp only [mapSelectEval] at h
  cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
  | some r' =>
    rw [hr] at h
    cases h
    have hlit : Lambda.LFuncG.EvalKeepsCtorsIn mapSelectLitFunc.func := by
      unfold mapSelectLitFunc
      exact polyLitOp_keepsCtorsIn AggregateLitEval.mapSelect_keepsCtorsIn
    exact hlit G _ rfl md opTy args _ hr hargs
  | none =>
    rw [hr] at h
    simp only [Option.orElse] at h
    exact AggregateLitEval.selectChainEval_ctorsIn h hargs

/-- Every function of `Core.Factory`'s underlying array keeps `ctorsIn`
    (`LFuncG.EvalKeepsCtorsIn`). -/
private theorem all_keepsCtorsIn :
    ∀ wf ∈ Core.WFFactoryArray.toList, Lambda.LFuncG.EvalKeepsCtorsIn wf.func := by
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

/-- Every function of `Core.Factory` keeps `ctorsIn` (`LFuncG.EvalKeepsCtorsIn`). -/
private theorem keepsCtorsIn_of_mem {fn : Lambda.LFunc CoreLParams}
    (h : fn ∈ Core.Factory.toArray) :
    Lambda.LFuncG.EvalKeepsCtorsIn fn := by
  obtain ⟨wf, hwf, rfl⟩ :=
    Array.mem_map.mp (Lambda.FactoryG.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) h)
  exact all_keepsCtorsIn wf (Array.mem_def.mp hwf)

/-- **The concrete evaluators of `Core.Factory` keep datatype values naming constructors of any
    factory** (`LFuncG.EvalKeepsCtorsIn`). -/
theorem Factory_evalKeepsCtorsIn : ∀ f ∈ Core.Factory.toArray, f.EvalKeepsCtorsIn :=
  fun _ h => keepsCtorsIn_of_mem h

/-- A function a factory names belongs to the factory's underlying array. -/
private theorem getElem_mem_toArray {F : Lambda.Factory CoreLParams} {f : String} (hf : f ∈ F) :
    F[f] ∈ F.toArray := by
  change Lambda.FactoryG.get F f hf ∈ F.toArray
  simp only [Lambda.FactoryG.get]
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
  | read m x ty =>
    intro d h
    rw [Lambda.LExpr.substFvarsLifting_go_read_identifier]
    split
    · next v hv => exact Lambda.fvars_annotated_by_replaceMetadata1 m (Lambda.fvars_annotated_by_liftBVars (hsm _ _ hv))
    · next hn => exact absurd hn (h x (by simp))
  | const | op | bvar =>
    intro d _
    first
      | (rw [Lambda.LExpr.substFvarsLifting_go_const]; trivial)
      | (rw [Lambda.LExpr.substFvarsLifting_go_op]; trivial)
      | (rw [Lambda.LExpr.substFvarsLifting_go_bvar]; trivial)
  | abs _ _ _ _ ih =>
    intro d h
    rw [Lambda.LExpr.substFvarsLifting_go_abs]
    exact ih (d + 1) fun x hx => h x (by simp [hx])
  | app _ _ _ ih1 ih2 =>
    intro d h
    rw [Lambda.LExpr.substFvarsLifting_go_app]
    exact ⟨ih1 d fun x hx => h x (by simp [hx]),
      ih2 d fun x hx => h x (by simp [hx])⟩
  | ite _ _ _ _ ih1 ih2 ih3 =>
    intro d h
    rw [Lambda.LExpr.substFvarsLifting_go_ite]
    exact ⟨ih1 d fun x hx => h x (by simp [hx]),
      ih2 d fun x hx => h x (by simp [hx]),
      ih3 d fun x hx => h x (by simp [hx])⟩
  | eq _ _ _ ih1 ih2 =>
    intro d h
    rw [Lambda.LExpr.substFvarsLifting_go_eq]
    exact ⟨ih1 d fun x hx => h x (by simp [hx]),
      ih2 d fun x hx => h x (by simp [hx])⟩
  | quant _ _ _ _ _ _ ih1 ih2 =>
    intro d h
    rw [Lambda.LExpr.substFvarsLifting_go_quant]
    exact ⟨ih1 (d + 1) fun x hx => h x (by simp [hx]),
      ih2 (d + 1) fun x hx => h x (by simp [hx])⟩

/-- Substituting with the empty map leaves an expression unchanged. -/
private theorem go_nil_aux (sm : Map CoreIdent Expression.Expr)
    (hsm : ∀ x, Map.find? sm x = none) (e : Expression.Expr) (d : Nat) :
    Lambda.LExpr.substFvarsLifting.go sm e d = e := by
  induction e generalizing d <;> simp_all

/-- Substituting with the empty map leaves an expression unchanged. -/
private theorem go_nil (e : Expression.Expr) (d : Nat) :
    Lambda.LExpr.substFvarsLifting.go [] e d = e :=
  go_nil_aux [] (fun x => by simp [Map.find?]) e d

/-- In a well-formed factory, inlining a function body keeps free-variable annotations at every
    type map: the body's free variables are its parameters, which inlining replaces by the
    arguments. -/
private theorem bodyInlineAnnotated_of_wf {F : Lambda.Factory CoreLParams}
    (hWF : Lambda.FactoryWF F) (tyMap : Map CoreIdent Lambda.LMonoTy) :
    Lambda.FactoryG.BodyInlineAnnotated F tyMap := by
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
    Lambda.FactoryG.EvalSoundWF F := by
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
    Lambda.FactoryG.ShortCircuitAnnotates F :=
  fun lf hlf hsc ceval hce => (hfns lf hlf).elim (fun h => (shape_of_mem h).2.1 hsc ceval hce)
    fun h => nomatch h.1.symm.trans hce

open FactoryInterpModel in
/-- A well-formed factory each of whose functions is a function of `Core.Factory`, a user
    function meeting `UserFuncWF`, or the function of a constructor of a datatype of a
    well-formed type factory `tf` (`Lambda.constrFunc`) meets the conditions of
    `Lambda.eval_denote_soundAt`: it is well formed with `tf`, constructors have no body and no
    concrete evaluator, and the other functions meet them as in `programFactory_evalSoundWF`. -/
theorem programFactory_evalSoundWF_constrs (F : Lambda.Factory CoreLParams)
    (tf : @Lambda.TypeFactory CoreLParams.IDMeta) (hWF : Lambda.FactoryWF F)
    (htf : Lambda.TypeFactoryWF tf)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn ∨
      ∃ (d : Lambda.LDatatype CoreLParams.IDMeta) (_ : d ∈ tf.allDatatypes)
        (c : Lambda.LConstr CoreLParams.IDMeta) (_ : c ∈ d.constrs), fn = Lambda.constrFunc c d) :
    Lambda.FactoryG.EvalSoundWF F := by
  have hu : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ (fn.concreteEval = none ∧
      ∀ body, fn.body = some body →
        Lambda.LExpr.HasTypeA [] body fn.output ∧ Lambda.fvars_annotated_by fn.inputs body ∧
        ∀ callee args S, fn.computeTypeSubst callee args = some S →
          Lambda.OpsConsistent F (body.applyTypeSubst S)) := fun fn hfn => by
    rcases hfns fn hfn with h | h | ⟨d, -, c, -, rfl⟩
    · exact .inl h
    · exact .inr ⟨h.1, h.2.2⟩
    · exact .inr ⟨rfl, fun _ hb => nomatch hb⟩
  have hc := fun f (hf : f ∈ F) => hu _ (getElem_mem_toArray hf)
  refine ⟨⟨tf, hWF, fun fn hfn hct => ?_, htf⟩,
    fun tyMap => ⟨fun f hf body hb => ?_, fun f hf _ hce _ _ _ S h hargs => ?_,
      fun f hf body callee args S hb hS => ?_, fun f hf _ _ _ _ _ hce h => ?_,
      bodyInlineAnnotated_of_wf hWF tyMap, fun f hf _ _ _ _ _ hce h => ?_⟩⟩
  · rcases hfns fn hfn with h | h | h
    · exact (Bool.false_ne_true ((all_not_constr fn h).symm.trans hct)).elim
    · exact (Bool.false_ne_true (h.2.1.symm.trans hct)).elim
    · exact h
  · exact (hc f hf).elim (fun h => nomatch (all_bodies_none _ h).symm.trans hb)
      fun h => ⟨(h.2 body hb).1, (h.2 body hb).2.1⟩
  · exact (hc f hf).elim (fun h' => evalWt_of_mem h' hce S h hargs)
      fun h' => nomatch h'.1.symm.trans hce
  · exact (hc f hf).elim (fun h => nomatch (all_bodies_none _ h).symm.trans hb)
      fun h => (h.2 body hb).2.2 callee args S hS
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
    `Core.Factory`, a user function meeting `UserFuncWF`, or a function with no concrete
    evaluator commute with re-annotating the free variables of their unevaluated arguments: they
    are those of `Core.Factory`. -/
theorem programFactory_shortCircuitAnnotates_of_none (F : Lambda.Factory CoreLParams)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ fn.concreteEval = none) :
    Lambda.FactoryG.ShortCircuitAnnotates F :=
  fun lf hlf hsc ceval hce => (hfns lf hlf).elim (fun h => (shape_of_mem h).2.1 hsc ceval hce)
    fun h => nomatch h.symm.trans hce

/-- `Core.Factory` meets the conditions of `Lambda.eval_denote_soundAt`: it is well formed with
    the empty type factory, no function has a body, and its concrete evaluators return well-typed
    results on well-typed arguments, literals or one of their arguments. -/
theorem factory_evalSoundWF : Lambda.FactoryG.EvalSoundWF Core.Factory :=
  programFactory_evalSoundWF _ Core.WFFactory.toFactory_wf fun _ h => .inl h

/-- The short-circuit evaluators of `Core.Factory` (`Bool.And`, `Bool.Or`, `Bool.Implies`)
    commute with re-annotating the free variables of their unevaluated arguments. -/
theorem factory_shortCircuitAnnotates : Lambda.FactoryG.ShortCircuitAnnotates Core.Factory :=
  programFactory_shortCircuitAnnotates _ fun _ h => .inl h

/-- A program factory brings in only its own operators (`Lambda.FactoryG.OpsClosed`) when each of
    its functions is a function of `Core.Factory` or a user function meeting `UserFuncWF` whose
    body mentions only functions of the factory: `Core.Factory`'s functions have no body, and
    their concrete evaluators return a constant or one of their arguments. -/
theorem programFactory_opsClosed (F : Lambda.Factory CoreLParams)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn)
    (hbody : ∀ fn ∈ F.toArray, ∀ body, fn.body = some body →
      body.OpsIn (fun o => o.name ∈ F)) :
    Lambda.FactoryG.OpsClosed F := by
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
theorem factory_opsClosed : Lambda.FactoryG.OpsClosed Core.Factory :=
  programFactory_opsClosed _ (fun _ h => .inl h)
    fun fn h _ hb => nomatch (FactoryInterpModel.all_bodies_none fn h).symm.trans hb

/-! ### Evaluators do not read free-variable annotations -/

/-- The concrete evaluator of `fn` commutes with re-annotating the free variables of its
    arguments. -/
private def EAShape (fn : Lambda.LFunc CoreLParams) : Prop :=
  ∀ ceval, fn.concreteEval = some ceval → ∀ md opTy (args : List Expression.Expr)
    (A : Lambda.Identifier Unit → Option Lambda.LMonoTy),
    ceval md opTy (args.map (Lambda.LExpr.annotateFvars A)) =
      (ceval md opTy args).map (Lambda.LExpr.annotateFvars A)

/-- Reading a literal of type `ty` from an expression does not depend on the annotations of its
    free variables. -/
private class CevalAnn (ty : Lambda.LMonoTy) (V : Type) [Lambda.LambdaLeanType ty V] : Prop where
  ceval_ann : ∀ (A : Lambda.Identifier Unit → Option Lambda.LMonoTy)
      (x : Expression.Expr),
    Lambda.LambdaLeanType.cevalTy (ty := ty) (ValTy := V) CoreLParams (x.annotateFvars A) =
      Lambda.LambdaLeanType.cevalTy (ty := ty) (ValTy := V) CoreLParams x

local macro "ceval_ann_tac " x:ident : tactic =>
  `(tactic| (cases $x:ident <;>
    simp only [Lambda.LExpr.annotateFvars_const, Lambda.LExpr.annotateFvars_op,
      Lambda.LExpr.annotateFvars_bvar, Lambda.LExpr.annotateFvars_read,
      Lambda.LocShape.children_identifier, Lambda.LocShape.mapChildren_identifier,
      Lambda.LocShape.toVar?_identifier, Lambda.LExpr.annotateFvars_abs,
      Lambda.LExpr.annotateFvars_quant, Lambda.LExpr.annotateFvars_app,
      Lambda.LExpr.annotateFvars_ite, Lambda.LExpr.annotateFvars_eq] <;> rfl))

private instance : CevalAnn Lambda.LMonoTy.int Int := ⟨fun A x => by ceval_ann_tac x⟩
private instance : CevalAnn Lambda.LMonoTy.bool Bool := ⟨fun A x => by ceval_ann_tac x⟩
private instance : CevalAnn Lambda.LMonoTy.string Strata.SmtStr := ⟨fun A x => by ceval_ann_tac x⟩
private instance : CevalAnn Lambda.LMonoTy.cpString (Strata.Str.StrOf .codePoints) :=
  ⟨fun A x => by ceval_ann_tac x⟩
private instance : CevalAnn Lambda.LMonoTy.u16String (Strata.Str.StrOf .units) :=
  ⟨fun A x => by ceval_ann_tac x⟩
private instance : CevalAnn Lambda.LMonoTy.u8String (Strata.Str.StrOf .bytes) :=
  ⟨fun A x => by ceval_ann_tac x⟩
private instance : CevalAnn Lambda.LMonoTy.u32String (Strata.Str.StrOf .units32) :=
  ⟨fun A x => by ceval_ann_tac x⟩
private instance (n : Nat) : CevalAnn (Lambda.LMonoTy.bitvec n) (BitVec n) := ⟨fun A x => by ceval_ann_tac x⟩

open Lambda in
/-- Re-annotating free variables keeps which arguments are constants. -/
private theorem constArgs?_annotateFvars (A : Identifier Unit → Option LMonoTy) :
    ∀ args : List Expression.Expr,
      LExpr.constArgs? (args.map (LExpr.annotateFvars A)) = LExpr.constArgs? args
  | [] => rfl
  | a :: rest => by
    cases a <;> simp [LExpr.constArgs?, constArgs?_annotateFvars A rest]

open Lambda in
/-- A literal has no free variable, so re-annotation leaves it unchanged. -/
private theorem mkConst_annotateFvars {ty : LMonoTy} {V : Type} [LambdaLeanType ty V]
    (A : Identifier Unit → Option LMonoTy) (md : CoreLParams.Metadata) (v : V) :
    (LambdaLeanType.mkConst (ty := ty) CoreLParams md v).annotateFvars A =
      LambdaLeanType.mkConst (ty := ty) CoreLParams md v := by
  have h := LambdaLeanType.mkConst_closed (ty := ty) CoreLParams md v
  rw [getVars_eq_freeVars_idents, List.map_eq_nil_iff] at h
  exact LExpr.annotateFvars_of_closed A (e := LambdaLeanType.mkConst (ty := ty) CoreLParams md v)
    (by simp [LExpr.closed, h])

open Lambda in
/-- A `unaryOp` evaluator commutes with re-annotating the free variables of its arguments: it
    reads its argument as a literal and returns a constant. -/
private theorem unaryOp_ea {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {f : InV → OutV} {guard pre hI hO hp}
    [CevalAnn inTy InV] :
    EAShape (unaryOp n f guard pre hI hO hp).func := by
  intro ceval hce md opTy args A
  cases hce
  rcases args with _ | ⟨x, _ | ⟨y, t⟩⟩
  · rfl
  · simp only [List.map, CevalAnn.ceval_ann (ty := inTy) (V := InV) A]
    split <;> (try split) <;> simp [mkConst_annotateFvars (ty := outTy) (V := OutV) A md]
  · rfl

open Lambda in
/-- A `binaryOp` evaluator commutes with re-annotating the free variables of its arguments: it
    reads its arguments as literals and returns a constant. -/
private theorem binaryOp_ea {inTy outTy : LMonoTy} {InV OutV : Type} [ToString OutV]
    [LambdaLeanType inTy InV] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV → InV → OutV} {guard pre hI hO hp}
    [CevalAnn inTy InV] :
    EAShape (binaryOp n g guard pre hI hO hp).func := by
  intro ceval hce md opTy args A
  cases hce
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · rfl
  · rfl
  · simp only [List.map, CevalAnn.ceval_ann (ty := inTy) (V := InV) A]
    split <;> (try split) <;> simp [mkConst_annotateFvars (ty := outTy) (V := OutV) A md]
  · rfl

open Lambda in
/-- A `heteroBinaryOp` evaluator commutes with re-annotating the free variables of its
    arguments: it reads its arguments as literals and returns a constant. -/
private theorem heteroBinaryOp_ea {inTy1 inTy2 outTy : LMonoTy} {InV1 InV2 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → OutV} {guard pre hI1 hI2 hO hp}
    [CevalAnn inTy1 InV1] [CevalAnn inTy2 InV2] :
    EAShape (heteroBinaryOp n g guard pre hI1 hI2 hO hp).func := by
  intro ceval hce md opTy args A
  cases hce
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · rfl
  · rfl
  · simp only [List.map, CevalAnn.ceval_ann (ty := inTy1) (V := InV1) A,
      CevalAnn.ceval_ann (ty := inTy2) (V := InV2) A]
    split <;> (try split) <;> simp [mkConst_annotateFvars (ty := outTy) (V := OutV) A md]
  · rfl

open Lambda in
/-- A `ternaryOp` evaluator commutes with re-annotating the free variables of its arguments: it
    reads its arguments as literals and returns a constant. -/
private theorem ternaryOp_ea {inTy1 inTy2 inTy3 outTy : LMonoTy} {InV1 InV2 InV3 OutV : Type}
    [ToString OutV] [LambdaLeanType inTy1 InV1] [LambdaLeanType inTy2 InV2]
    [LambdaLeanType inTy3 InV3] [LambdaLeanType outTy OutV]
    {n : CoreLParams.Identifier} {g : InV1 → InV2 → InV3 → OutV} {hI1 hI2 hI3 hO nm hnm}
    [CevalAnn inTy1 InV1] [CevalAnn inTy2 InV2] [CevalAnn inTy3 InV3] :
    EAShape (ternaryOp n g hI1 hI2 hI3 hO nm hnm).func := by
  intro ceval hce md opTy args A
  cases hce
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨z, t⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp only [List.map, CevalAnn.ceval_ann (ty := inTy1) (V := InV1) A,
      CevalAnn.ceval_ann (ty := inTy2) (V := InV2) A,
      CevalAnn.ceval_ann (ty := inTy3) (V := InV3) A]
    split <;> simp [mkConst_annotateFvars (ty := outTy) (V := OutV) A md]
  · rfl

open Lambda in
/-- A `shortCircuitOp` evaluator commutes with re-annotating the free variables of its
    arguments: it reads its first argument as a literal and returns a constant or its second
    argument. -/
private theorem shortCircuitOp_ea {n : CoreLParams.Identifier} {absorb decided : Bool} :
    EAShape (shortCircuitOp n absorb decided).func := by
  intro ceval hce md opTy args A
  cases hce
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · rfl
  · rfl
  · simp only [List.map, CevalAnn.ceval_ann (ty := .bool) (V := Bool) A]
    split <;> (try split) <;> simp [mkConst_annotateFvars (ty := .bool) (V := Bool) A md]
  · rfl

open Lambda in
/-- A `polyLitOp` evaluator commutes with re-annotating the free variables of its arguments:
    it reads them as literals and returns a constant. -/
private theorem polyLitOp_ea {n : CoreLParams.Identifier} {ta inputs output ev axs pre atr hat}
    {h1 h2 h3 h4 h5 h6} :
    EAShape (polyLitOp n ta inputs output ev axs pre atr hat h1 h2 h3 h4 h5 h6).func := by
  intro ceval hce md opTy args A
  cases hce
  simp only [List.length_map, constArgs?_annotateFvars]
  split
  · cases (LExpr.constArgs? args).bind (ev opTy) with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      split
      · simp only [Option.map_some, LExpr.annotateFvars_const]
      · rfl
  · rfl

open Lambda in
/-- A selection chain over a map literal has no free variable, so re-annotation leaves it
    unchanged. -/
private theorem selectChain_annotateFvars (A : Identifier Unit → Option LMonoTy)
    (md : CoreExprMetadata) (key d : LConst) :
    ∀ es, (AggregateLitEval.selectChain md key d es).annotateFvars A =
      AggregateLitEval.selectChain md key d es
  | [] => by simp only [AggregateLitEval.selectChain, LExpr.annotateFvars_const]
  | (k, v) :: rest => by
    simp only [AggregateLitEval.selectChain]
    split
    · simp only [LExpr.annotateFvars_const]
    · simp only [LExpr.annotateFvars_ite, LExpr.annotateFvars_eq, LExpr.annotateFvars_const,
        selectChain_annotateFvars A md key d rest]

open Lambda in
/-- The evaluator of `select` commutes with re-annotating the free variables of its arguments:
    it reads them as literals and returns a constant or a selection chain over a map literal. -/
private theorem mapSelect_ea : EAShape mapSelectFunc.func := by
  intro ceval hce md opTy args A
  cases hce
  have hlit : EAShape mapSelectLitFunc.func := by unfold mapSelectLitFunc; exact polyLitOp_ea
  obtain ⟨f, hf⟩ : ∃ f, mapSelectLitFunc.func.concreteEval = some f := ⟨_, rfl⟩
  have hl := hlit f hf md opTy args A
  have hs : AggregateLitEval.selectChainEval md opTy (args.map (LExpr.annotateFvars A)) =
      (AggregateLitEval.selectChainEval md opTy args).map (LExpr.annotateFvars A) := by
    simp only [AggregateLitEval.selectChainEval]
    rw [constArgs?_annotateFvars A args]
    rcases LExpr.constArgs? args with _ | l
    · rfl
    · split
      · split
        · simp only [Option.map_some, selectChain_annotateFvars]
        · rfl
      · rfl
  unfold mapSelectEval
  rw [hf, Option.getD_some, hl]
  cases f md opTy args with
  | some r => rfl
  | none => simp only [Option.map_none, Option.orElse, hs]



/-- Every function of `Core.Factory`'s underlying array has an evaluator that commutes with
    re-annotating the free variables of its arguments. -/
private theorem all_ea : ∀ wf ∈ Core.WFFactoryArray.toList, EAShape wf.func := by
  unfold Core.WFFactoryArray
  simp only [Array.toList_appendList, List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
    exact List.forall_mem_nil _
  all_goals
    first
    | exact unaryOp_ea
    | exact binaryOp_ea
    | exact heteroBinaryOp_ea
    | exact ternaryOp_ea
    | exact shortCircuitOp_ea
    | exact polyLitOp_ea
    | exact mapSelect_ea
    | exact unaryOp_ea (inTy := .bitvec _) (outTy := .int) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)
    | exact unaryOp_ea (inTy := .int) (outTy := .bitvec _) (pre := []) (hI := rfl)
        (hO := rfl) (hp := nofun)
    | exact fun _ hce => (nomatch hce)

/-- Every function of `Core.Factory` has an evaluator that commutes with re-annotation. -/
private theorem ea_of_mem {fn : Lambda.LFunc CoreLParams} (h : fn ∈ Core.Factory.toArray) :
    EAShape fn := by
  obtain ⟨wf, hwf, rfl⟩ :=
    Array.mem_map.mp (Lambda.FactoryG.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) h)
  exact all_ea wf (Array.mem_def.mp hwf)

/-- The concrete evaluators of a factory each of whose functions is a function of
    `Core.Factory` or a user function meeting `UserFuncWF` do not read the annotations of free
    variables (`Lambda.FactoryG.EvalAnnotates`): user functions have no evaluator, and each
    evaluator of `Core.Factory` reads its arguments only through constants and literals, which
    re-annotation fixes, and returns a constant, one of its arguments, or a selection chain
    over a map literal. -/
theorem programFactory_evalAnnotates (F : Lambda.Factory CoreLParams)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn) :
    Lambda.FactoryG.EvalAnnotates F := by
  intro lf hlf ceval hce md opTy args r A hr
  rcases hfns lf hlf with h | h
  · rw [ea_of_mem h ceval hce md opTy args A, hr]; rfl
  · exact nomatch h.1.symm.trans hce

/-- The concrete evaluators of `Core.Factory` do not read the annotations of free variables. -/
theorem factory_evalAnnotates : Lambda.FactoryG.EvalAnnotates Core.Factory :=
  programFactory_evalAnnotates _ fun _ h => .inl h

/-! ### Connectives under their names -/

/-- **The factory holds Core's connectives under their names**: `Bool.And`, `Bool.Or`,
    `Bool.Implies` and `Bool.Not`. -/
@[expose] def ConnNames (F : Lambda.Factory CoreLParams) : Prop :=
  F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func ∧
  F["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func ∧
  F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func ∧
  F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func

/-- `Core.Factory` holds its connectives under their names. -/
theorem connNames_coreFactory : ConnNames Core.Factory :=
  ⟨coreFactory_boolAnd, coreFactory_boolOr, coreFactory_boolImplies, coreFactory_boolNot⟩


/-- **`Core.Factory`'s concrete evaluators are parametric in every name**: each successful
    evaluation on locally closed arguments is an instance of one on arguments with no operator,
    so a model of `Core.Factory` stays consistent with its evaluators under any reinterpretation
    of other names (`Lambda.FactoryG.interpConsistentEval_of_agree`). -/
theorem factory_fn_evalParametric (S : String → Prop) :
    ∀ fn ∈ Core.Factory.toArray, fn.EvalParametric S := by
  intro fn hfn ceval hce md opTy args r h hlc
  obtain ⟨look, args₀, r₀, h₀, ha, hr, hok⟩ := (shape_of_mem hfn).2.2 ceval hce md opTy args r h hlc
  exact ⟨look, args₀, r₀, h₀, ha, hr, fun e he =>
    ⟨fun p hp => by simp [(hok e he).1] at hp, (hok e he).2⟩⟩

/-- `Core.Factory`'s concrete evaluators are parametric in every name
    (`factory_fn_evalParametric`). -/
theorem factory_evalParametric (S : String → Prop) : Core.Factory.EvalParametric S :=
  fun _ hf => factory_fn_evalParametric S _ (getElem_mem_toArray hf)

/-- **A program's factory has parametric concrete evaluators** when each of its functions is a
    function of `Core.Factory`, a function with no evaluator, or a function with a parametric
    one (as the functions a datatype block generates are,
    `Lambda.genBlockFactory_evalParametric`). -/
theorem programFactory_evalParametric (F : Lambda.Factory CoreLParams) (S : String → Prop)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ fn.concreteEval = none ∨
      fn.EvalParametric S) :
    F.EvalParametric S := by
  intro f hf
  rcases hfns _ (getElem_mem_toArray hf) with h | h | h
  · exact factory_fn_evalParametric S _ h
  · intro ceval hce; rw [h] at hce; cases hce
  · exact h

end -- public section

end Core
