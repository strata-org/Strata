/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LTyProps

import all Strata.DL.Lambda.LExprEvalSound
import all Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.Denote.LExprDenoteEq
import Strata.DL.Lambda.DenoteEval.LExprDenoteBeta
import all Strata.DL.Lambda.LExprTypedBeta

/-!
## Operational Semantics Consistency

Proves that the Lambda operational and denotational semantics agree:
evaluation steps preserve denotation, type, and structural invariants.

### Single-step preservation
- `Step.denote_preserved` — one evaluation step preserves denotation
- `Step.type_preserved` — one evaluation step preserves `HasTypeA`
- `Step.OpsConsistent_preserved` — one step preserves `OpsConsistent`
- `Step.fvars_annotated_preserved` — one step preserves `fvars_annotated_by`

### Multi-step preservation
- `StepStar.type_preserved` — `HasTypeA` is preserved by `StepStar`
- `StepStar.denote_preserved` — denotation is preserved by `StepStar`
- `StepStar.denote_preserved'` — corollary that derives the `e₂` typing proof automatically

### Evaluator soundness
- `eval_denote_sound` — if `e₂ = eval n σ e` and both are well-typed at `τ`,
  then `denote e = denote e₂` (composes `eval_StepStar` with `StepStar.denote_preserved`)

### Bundled assumption structures
- `Env.InterpConsistent` — environment values denote as the free-variable valuation
- `InterpConsistent` — interpretation consistency (factory, constructors, environment)

### At one type-variable valuation, under weaker factory conditions
The results above follow from versions that ask the environment to be consistent at the one
type-variable valuation `vt` of the run (`Env.InterpConsistentAt`) and ask the factory
conditions only where a step uses them (`FactoryG.StepWFOn`): concrete evaluators on arguments
that satisfy the condition (`FactoryG.EvalOpsConsistentOn`, `FactoryG.EvalAnnotatedOn`), function
bodies at the type substitutions inlining computes (`FactoryG.BodyOpsConsistentOn`), and inlined
bodies, whose parameters are replaced by the arguments, rather than bodies
(`FactoryG.BodyInlineAnnotated`).
- `Step.denote_preservedAt`, `Step.OpsConsistent_preservedOn`, `Step.fvars_annotated_preservedOn`
- `StepStar.type_preservedOn`, `StepStar.denote_preservedAt`
- `eval_denote_soundAt` — `LExpr.eval` preserves denotation at `vt`; `FactoryG.EvalSoundWF` bundles
  its factory conditions

### In an open context
The results at one type-variable valuation follow from versions for expressions typed in a
context `Δ`, at every bound-variable valuation of `Δ`. They ask of the concrete evaluators only
that they preserve well-typedness in `Δ` (`FactoryG.StepWFIn`, implied at the empty context by
`FactoryG.StepWFOn`: `FactoryG.StepWFOn.toIn_nil`) and denote consistently with `opInterp` on
expressions typed in `Δ` (`FactoryG.EvalInterpConsistentIn`, implied at the empty context by
`FactoryG.InterpConsistent`: `FactoryG.InterpConsistent.evalIn_nil`), and of the function bodies
that they denote consistently with `opInterp` (`FactoryG.BodyInterpConsistent`).
- `Step.type_preservedOpenWith`, `Step.denote_preservedOpenAt`
- `StepStar.type_preservedOpenOn`, `StepStar.denote_preservedOpenAt`
- `eval_denote_soundOpenAt` — `LExpr.eval` preserves denotation in `Δ`
-/

namespace Lambda

variable {T : LExprParams}
variable (tcInterp : TyConstrInterp)
variable (opInterp : OpInterp tcInterp)
variable (fvarVal : FreeVarVal T tcInterp)
variable (vt : TyVarVal)

/-- A free-variable valuation `fvarVal` is consistent with an environment `env`
when every binding `env x = some e` that is well-typed at `ty` denotes to the
same value as `fvarVal x (substTyVars vt ty)`. -/
def Env.InterpConsistent (env : T.Identifier → Option (LExprM T)) (fvarVal : FreeVarVal T tcInterp) : Prop :=
  ∀ (vt : TyVarVal) (x : T.Identifier) (e : LExprM T) (ty : LMonoTy),
    env x = some e →
    ∀ (h : LExpr.HasTypeA [] e ty),
      LExpr.denote tcInterp opInterp fvarVal vt .nil e ty h = fvarVal x (ty.substTyVars vt)

/-- Bundled interpretation consistency assumptions.
- `factory` : `FactoryG.InterpConsistent tcInterp opInterp F` — factory bodies/evals are interp-consistent
- `constr` : `ConstrInterpConsistent tcInterp opInterp F` — constructor interp consistency
- `env` : `Env.InterpConsistent tcInterp opInterp env fvarVal` — env values denote as fvarVal
-/
structure InterpConsistent [DecidableEq T.IDMeta] (F : @Factory T)
    (env : Env T) where
  factory : FactoryG.InterpConsistent tcInterp opInterp F
  constr : ConstrInterpConsistent tcInterp opInterp F
  env : Env.InterpConsistent tcInterp opInterp env fvarVal

/-- The free-variable valuation `fvarVal` is consistent with the environment `env` at the
type-variable valuation `vt`: every binding `env x = some e` that is well-typed at `ty` denotes,
under `vt`, the value `fvarVal` gives `x` at the sort `ty` denotes under `vt`. -/
def Env.InterpConsistentAt (env : T.Identifier → Option (LExprM T)) : Prop :=
  ∀ (x : T.Identifier) (e : LExprM T) (ty : LMonoTy),
    env x = some e →
    ∀ (h : LExpr.HasTypeA [] e ty),
      LExpr.denote tcInterp opInterp fvarVal vt .nil e ty h = fvarVal x (ty.substTyVars vt)

/-! ### Restricting interpretation consistency to a sub-environment -/

/-- Consistency of an environment with a valuation restricts to a sub-environment. -/
theorem Env.InterpConsistent.restrict {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    {fvarVal : FreeVarVal T tcInterp} {env₁ env₂ : Env T}
    (h : Env.InterpConsistent tcInterp opInterp env₂ fvarVal) (hsub : Env.Sub env₁ env₂) :
    Env.InterpConsistent tcInterp opInterp env₁ fvarVal :=
  fun vt x e ty hx hty => h vt x e ty (hsub x e hx) hty

/-- Consistency of an environment with a valuation at one type-variable valuation restricts
    to a sub-environment. -/
theorem Env.InterpConsistentAt.restrict {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp} {vt : TyVarVal} {fvarVal : FreeVarVal T tcInterp}
    {env₁ env₂ : Env T} (h : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env₂)
    (hsub : Env.Sub env₁ env₂) : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env₁ :=
  fun x e ty hx hty => h x e ty (hsub x e hx) hty

/-- Interpretation consistency restricts to a sub-environment. -/
theorem InterpConsistent.restrict [DecidableEq T.IDMeta] {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    {fvarVal : FreeVarVal T tcInterp} {F : @Factory T} {env₁ env₂ : Env T}
    (h : InterpConsistent tcInterp opInterp fvarVal F env₂) (hsub : Env.Sub env₁ env₂) :
    InterpConsistent tcInterp opInterp fvarVal F env₁ :=
  ⟨h.factory, h.constr, h.env.restrict hsub⟩

/-- Every concrete evaluator of the factory returns an `OpsConsistent` result on arguments that
are `OpsConsistent`. -/
def FactoryG.EvalOpsConsistentOn [DecidableEq T.IDMeta] (F : @Factory T) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ ceval md opTy args result, (F[f]).concreteEval = some ceval →
    .some result = ceval md opTy args → (∀ a ∈ args, OpsConsistent F a) → OpsConsistent F result

/-- Every concrete evaluator of the factory returns a result whose free variables are annotated
by `tyMap` on arguments whose free variables are. -/
def FactoryG.EvalAnnotatedOn [DecidableEq T.IDMeta] (F : @Factory T)
    (tyMap : Map T.Identifier LMonoTy) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ ceval md opTy args result, (F[f]).concreteEval = some ceval →
    .some result = ceval md opTy args → (∀ a ∈ args, fvars_annotated_by tyMap a) →
      fvars_annotated_by tyMap result

/-- Every function body of the factory satisfies `OpsConsistent` after instantiation at every
type substitution `computeTypeSubst` computes for a call, the substitutions inlining uses. -/
def FactoryG.BodyOpsConsistentOn [DecidableEq T.IDMeta] (F : @Factory T) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ body callee args S, (F[f]).body = some body →
    (F[f]).computeTypeSubst callee args = some S → OpsConsistent F (body.applyTypeSubst S)

/-- Inlining a function body keeps free-variable annotations: the body, instantiated at any type
substitution, with its parameters replaced by arguments whose free variables are annotated by
`tyMap`, has its free variables annotated by `tyMap`. -/
def FactoryG.BodyInlineAnnotated [DecidableEq T.IDMeta] (F : @Factory T)
    (tyMap : Map T.Identifier LMonoTy) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ body S (args : List (LExprM T)),
    (F[f]).body = some body → args.length = (F[f]).inputs.length →
    (∀ a ∈ args, fvars_annotated_by tyMap a) →
    fvars_annotated_by tyMap
      (LExpr.substFvarsLifting (body.applyTypeSubst S) ((F[f]).inputs.keys.zip args))

/-- The factory conditions under which steps preserve typing, operator annotations and
free-variable annotations at the type map `tyMap` (`StepStar.type_preservedOn`): function bodies
and concrete evaluators are well typed, function bodies satisfy `OpsConsistent` at the type
substitutions inlining uses, inlined bodies are annotated by `tyMap`, and concrete evaluators
return `OpsConsistent` and annotated results on arguments that are. -/
structure FactoryG.StepWFOn [DecidableEq T.IDMeta] (F : @Factory T)
    (tyMap : Map T.Identifier LMonoTy) : Prop where
  wt : FactoryG.WellTyped F
  evalWt : FactoryG.EvalWellTyped F
  bodyOps : FactoryG.BodyOpsConsistentOn F
  evalOps : FactoryG.EvalOpsConsistentOn F
  bodyAnnot : FactoryG.BodyInlineAnnotated F tyMap
  evalAnnot : FactoryG.EvalAnnotatedOn F tyMap

/-- The factory conditions under which `LExpr.eval` preserves denotation
(`eval_denote_soundAt`): the factory and a type factory are well formed, and the conditions of
`FactoryG.StepWFOn` hold at every type map. -/
structure FactoryG.EvalSoundWFS [DecidableEq T.IDMeta] (F : @Factory T) : Prop where
  wf : ∃ tf, FactoryG.WF F tf
  step : ∀ tyMap, FactoryG.StepWFOn F tyMap

/-- The factory conditions of `FactoryG.EvalSoundWFS`, under which `LExpr.eval` preserves
denotation: the factory and a type factory are well formed (`FactoryG.WF`), function bodies and
concrete evaluators preserve typing (`FactoryG.WellTyped`, `FactoryG.EvalWellTyped`), operator
annotations (`OpsConsistent`) and free-variable annotations (`fvars_annotated_by`), function
bodies at the type substitutions inlining uses and once inlined, the evaluators on arguments that
have them. -/
public def FactoryG.EvalSoundWF [DecidableEq T.IDMeta] (F : @Factory T) : Prop :=
  FactoryG.EvalSoundWFS F

/-- The concrete evaluator `ceval` of `f` is consistent with `opInterp` on expressions typed in
the context `Δ`: whenever `ceval md opTy argExprs = some resultExpr`, where `opTy` is the
function's type instantiated by a type substitution `tySubst` (`LFuncG.instTy`), every datatype
value in the constants of the arguments and of the result names a constructor of the factory `F`
(`LExpr.CtorsIn`), and all expressions are well-typed in `Δ` at the instantiated types, then under
every bound-variable valuation of `Δ` the denotation of the result equals the interpretation of
the op applied to the denotations of the arguments. -/
def LFuncG.InterpConsistentEvalIn [DecidableEq T.IDMeta]
    (F : @Factory T) (Δ : List LMonoTy) (f : LFunc T) (ceval : ConcreteEval T) : Prop :=
  ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T tcInterp) (bvarVal : BVarVal tcInterp vt Δ)
    (md : T.Metadata) (tySubst : Subst) (argExprs : List (LExprM T))
    (resultExpr : LExprM T),
  let instInputTys := (List.map Prod.snd f.inputs).map (LMonoTy.subst tySubst)
  let instOutputTy := LMonoTy.subst tySubst f.output
  ceval md (some (f.instTy tySubst)) argExprs = some resultExpr →
  (∀ a ∈ argExprs, a.CtorsIn F) → resultExpr.CtorsIn F →
  let inputSorts := instInputTys.map (LMonoTy.substTyVars vt)
  let outputSort := LMonoTy.substTyVars vt instOutputTy
  let fullSort := LSort.mkArrow outputSort inputSorts
  ∀ (h_args : List.Rel₂ (LExpr.HasTypeA Δ) argExprs instInputTys)
    (h_result : LExpr.HasTypeA Δ resultExpr instOutputTy),
  LExpr.denote tcInterp opInterp fvarVal vt bvarVal resultExpr instOutputTy h_result =
    SortDenote.applyArgs tcInterp (opInterp f.name.name fullSort)
      (denoteArgs tcInterp opInterp fvarVal vt bvarVal argExprs instInputTys h_args)

/-- Every concrete evaluator of the factory `F` is consistent with `opInterp` on expressions
typed in the context `Δ` (`LFuncG.InterpConsistentEvalIn`). -/
def FactoryG.EvalInterpConsistentIn [DecidableEq T.IDMeta] (F : @Factory T)
    (Δ : List LMonoTy) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ ceval, (F[f]).concreteEval = some ceval →
    LFuncG.InterpConsistentEvalIn tcInterp opInterp F Δ (F[f]) ceval

/-- A factory consistent with `opInterp` has concrete evaluators consistent with `opInterp` on
expressions typed in the empty context. -/
theorem FactoryG.InterpConsistent.evalIn_nil [DecidableEq T.IDMeta] {F : @Factory T}
    (hF : FactoryG.InterpConsistent tcInterp opInterp F) :
    FactoryG.EvalInterpConsistentIn tcInterp opInterp F [] := by
  intro f hf ceval hc vt fvarVal bvarVal
  cases bvarVal
  exact hF.2 f hf ceval hc vt fvarVal

/-- The factory's concrete evaluators preserve well-typedness in the context `Δ`: if `ceval`
returns a result at the function's instantiated type (`LFuncG.instTy`) and the arguments are
well-typed in `Δ` at the instantiated input types, then the result is well-typed in `Δ` at the
instantiated output type. -/
def FactoryG.EvalWellTypedIn [DecidableEq T.IDMeta] (F : @Factory T) (Δ : List LMonoTy) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ ceval, (F[f]).concreteEval = some ceval →
    ∀ (md : T.Metadata) (args : List (LExprM T)) (result : LExprM T) (tySubst : Subst),
      ceval md (some ((F[f]).instTy tySubst)) args = some result →
      List.Rel₂ (LExpr.HasTypeA Δ) args
        ((F[f]).inputs.map Prod.snd |>.map (LMonoTy.subst tySubst)) →
      LExpr.HasTypeA Δ result (LMonoTy.subst tySubst (F[f]).output)

/-- `FactoryG.EvalOpsConsistent` implies its form on `OpsConsistent` arguments. -/
theorem FactoryG.EvalOpsConsistent.on [DecidableEq T.IDMeta] {F : @Factory T}
    (h : FactoryG.EvalOpsConsistent F) : FactoryG.EvalOpsConsistentOn F :=
  fun f hf ceval md opTy args result hc hr _ => h f hf ceval md opTy args result hc hr

/-- `FactoryG.EvalAnnotated` implies its form on annotated arguments. -/
theorem FactoryG.EvalAnnotated.on [DecidableEq T.IDMeta] {F : @Factory T}
    {tyMap : Map T.Identifier LMonoTy} (h : FactoryG.EvalAnnotated F tyMap) :
    FactoryG.EvalAnnotatedOn F tyMap :=
  fun f hf ceval md opTy args result hc hr _ => h f hf ceval md opTy args result hc hr

/-- `FactoryG.BodyOpsConsistent` implies its form at the substitutions inlining uses. -/
theorem FactoryG.BodyOpsConsistent.on [DecidableEq T.IDMeta] {F : @Factory T}
    (h : FactoryG.BodyOpsConsistent F) : FactoryG.BodyOpsConsistentOn F :=
  fun f hf body _ _ S hb _ => h f hf body S hb

/-- Bodies annotated by `tyMap` stay annotated once inlined with annotated arguments. -/
theorem FactoryG.BodyAnnotated.inline [DecidableEq T.IDMeta] {F : @Factory T}
    {tyMap : Map T.Identifier LMonoTy} (h : FactoryG.BodyAnnotated F tyMap) :
    FactoryG.BodyInlineAnnotated F tyMap :=
  fun f hf body S _ hb _ hargs => fvars_annotated_by_substFvarsLifting (h f hf body S hb)
    fun _ v hv => hargs v (List.of_mem_zip (Map.find?_mem _ _ _ hv)).2

/-- `FactoryG.StepWF` implies `FactoryG.StepWFOn`. -/
theorem FactoryG.StepWF.toOn [DecidableEq T.IDMeta] {F : @Factory T}
    {tyMap : Map T.Identifier LMonoTy} (h : FactoryG.StepWF F tyMap) : FactoryG.StepWFOn F tyMap :=
  ⟨h.wt, h.evalWt, h.bodyOps.on, h.evalOps.on, h.bodyAnnot.inline, h.evalAnnot.on⟩

/-- Every function body of the factory `F` is consistent with `opInterp`
(`LFuncG.InterpConsistentBody`): the first half of `FactoryG.InterpConsistent`, without the
concrete evaluators. -/
def FactoryG.BodyInterpConsistent [DecidableEq T.IDMeta] (F : @Factory T) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ body, (F[f]).body = some body →
    LFuncG.InterpConsistentBody tcInterp opInterp (F[f]) body

/-- The factory conditions of `FactoryG.StepWFOn` for expressions typed in the context `Δ`: the
concrete evaluators preserve well-typedness in `Δ` (`FactoryG.EvalWellTypedIn`), and the other
conditions are those of `FactoryG.StepWFOn`. -/
structure FactoryG.StepWFIn [DecidableEq T.IDMeta] (F : @Factory T)
    (tyMap : Map T.Identifier LMonoTy) (Δ : List LMonoTy) : Prop where
  wt : FactoryG.WellTyped F
  evalWt : FactoryG.EvalWellTypedIn F Δ
  bodyOps : FactoryG.BodyOpsConsistentOn F
  evalOps : FactoryG.EvalOpsConsistentOn F
  bodyAnnot : FactoryG.BodyInlineAnnotated F tyMap
  evalAnnot : FactoryG.EvalAnnotatedOn F tyMap

/-- `FactoryG.StepWFOn` implies `FactoryG.StepWFIn` at the empty context. -/
theorem FactoryG.StepWFOn.toIn_nil [DecidableEq T.IDMeta] {F : @Factory T}
    {tyMap : Map T.Identifier LMonoTy} (h : FactoryG.StepWFOn F tyMap) :
    FactoryG.StepWFIn F tyMap [] :=
  ⟨h.wt, h.evalWt, h.bodyOps, h.evalOps, h.bodyAnnot, h.evalAnnot⟩

/-! ### State substitution and denotation -/

section
variable [DecidableEq T.IDMeta] [Inhabited T.mono.base.IDMeta]

omit [Inhabited T.mono.base.IDMeta] in
/-- Values from a state map are well-typed at the types given by `envTys`,
weakened to any binder context `Δ`. -/
private theorem state_map_forall₂_hasTypeA
    {Δ : List LMonoTy}
    (entries : List (T.Identifier × LExprM T))
    {env : T.Identifier → Option (LExprM T)}
    (h_in_env : ∀ (k : T.Identifier) (v : LExprM T),
      (k, v) ∈ entries → env k = some v)
    (hEnvTy : Env.Typed env)
    (hEnvLC : ∀ (x : T.Identifier) (v : LExprM T),
      env x = some v → LExpr.lcAt 0 v = true)
    : List.Rel₂ (LExpr.HasTypeA Δ) (entries.map Prod.snd)
        (entries.map (fun (k, _) =>
          match Map.find? hEnvTy.tyMap k with
          | some ty => ty
          | none => .bool)) := by
  induction entries with
  | nil => exact List.Rel₂.nil
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons]
    apply List.Rel₂.cons
    · have h_mem_head : (k, v) ∈ (k, v) :: rest := List.mem_cons_self ..
      have h_env_kv := h_in_env k v h_mem_head
      obtain ⟨ty, h_envTys_k⟩ := hEnvTy.cover k v h_env_kv
      simp only [h_envTys_k]
      have h_wt := hEnvTy.wt k v ty h_env_kv h_envTys_k
      have h_lc := hEnvLC k v h_env_kv
      exact HasTypeA_weaken h_wt h_lc
    · exact ih (fun k' v' h_mem => h_in_env k' v' (List.mem_cons_of_mem _ h_mem))

omit [Inhabited T.mono.base.IDMeta] in
/-- If every key in `ks` is in `env`, and every env value has a type in `envTys`,
then the annotation map derived from `ks` and `envTys` is a sub-annotation of `envTys`. -/
private theorem fvars_annotated_by_keySet
    (ks : List (T.Identifier × LExprM T))
    {env : T.Identifier → Option (LExprM T)}
    (e : LExprM T)
    (h_in_env : ∀ (k : T.Identifier) (v : LExprM T),
      (k, v) ∈ ks → env k = some v)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e)
    : fvars_annotated_by
        (ks.map Prod.fst |>.zip (ks.map (fun (k, _) =>
          match Map.find? hEnvTy.tyMap k with
          | some ty => ty
          | none => .bool)))
        e := by
  apply fvars_annotated_by_of_find_sub _ hEnvTy.tyMap e _ hAnnot
  intro k v h_find_zip
  have h_mem := Map.find?_mem _ _ _ h_find_zip
  have h_k_mem := (List.of_mem_zip h_mem).1
  rw [List.mem_map] at h_k_mem
  obtain ⟨⟨k', w⟩, h_kw_mem, h_k_eq⟩ := h_k_mem
  simp only at h_k_eq; subst h_k_eq
  have h_env_kw := h_in_env k' w h_kw_mem
  obtain ⟨ty, h_envTys_k⟩ := hEnvTy.cover k' w h_env_kw
  obtain ⟨i, h_key_i, h_val_i, h_first_i⟩ := Map.find?_index h_find_zip
  have h_tys_len : (ks.map Prod.fst).length ≤
      (ks.map (fun (k, _) => match Map.find? hEnvTy.tyMap k with | some ty => ty | none => .bool)).length := by
    simp
  have h_tys_len' : (ks.map (fun (k, _) => match Map.find? hEnvTy.tyMap k with | some ty => ty | none => .bool)).length ≤
      (ks.map Prod.fst).length := by
    simp
  rw [List.map_fst_zip h_tys_len] at h_key_i
  rw [List.map_snd_zip h_tys_len'] at h_val_i
  simp only [List.getElem?_map] at h_val_i
  rw [List.getElem?_map] at h_key_i
  cases h_ks_i : ks[i]? with
  | none => simp [h_ks_i] at h_key_i
  | some p =>
    simp only [h_ks_i, Option.map_some, Option.some.injEq] at h_key_i h_val_i
    rw [h_key_i, h_envTys_k] at h_val_i
    exact h_val_i ▸ h_envTys_k

omit [Inhabited T.mono.base.IDMeta] in
/-- Substituting free variables from an environment preserves typing. -/
private theorem substFvarsFromEnv_type_preserved
    {env : Env T} {e : LExprM T} {τ : LMonoTy} {Δ : List LMonoTy}
    (h : LExpr.HasTypeA Δ e τ)
    (hEnvLC : ∀ (x : T.Identifier) (v : LExprM T), env x = some v → LExpr.lcAt 0 v = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e)
    : LExpr.HasTypeA Δ (LExpr.substFvarsFromEnv env e) τ := by
  induction e generalizing τ Δ with
  | const => rw [LExpr.substFvarsFromEnv_const]; exact h
  | op => rw [LExpr.substFvarsFromEnv_op]; exact h
  | bvar => rw [LExpr.substFvarsFromEnv_bvar]; exact h
  | read m name ty =>
    simp only [LExpr.substFvarsFromEnv_read_identifier]
    cases henv : env name with
    | none => exact h
    | some v =>
      cases h with
      | read =>
        obtain ⟨ty', h_ty'⟩ := hEnvTy.cover name v henv
        have h_annot_eq : τ = ty' := hAnnot ty' h_ty'
        rw [h_annot_eq]
        exact HasTypeA_replaceMetadata1 m
          (HasTypeA_weaken (hEnvTy.wt name v ty' henv h_ty') (hEnvLC name v henv))
  | abs m nm aty body ih =>
    simp only [LExpr.substFvarsFromEnv_abs]
    cases h with
    | abs h_body => exact .abs (ih h_body hAnnot)
  | quant m qk nm qty tr body ih_tr ih_body =>
    simp only [LExpr.substFvarsFromEnv_quant]
    cases h with
    | quant h_tr h_body =>
      exact .quant (ih_tr h_tr hAnnot.1) (ih_body h_body hAnnot.2)
  | app m fn arg ih_fn ih_arg =>
    simp only [LExpr.substFvarsFromEnv_app]
    cases h with
    | app h_fn h_arg =>
      exact .app (ih_fn h_fn hAnnot.1) (ih_arg h_arg hAnnot.2)
  | ite m c t f ihc iht ihf =>
    simp only [LExpr.substFvarsFromEnv_ite]
    cases h with
    | ite h_c h_t h_f =>
      exact .ite (ihc h_c hAnnot.1) (iht h_t hAnnot.2.1) (ihf h_f hAnnot.2.2)
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.substFvarsFromEnv_eq]
    cases h with
    | eq h1 h2 =>
      exact .eq (ih1 h1 hAnnot.1) (ih2 h2 hAnnot.2)

omit [Inhabited T.mono.base.IDMeta] [DecidableEq T.IDMeta] in
/-- Denotations of equal expressions at one type are equal. -/
private theorem denote_congr_expr {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {e₁ e₂ : LExprM T} {τ : LMonoTy} (he : e₁ = e₂) (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (h₂ : LExpr.HasTypeA Δ e₂ τ) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₂ τ h₂ := by
  subst he; rfl

omit [Inhabited T.mono.base.IDMeta] in
/-- Substituting free variables from an environment preserves denotation.

Requires that the environment is:
- interpretation-consistent (`hEnv`): env values denote to what `fvarVal` gives,
- locally closed (`hEnvLC`): env values have no dangling bound variables,
- well-typed (`hEnvTy`): env values are well-typed at the types given by `hEnvTy.tyMap`,
- annotated (`hAnnot`): fvar annotations in `e` match `hEnvTy.tyMap`. -/
private theorem substFvarsFromEnv_denote_preservedAt
    {env : Env T} {e : LExprM T} {τ : LMonoTy}
    {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    (h₁ : LExpr.HasTypeA Δ e τ)
    (h₂ : LExpr.HasTypeA Δ (LExpr.substFvarsFromEnv env e) τ)
    (hEnv : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env)
    (hEnvLC : ∀ (x : T.Identifier) (v : LExprM T),
      env x = some v → LExpr.lcAt 0 v = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (LExpr.substFvarsFromEnv env e) τ h₂ := by
  induction e generalizing τ Δ bvarVal with
  | const => exact denote_congr_expr (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal) (vt := vt) (he := (LExpr.substFvarsFromEnv_const _ _ _).symm) _ _
  | op => exact denote_congr_expr (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal) (vt := vt) (he := (LExpr.substFvarsFromEnv_op _ _ _ _).symm) _ _
  | bvar => exact denote_congr_expr (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal) (vt := vt) (he := (LExpr.substFvarsFromEnv_bvar _ _ _).symm) _ _
  | read m name ty =>
    cases h₁ with
    | read =>
      simp only [LExpr.substFvarsFromEnv_read_identifier] at h₂
      split at h₂
      · rename_i v henv
        simp only [LExpr.substFvarsFromEnv_read_identifier, henv]
        rw [denote_fvar]
        have ⟨ty', h_ty'⟩ := hEnvTy.cover name v henv
        have h_annot_eq : τ = ty' := hAnnot ty' h_ty'
        subst h_annot_eq
        have h_wt := hEnvTy.wt name v τ henv h_ty'
        have h_lc := hEnvLC name v henv
        rw [← hEnv name v τ henv h_wt, denote_replaceMetadata1 _ _ _ _ _ m h₂]
        exact denote_irrel_of_lcAt tcInterp opInterp fvarVal vt h_lc h_wt
          (HasTypeA_of_replaceMetadata1 m h₂) .nil bvarVal
      · rename_i henv
        simp only [LExpr.substFvarsFromEnv_read_identifier, henv]
  | abs m nm aty body ih =>
    simp only [LExpr.substFvarsFromEnv_abs] at h₂ ⊢
    cases h₁ with
    | abs h_body =>
      cases h₂ with
      | abs h_subst_body =>
        rw [denote_abs bvarVal h_body, denote_abs bvarVal h_subst_body]
        funext v
        exact ih h_body h_subst_body hAnnot
  | quant m qk nm qty tr body ih_tr ih_body =>
    simp only [LExpr.substFvarsFromEnv_quant] at h₂ ⊢
    cases h₁ with
    | quant h_tr h_body =>
      cases h₂ with
      | quant h_tr' h_subst_body =>
        exact denote_quant_congr h_body h_subst_body _ _ fun v =>
          ih_body h_body h_subst_body hAnnot.2
  | app m fn arg ih_fn ih_arg =>
    simp only [LExpr.substFvarsFromEnv_app] at h₂ ⊢
    cases h₁ with
    | app h_fn h_arg =>
      cases h₂ with
      | app h_fn' h_arg' =>
        rename_i aty₁ aty₂
        have h_fn_tp := substFvarsFromEnv_type_preserved h_fn hEnvLC hEnvTy hAnnot.1
        have h_aty_eq : LMonoTy.arrow aty₁ τ = LMonoTy.arrow aty₂ τ :=
          HasTypeA_unique h_fn_tp h_fn'
        have h_aty : aty₁ = aty₂ := by cases h_aty_eq; rfl
        subst h_aty
        rw [denote_app bvarVal h_fn h_arg,
            denote_app bvarVal h_fn' h_arg']
        rw [ih_fn h_fn h_fn' hAnnot.1, ih_arg h_arg h_arg' hAnnot.2]
  | ite m c t f ihc iht ihf =>
    simp only [LExpr.substFvarsFromEnv_ite] at h₂ ⊢
    cases h₁ with
    | ite h_c h_t h_f =>
      cases h₂ with
      | ite h_c' h_t' h_f' =>
        have ihc_eq := ihc (bvarVal := bvarVal) h_c h_c' hAnnot.1
        have iht_eq := iht (bvarVal := bvarVal) h_t h_t' hAnnot.2.1
        have ihf_eq := ihf (bvarVal := bvarVal) h_f h_f' hAnnot.2.2
        rw [denote_ite bvarVal h_c h_t h_f,
            denote_ite bvarVal h_c' h_t' h_f',
            ihc_eq, iht_eq, ihf_eq]
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.substFvarsFromEnv_eq] at h₂ ⊢
    cases h₁ with
    | eq h_1 h_2 =>
      cases h₂ with
      | eq h_1' h_2' =>
        rename_i ty₁ ty₂
        have h_1_tp := substFvarsFromEnv_type_preserved h_1 hEnvLC hEnvTy hAnnot.1
        have h_ty_eq : ty₁ = ty₂ := HasTypeA_unique h_1_tp h_1'
        subst h_ty_eq
        have ih_eq1 := ih1 (bvarVal := bvarVal) h_1 h_1' hAnnot.1
        have ih_eq2 := ih2 (bvarVal := bvarVal) h_2 h_2' hAnnot.2
        by_cases heq : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 _ h_1 =
            LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 _ h_2
        · rw [denote_eq_true bvarVal h_1 h_2 _ heq,
              denote_eq_true bvarVal h_1' h_2' _
                (by rw [← ih_eq1, ← ih_eq2]; exact heq)]
        · rw [denote_eq_false bvarVal h_1 h_2 _ heq,
              denote_eq_false bvarVal h_1' h_2' _
                (by rw [← ih_eq1, ← ih_eq2]; exact heq)]


omit [Inhabited T.mono.base.IDMeta] in
/-- Substituting free variables from an environment preserves denotation.

Requires that the environment is:
- interpretation-consistent (`hEnv`): env values denote to what `fvarVal` gives,
- locally closed (`hEnvLC`): env values have no dangling bound variables,
- well-typed (`hEnvTy`): env values are well-typed at the types given by `hEnvTy.tyMap`,
- annotated (`hAnnot`): fvar annotations in `e` match `hEnvTy.tyMap`. -/
private theorem substFvarsFromEnv_denote_preserved
    {env : Env T} {e : LExprM T} {τ : LMonoTy}
    {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    (h₁ : LExpr.HasTypeA Δ e τ)
    (h₂ : LExpr.HasTypeA Δ (LExpr.substFvarsFromEnv env e) τ)
    (hEnv : Env.InterpConsistent tcInterp opInterp env fvarVal)
    (hEnvLC : ∀ (x : T.Identifier) (v : LExprM T),
      env x = some v → LExpr.lcAt 0 v = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (LExpr.substFvarsFromEnv env e) τ h₂ :=
  substFvarsFromEnv_denote_preservedAt tcInterp opInterp fvarVal vt h₁ h₂
    (fun x e ty hx hty => hEnv vt x e ty hx hty) hEnvLC hEnvTy hAnnot

/-! ### Step relation preserves denotation -/

/-- If `e₁` steps to `e₂` under a factory `F` and environment `env`, and both are well-typed at
the same type `τ` in the context `Δ`, then they have the same denotation under every
bound-variable valuation `bvarVal` of `Δ`.

The assumptions are those of `Step.denote_preservedAt`, with `hF` in two parts:
- `hFbody`: the factory's function bodies denote consistently with `opInterp`
  (`FactoryG.BodyInterpConsistent`);
- `hFeval`: the factory's concrete evaluators denote consistently with `opInterp` on arguments
  typed in `Δ` (`FactoryG.EvalInterpConsistentIn`). -/
theorem Step.denote_preservedOpenAt
    {F : @Factory T} {env : Env T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy} {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ)
    (hstep : Step F env e₁ e₂)
    (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (h₂ : LExpr.HasTypeA Δ e₂ τ)
    (hFbody : FactoryG.BodyInterpConsistent tcInterp opInterp F)
    (hFeval : FactoryG.EvalInterpConsistentIn tcInterp opInterp F Δ)
    (hFwt : FactoryG.WellTyped F)
    (hEnv : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env)
    (hOps : OpsConsistent F e₁)
    (hOps₂ : OpsConsistent F e₂)
    (hFwf : FactoryWF F)
    (hcwf : FactoryG.ConstrWellFormed F tf)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    (htfwf : TypeFactoryWF tf)
    (hEnvLC : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → LExpr.lcAt 0 e = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e₁)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₂ τ h₂ := by
  induction hstep generalizing τ with
  | expand_fvar x e henv =>
    cases h₁ with
    | read =>
      obtain ⟨ty, hty⟩ := hEnvTy.cover x e henv
      obtain rfl : τ = ty := hAnnot ty hty
      have h_wt := hEnvTy.wt x e τ henv hty
      rw [denote_fvar, denote_replaceMetadata1, denote_irrel_of_lcAt tcInterp opInterp fvarVal vt
        (hEnvLC x e henv) _ h_wt bvarVal .nil]
      exact (hEnv x _ _ henv h_wt).symm
  | beta e1 v2 eres heq =>
    subst heq
    cases h₁
    rename_i aty htyv2 htyabs
    cases htyabs with
    | abs =>
      rename_i h_body
      rw [denote_app bvarVal (.abs h_body) htyv2, denote_abs bvarVal h_body]
      exact (denote_betaReduceK tcInterp opInterp fvarVal vt bvarVal (s := fun _ => v2)
        (fun _ => htyv2) (fun _ => rfl) e1 (Δa := []) .nil h_body h₂).symm
  | reduce_2 v1 e2 e2' hstep' ih =>
    cases h₁ with
    | app h_fn h_arg =>
      cases h₂ with
      | app h_fn' h_arg' =>
        have haty := HasTypeA_unique h_fn h_fn'
        cases haty
        rw [denote_app bvarVal h_fn h_arg, denote_app bvarVal h_fn' h_arg']
        congr 1
        rw [ih h_arg h_arg' hOps.2 hOps₂.2 hAnnot.2]
  | reduce_1 e1 e1' e2 hstep' ih =>
    cases h₁ with
    | app h_fn h_arg =>
      cases h₂ with
      | app h_fn' h_arg' =>
        have haty := HasTypeA_unique h_arg h_arg'
        subst haty
        rw [denote_app bvarVal h_fn h_arg, denote_app bvarVal h_fn' h_arg']
        congr 1
        rw [ih h_fn h_fn' hOps.1 hOps₂.1 hAnnot.1]
  | ite_reduce_then ethen eelse =>
    cases h₁ with
    | ite h_c h_t h_e =>
      rw [denote_ite bvarVal h_c h_t h_e]
      have hc : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
          (.const _ (.boolConst true)) .bool h_c = true := denote_boolConst _ _ _ _ _ _
      rw [hc]; rfl
  | ite_reduce_else ethen eelse =>
    cases h₁ with
    | ite h_c h_t h_e =>
      rw [denote_ite bvarVal h_c h_t h_e]
      have hc : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
          (.const _ (.boolConst false)) .bool h_c = false := denote_boolConst _ _ _ _ _ _
      rw [hc]; rfl
  | ite_reduce_cond econd econd' ethen eelse hstep' ih =>
    cases h₁ with
    | ite h_c h_t h_e =>
      cases h₂ with
      | ite h_c' h_t' h_e' =>
        rw [denote_ite bvarVal h_c h_t h_e, denote_ite bvarVal h_c' h_t' h_e']
        rw [ih h_c h_c' hOps.1 hOps₂.1 hAnnot.1]
  | ite_reduce_then_branch econd ethen ethen' eelse hstep' ih =>
    cases h₁ with
    | ite h_c h_t h_e =>
      cases h₂ with
      | ite h_c' h_t' h_e' =>
        rw [denote_ite bvarVal h_c h_t h_e, denote_ite bvarVal h_c' h_t' h_e']
        rw [ih h_t h_t' hOps.2.1 hOps₂.2.1 hAnnot.2.1]
  | ite_reduce_else_branch econd ethen eelse eelse' hstep' ih =>
    cases h₁ with
    | ite h_c h_t h_e =>
      cases h₂ with
      | ite h_c' h_t' h_e' =>
        rw [denote_ite bvarVal h_c h_t h_e, denote_ite bvarVal h_c' h_t' h_e']
        rw [ih h_e h_e' hOps.2.2 hOps₂.2.2 hAnnot.2.2]
  | eq_reduce_true e1 e2 heql =>
    cases h₁ with
    | eq h_1 h_2 =>
      rw [denote_eq_true bvarVal h_1 h_2 _
          (eql_true_implies_denote_eqOpen tcInterp opInterp fvarVal vt bvarVal h_1 h_2
            hOps.1 hOps.2 hFwf hcwf heql)]
      exact (denote_boolConst _ _ _ _ _ _).symm
  | eq_reduce_false e1 e2 heql =>
    cases h₁ with
    | eq h_1 h_2 =>
      rw [denote_eq_false bvarVal h_1 h_2 _
          (eql_false_implies_denote_neOpen tcInterp opInterp fvarVal vt bvarVal h_1 h_2
            hOps.1 hOps.2 hFwf hcwf htfwf heql hConstrIC)]
      exact (denote_boolConst _ _ _ _ _ _).symm
  | eq_reduce_lhs e1 e1' e2 hstep' ih =>
    cases h₁ with
    | eq h_1 h_2 =>
      cases h₂ with
      | eq h_1' h_2' =>
        have hty := HasTypeA_unique h_2 h_2'; subst hty
        have ih_eq := ih h_1 h_1' hOps.1 hOps₂.1 hAnnot.1
        by_cases heq : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 _ h_1 =
            LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 _ h_2
        · rw [denote_eq_true bvarVal h_1 h_2 _ heq,
              denote_eq_true bvarVal h_1' h_2' _ (by rw [← ih_eq]; exact heq)]
        · rw [denote_eq_false bvarVal h_1 h_2 _ heq,
              denote_eq_false bvarVal h_1' h_2' _ (by rw [← ih_eq]; exact heq)]
  | eq_reduce_rhs v1 e2 e2' hstep' ih =>
    cases h₁ with
    | eq h_1 h_2 =>
      cases h₂ with
      | eq h_1' h_2' =>
        have hty := HasTypeA_unique h_1 h_1'; subst hty
        have ih_eq := ih h_2 h_2' hOps.2 hOps₂.2 hAnnot.2
        by_cases heq : LExpr.denote tcInterp opInterp fvarVal vt bvarVal v1 _ h_1 =
            LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 _ h_2
        · rw [denote_eq_true bvarVal h_1 h_2 _ heq,
              denote_eq_true bvarVal h_1' h_2' _ (by rw [← ih_eq]; exact heq)]
        · rw [denote_eq_false bvarVal h_1 h_2 _ heq,
              denote_eq_false bvarVal h_1' h_2' _ (by rw [← ih_eq]; exact heq)]
  | abs_subst_fvars body x hfv =>
    cases h₁ with
    | abs h_body =>
      cases h₂ with
      | abs h_subst_body =>
        rw [denote_abs bvarVal h_body, denote_abs bvarVal h_subst_body]
        funext v
        exact substFvarsFromEnv_denote_preservedAt tcInterp opInterp fvarVal vt
          h_body h_subst_body hEnv hEnvLC hEnvTy hAnnot
  | quant_subst_fvars_body tr body x hfv =>
    cases h₁ with
    | quant h_tr h_body =>
      cases h₂ with
      | quant h_tr' h_subst_body =>
        exact denote_quant_congr h_body h_subst_body _ _ fun v =>
          substFvarsFromEnv_denote_preservedAt tcInterp opInterp fvarVal vt
            (bvarVal := .cons v bvarVal) h_body h_subst_body hEnv hEnvLC hEnvTy hAnnot.2
  | quant_subst_fvars_trigger tr body x hfv =>
    cases h₁ with
    | quant h_tr h_body =>
      cases h₂ with
      | quant h_tr' h_body' =>
        exact denote_quant_congr h_body h_body' _ _ fun _ => rfl
  | expand_fn e callee fnbody new_body args fn tySubst hcall hbody htySubst heq =>
    -- Step 1: Decompose the call
    obtain ⟨argTys, ty_op, m, name, h_args, hty_op, h_callee_eq, h_denote_e⟩ :=
      callOfLFunc_denoteOpen tcInterp opInterp fvarVal vt bvarVal hcall h₁
    -- Step 2: Extract from OpsConsistent
    obtain ⟨tySubst', htySubst', h_ty_op_eq⟩ := OpsConsistent_callOfLFunc hOps hcall
    rw [h_callee_eq] at htySubst htySubst'
    have htySubst'_ct := LFuncG.computeTypeSubst_of_opTypeSubst (args := args) htySubst'
    have h_tySubst_eq : tySubst' = tySubst := Option.some.inj (htySubst'_ct.symm.trans htySubst)
    subst h_tySubst_eq
    have h_ty_op_val := h_ty_op_eq m name ty_op h_callee_eq
    -- Step 3: Decompose into τ and argTys
    have h_subst_arrow := subst_mkArrow' tySubst' fn.output (fn.inputs.map Prod.snd)
    rw [h_subst_arrow] at h_ty_op_val
    rw [hty_op] at h_ty_op_val
    have h_len :
        argTys.length = ((fn.inputs.map Prod.snd).map (LMonoTy.subst tySubst')).length := by
      simp only [List.length_map]
      exact (h_args.length_eq.symm.trans (FactoryG.callOfLFunc_arity hcall)).trans
        (List.length_map _).symm
    have ⟨h_τ_eq, h_argTys_eq⟩ := LMonoTy.mkArrow'_injective h_len h_ty_op_val
    -- Step 4: Define vt'
    let vt' : TyVarVal := fun x => match tySubst'.find? x with
      | some t => LMonoTy.substTyVars vt t | none => vt x
    -- Step 5-6: Sort equalities
    have h_sorts_eq : argTys.map (LMonoTy.substTyVars vt) =
        (fn.inputs.map (fun (id, ty) => (id, LMonoTy.substTyVars vt' ty))).map Prod.snd := by
      rw [h_argTys_eq]; simp only [List.map_map (l := fn.inputs)]
      exact List.map_congr_left fun x _ => substTyVars_subst vt tySubst' x.snd
    -- Step 7: Factory consistency
    obtain ⟨_, _, _, h_callee_op, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
    rw [h_callee_eq] at h_callee_op; cases h_callee_op
    -- h_get : F[name.name]? = some fn
    have h_fn_mem_str : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
    have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
    have h_body_wt := h_fn_eq ▸ (hFwt name.name h_fn_mem_str fnbody (h_fn_eq ▸ hbody)).1
    have h_annot := h_fn_eq ▸ (hFwt name.name h_fn_mem_str fnbody (h_fn_eq ▸ hbody)).2
    have h_icb := h_fn_eq ▸ hFbody name.name h_fn_mem_str fnbody (h_fn_eq ▸ hbody)
    let bindings_vt' := fn.inputs.map (fun (id, ty) => (id, LMonoTy.substTyVars vt' ty))
    let da := denoteArgs tcInterp opInterp fvarVal vt bvarVal args argTys h_args
    have h_icb_inst := h_icb vt' fvarVal h_body_wt (HList.cast (h_fn_eq ▸ h_sorts_eq) da)
    -- Step 8: Connect the two applyArgs calls
    have h_fn_name : fn.name.name = name.name := FactoryG.getElem?_name h_get
    let inputSorts_vt' := bindings_vt'.map Prod.snd
    let fullSort_vt' := LSort.mkArrow (LMonoTy.substTyVars vt' fn.output) inputSorts_vt'
    have h_sort_connect : LMonoTy.substTyVars vt ty_op = fullSort_vt' := by
      have h_tv := h_ty_op_eq m name ty_op h_callee_eq
      rw [h_tv, substTyVars_subst vt tySubst' (fn.output.mkArrow' (fn.inputs.map Prod.snd)),
          substTyVars_mkArrow']
      congr 1
      simp only [inputSorts_vt', bindings_vt', List.map_map (l := fn.inputs)]
      rfl
    have h_ret_eq : LMonoTy.substTyVars vt' fn.output = LMonoTy.substTyVars vt τ := by
      rw [h_τ_eq]; exact (substTyVars_subst vt tySubst' fn.output).symm
    -- Step 9: Use applyArgs_cast_eq to connect h_denote_e with h_icb_inst
    have h_td : TyDenote tcInterp vt' fn.output = TyDenote tcInterp vt τ :=
      congrArg (SortDenote tcInterp) h_ret_eq
    -- Part A: denote e = cast h_td (denote vt' fnbody)
    have h_partA : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h₁ =
        cast h_td (LExpr.denote tcInterp opInterp
          (fvarVal.withArgs bindings_vt' (HList.cast h_sorts_eq da))
          vt' .nil fnbody fn.output h_body_wt) := by
      rw [h_denote_e]
      rw [← h_icb_inst, h_fn_name]
      subst hty_op
      have h := applyArgs_cast_eq
        (substTyVars_mkArrow' vt τ argTys) h_sort_connect
        h_sorts_eq h_ret_eq.symm
        (opInterp name.name (LMonoTy.substTyVars vt (τ.mkArrow' argTys))) da
      grind
    -- Part B: use denote_applyTypeSubst
    have h_applyTypeSubst_wt : LExpr.HasTypeA [] (fnbody.applyTypeSubst tySubst')
        (LMonoTy.subst tySubst' fn.output) :=
      applyTypeSubst_typeCheck tySubst' h_body_wt
    have h_td2 : TyDenote tcInterp vt (LMonoTy.subst tySubst' fn.output) =
        TyDenote tcInterp vt' fn.output := by
      rw [h_τ_eq] at h_td; exact h_td.symm
    have h_partB := denote_applyTypeSubst (tcInterp := tcInterp) (opInterp := opInterp)
      (fvarVal := fvarVal.withArgs bindings_vt' (HList.cast h_sorts_eq da))
      (rfl : vt' = fun x => match tySubst'.find? x with
        | some t => LMonoTy.substTyVars vt t | none => vt x)
      h_body_wt h_applyTypeSubst_wt h_td2
    -- Derive: cast h_td2 (denote vt (applyTypeSubst ...)) = denote vt' fnbody
    have h_partB' : cast h_td2
        (LExpr.denote tcInterp opInterp
          (fvarVal.withArgs bindings_vt' (HList.cast h_sorts_eq da)) vt .nil
          (fnbody.applyTypeSubst tySubst') (LMonoTy.subst tySubst' fn.output)
          h_applyTypeSubst_wt) =
        LExpr.denote tcInterp opInterp
          (fvarVal.withArgs bindings_vt' (HList.cast h_sorts_eq da)) vt' .nil fnbody fn.output
          h_body_wt := by
      rw [h_partB]; simp [cast_cast, cast_eq]
    rw [h_partA, ← h_partB']
    simp only [cast_cast]
    subst h_τ_eq heq
    simp only [cast_eq]
    -- The instantiated body is typed in `[]`, so it is locally closed; move its denotation
    -- from `[]` to `Δ` (`denote_irrel_of_lcAt`)
    have h_lc := HasTypeA_nil_lcAt h_applyTypeSubst_wt
    have h_wtΔ : LExpr.HasTypeA Δ (fnbody.applyTypeSubst tySubst')
        (LMonoTy.subst tySubst' fn.output) := HasTypeA_weaken h_applyTypeSubst_wt h_lc
    rw [denote_irrel_of_lcAt tcInterp opInterp _ vt h_lc h_applyTypeSubst_wt h_wtΔ .nil bvarVal]
    -- Part C: use substFvarsLifting_denote
    have h_arity := FactoryG.callOfLFunc_arity hcall
    have h_keys_len : fn.inputs.keys.length = args.length := by
      rw [ListMap.keys_eq_map_fst]; exact (List.length_map _).trans h_arity.symm
    have h_zip_fst : (fn.inputs.keys.zip args).map Prod.fst = fn.inputs.keys :=
      zip_map_fst_eq _ _ h_keys_len
    have h_zip_snd : (fn.inputs.keys.zip args).map Prod.snd = args :=
      zip_map_snd_eq _ _ h_keys_len
    have h_keys : (fn.inputs.keys.zip args).map Prod.fst = bindings_vt'.map Prod.fst := by
      rw [h_zip_fst]
      simp only [bindings_vt', ListMap.keys_eq_map_fst, List.map_map (l := fn.inputs)]
      rfl
    have h_len : (fn.inputs.keys.zip args).length = bindings_vt'.length := by
      simp [List.length_zip, h_keys_len, bindings_vt']; grind
    have h_tys_len : argTys.length = (fn.inputs.keys.zip args).length := by
      rw [List.length_zip, h_keys_len, Nat.min_self]; grind
    have h_wt :
        List.Rel₂ (LExpr.HasTypeA Δ) ((fn.inputs.keys.zip args).map Prod.snd) argTys := by
      rw [h_zip_snd]; exact h_args
    have h_denotes : HList.cast h_sorts_eq da = HList.cast h_sorts_eq.symm.symm
        (denoteArgs tcInterp opInterp fvarVal vt bvarVal
          ((fn.inputs.keys.zip args).map Prod.snd) argTys h_wt) := by
      simp [h_zip_snd]; grind
    have h_annot_subst : fvars_annotated_by
        ((fn.inputs.keys.zip args).map Prod.fst |>.zip argTys)
        (fnbody.applyTypeSubst tySubst') := by
      rw [h_zip_fst, ListMap.keys_eq_map_fst, h_argTys_eq]
      have h_map_eq : (fn.inputs.map Prod.fst).zip
            (List.map (LMonoTy.subst tySubst') (fn.inputs.map Prod.snd)) =
          fn.inputs.map (fun (k, v) => (k, LMonoTy.subst tySubst' v)) := by
        rw [List.map_map (l := fn.inputs)]
        induction fn.inputs with
        | nil => rfl
        | cons h t ih => simp [ih]
      rw [h_map_eq]
      exact applyTypeSubst_fvars_annotated h_annot
    symm
    exact substFvarsLifting_denote tcInterp opInterp fvarVal vt
      bvarVal h_wtΔ h₂
      (HList.cast h_sorts_eq da)
      h_keys h_len h_tys_len h_sorts_eq.symm h_wt h_denotes h_annot_subst
  | eval_fn e callee e' args fn denotefn hcall heval hresult =>
    rename_i step_md
    -- Step 1: Decompose the call
    obtain ⟨argTys, ty_op, md, name, h_args, hty_op, h_callee_eq, h_denote_e⟩ :=
      callOfLFunc_denoteOpen tcInterp opInterp fvarVal vt bvarVal hcall h₁
    -- Step 2: Extract tySubst from OpsConsistent
    obtain ⟨tySubst, htySubst, h_ty_op_eq⟩ := OpsConsistent_callOfLFunc hOps hcall
    -- Step 3: Derive τ = subst tySubst fn.output and argTys = instInputTys
    have h_ty_op_val := h_ty_op_eq md name ty_op h_callee_eq
    have h_subst_arrow := subst_mkArrow' tySubst fn.output (fn.inputs.map Prod.snd)
    rw [h_subst_arrow] at h_ty_op_val
    rw [hty_op] at h_ty_op_val
    have h_len :
        argTys.length = ((fn.inputs.map Prod.snd).map (LMonoTy.subst tySubst)).length := by
      simp only [List.length_map]
      exact (h_args.length_eq.symm.trans (FactoryG.callOfLFunc_arity hcall)).trans
        (List.length_map _).symm
    have ⟨h_τ_eq, h_argTys_eq⟩ := LMonoTy.mkArrow'_injective h_len h_ty_op_val
    -- Step 4: Get the evaluator's consistency in `Δ` from `hFeval`
    obtain ⟨_, _, _, h_callee_op, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
    rw [h_callee_eq] at h_callee_op; cases h_callee_op
    have h_fn_mem_str : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
    have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
    have h_ice := h_fn_eq ▸ hFeval name.name h_fn_mem_str denotefn (h_fn_eq ▸ heval)
    -- Step 5: Instantiate it
    subst h_τ_eq h_argTys_eq
    rw [h_callee_eq, hty_op] at hresult
    have h_ceval := hresult.symm
    have h_ice_inst := h_ice vt fvarVal bvarVal step_md tySubst args e' h_ceval
      (fun a ha => (OpsConsistent_callOfLFunc_args hOps hcall a ha).ctorsIn)
      hOps₂.ctorsIn h_args h₂
    -- Step 6-7: Connect and conclude
    have h_fn_name : fn.name.name = name.name := FactoryG.getElem?_name h_get
    rw [h_denote_e, h_ice_inst, h_fn_name]
    congr 1
    subst hty_op
    grind

/-- If `e₁` steps to `e₂` under a factory `F` and environment `env`, and both
are well-typed at the same type `τ`, then they have the same denotation.

Assumptions:
- `hF`: the factory's function bodies denote consistently with `opInterp`.
- `hFwt`: the factory's function bodies are well-typed.
- `hEnv`: environment values denote consistently with `fvarVal`.
- `hOps`: every op referenced in `e₁` has a corresponding factory entry.
- `hOps₂`: the same operator consistency for `e₂`, needed because the constants of a concrete
  evaluator's result must be `ctorsIn` in `F`.
- `hFwf`: the factory is well-formed (arities, types match declarations).
- `hcwf`: constructor declarations in `F` are well-formed w.r.t. `tf`.
- `hConstrIC`: constructor interpretations are consistent with `tcInterp`/`opInterp`.
- `htfwf`: the type factory is well-formed.
- `hEnvLC`: environment values are locally closed (no dangling bound variables).
- `hEnvTy`: environment values are well-typed (type map, consistency, coverage).
- `hAnnot`: free variable annotations in `e₁` match `hEnvTy.tyMap`. -/
theorem Step.denote_preservedAt
    {F : @Factory T} {env : Env T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hstep : Step F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (h₂ : LExpr.HasTypeA [] e₂ τ)
    (hF : FactoryG.InterpConsistent tcInterp opInterp F)
    (hFwt : FactoryG.WellTyped F)
    (hEnv : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env)
    (hOps : OpsConsistent F e₁)
    (hOps₂ : OpsConsistent F e₂)
    (hFwf : FactoryWF F)
    (hcwf : FactoryG.ConstrWellFormed F tf)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    (htfwf : TypeFactoryWF tf)
    (hEnvLC : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → LExpr.lcAt 0 e = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e₁)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ h₂ :=
  Step.denote_preservedOpenAt tcInterp opInterp fvarVal vt .nil hstep h₁ h₂ hF.1
    (FactoryG.InterpConsistent.evalIn_nil tcInterp opInterp hF) hFwt
    hEnv hOps hOps₂ hFwf hcwf hConstrIC htfwf hEnvLC hEnvTy hAnnot

/-- If `e₁` steps to `e₂` under a factory `F` and environment `env`, and both
are well-typed at the same type `τ`, then they have the same denotation.

Assumptions:
- `hF`: the factory's function bodies denote consistently with `opInterp`.
- `hFwt`: the factory's function bodies are well-typed.
- `hEnv`: environment values denote consistently with `fvarVal`.
- `hOps`: every op referenced in `e₁` has a corresponding factory entry.
- `hOps₂`: the same operator consistency for `e₂`, needed because the constants of a concrete
  evaluator's result must be `ctorsIn` in `F`.
- `hFwf`: the factory is well-formed (arities, types match declarations).
- `hcwf`: constructor declarations in `F` are well-formed w.r.t. `tf`.
- `hConstrIC`: constructor interpretations are consistent with `tcInterp`/`opInterp`.
- `htfwf`: the type factory is well-formed.
- `hEnvLC`: environment values are locally closed (no dangling bound variables).
- `hEnvTy`: environment values are well-typed (type map, consistency, coverage).
- `hAnnot`: free variable annotations in `e₁` match `hEnvTy.tyMap`. -/
theorem Step.denote_preserved
    {F : @Factory T} {env : Env T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hstep : Step F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (h₂ : LExpr.HasTypeA [] e₂ τ)
    (hF : FactoryG.InterpConsistent tcInterp opInterp F)
    (hFwt : FactoryG.WellTyped F)
    (hEnv : Env.InterpConsistent tcInterp opInterp env fvarVal)
    (hOps : OpsConsistent F e₁)
    (hOps₂ : OpsConsistent F e₂)
    (hFwf : FactoryWF F)
    (hcwf : FactoryG.ConstrWellFormed F tf)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    (htfwf : TypeFactoryWF tf)
    (hEnvLC : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → LExpr.lcAt 0 e = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e₁)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ h₂ :=
  Step.denote_preservedAt tcInterp opInterp fvarVal vt hstep h₁ h₂ hF hFwt
    (fun x e ty hx hty => hEnv vt x e ty hx hty) hOps hOps₂ hFwf hcwf hConstrIC htfwf hEnvLC hEnvTy
    hAnnot

/-- A single step preserves well-typedness in the context `Δ`, when the factory's function bodies
are well-typed (`hFwt`) and every concrete evaluator, called at an instance of its function's type
on `OpsConsistent` arguments well-typed in `Δ` at the instantiated input types, returns a result
well-typed in `Δ` at the instantiated output type (`hFeval`). The expression is `OpsConsistent`
(`hOps`), the environment's values are locally closed (`hEnvLC`) and typed by a type map
(`hEnvTy`), and the free-variable annotations of the expression agree with that map (`hAnnot`). -/
theorem Step.type_preservedOpenWith
    {F : @Factory T} {env : Env T} {Δ : List LMonoTy}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hstep : Step F env e₁ e₂)
    (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (hFwt : FactoryG.WellTyped F)
    (hFeval : ∀ (f : String), (hf : f ∈ F) → ∀ ceval, (F[f]).concreteEval = some ceval →
      ∀ (md : T.Metadata) (args : List (LExprM T)) (result : LExprM T) (tySubst : Subst),
        ceval md (some ((F[f]).instTy tySubst)) args = some result →
        (∀ a ∈ args, OpsConsistent F a) →
        List.Rel₂ (LExpr.HasTypeA Δ) args
          ((F[f]).inputs.map Prod.snd |>.map (LMonoTy.subst tySubst)) →
        LExpr.HasTypeA Δ result (LMonoTy.subst tySubst (F[f]).output))
    (hOps : OpsConsistent F e₁)
    (hEnvLC : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → LExpr.lcAt 0 e = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e₁)
    : LExpr.HasTypeA Δ e₂ τ := by
  induction hstep generalizing τ with
  | expand_fvar x e henv =>
    cases h₁ with
    | read =>
      have ⟨ty, hty⟩ := hEnvTy.cover x e henv
      have hty_eq : τ = ty := hAnnot ty hty
      subst hty_eq
      exact HasTypeA_replaceMetadata1 _
        (HasTypeA_weaken (hEnvTy.wt x e τ henv hty) (hEnvLC x e henv))
  | beta e1 v2 eres heq =>
    subst heq
    have ⟨aty, h_fn, h_arg⟩ := HasTypeA.app_inv h₁
    cases h_fn with
    | abs h_body =>
      exact LExpr.HasTypeA_betaReduceK (s := fun _ => v2) (fun _ => h_arg) h_body [] rfl
  | reduce_2 e1 e2 e2' hstep ih =>
    have ⟨aty, h_fn, h_arg⟩ := HasTypeA.app_inv h₁
    have h_arg' : LExpr.HasTypeA Δ e2' aty :=
      ih h_arg hOps.2 hAnnot.2
    exact .app h_fn h_arg'
  | reduce_1 e1 e1' e2 hstep ih =>
    have ⟨aty, h_fn, h_arg⟩ := HasTypeA.app_inv h₁
    have h_fn' : LExpr.HasTypeA Δ e1' (.arrow aty τ) :=
      ih h_fn hOps.1 hAnnot.1
    exact .app h_fn' h_arg
  | ite_reduce_then ethen eelse =>
    have ⟨_, h_t, _⟩ := HasTypeA.ite_inv h₁
    exact h_t
  | ite_reduce_else ethen eelse =>
    have ⟨_, _, h_e⟩ := HasTypeA.ite_inv h₁
    exact h_e
  | ite_reduce_cond econd econd' ethen eelse hstep ih =>
    have ⟨h_c, h_t, h_e⟩ := HasTypeA.ite_inv h₁
    have h_c' : LExpr.HasTypeA Δ econd' .bool :=
      ih h_c hOps.1 hAnnot.1
    exact .ite h_c' h_t h_e
  | ite_reduce_then_branch econd ethen ethen' eelse hstep ih =>
    have ⟨h_c, h_t, h_e⟩ := HasTypeA.ite_inv h₁
    have h_t' : LExpr.HasTypeA Δ ethen' τ :=
      ih h_t hOps.2.1 hAnnot.2.1
    exact .ite h_c h_t' h_e
  | ite_reduce_else_branch econd ethen eelse eelse' hstep ih =>
    have ⟨h_c, h_t, h_e⟩ := HasTypeA.ite_inv h₁
    have h_e' : LExpr.HasTypeA Δ eelse' τ :=
      ih h_e hOps.2.2 hAnnot.2.2
    exact .ite h_c h_t h_e'
  | eq_reduce_true e1 e2 heql =>
    have ⟨_, h_τ, _, _⟩ := HasTypeA.eq_inv h₁
    subst h_τ; exact .const rfl
  | eq_reduce_false e1 e2 heql =>
    have ⟨_, h_τ, _, _⟩ := HasTypeA.eq_inv h₁
    subst h_τ; exact .const rfl
  | eq_reduce_lhs e1 e1' e2 hstep ih =>
    have ⟨eqty, h_τ, h_1, h_2⟩ := HasTypeA.eq_inv h₁
    subst h_τ
    have h_1' : LExpr.HasTypeA Δ e1' eqty :=
      ih h_1 hOps.1 hAnnot.1
    exact .eq h_1' h_2
  | eq_reduce_rhs e1 e2 e2' hstep ih =>
    have ⟨eqty, h_τ, h_1, h_2⟩ := HasTypeA.eq_inv h₁
    subst h_τ
    have h_2' : LExpr.HasTypeA Δ e2' eqty :=
      ih h_2 hOps.2 hAnnot.2
    exact .eq h_1 h_2'
  | expand_fn e callee fnbody new_body args fn tySubst hcall hbody htysubst heq =>
    subst heq
    -- Get tySubst' from OpsConsistent, then unify with tySubst
    obtain ⟨tySubst', htySubst', h_ty_op_eq⟩ := OpsConsistent_callOfLFunc hOps hcall
    have h_ts_eq : tySubst' = tySubst := by
      have h_ct := LFuncG.computeTypeSubst_of_opTypeSubst (args := args) htySubst'
      rw [h_ct] at htysubst; cases htysubst; rfl
    subst h_ts_eq
    -- Get argTys and callee info from typing
    obtain ⟨argTys, ty_op, md, name, h_callee_eq, h_args, hty_op, _⟩ :=
      callOfLFunc_output_typeOpen hcall h₁
    have h_ty_op_val := h_ty_op_eq md name ty_op h_callee_eq
    have h_subst_arrow := subst_mkArrow' tySubst' fn.output (fn.inputs.map Prod.snd)
    rw [h_subst_arrow] at h_ty_op_val
    rw [hty_op] at h_ty_op_val
    have h_len : argTys.length = ((fn.inputs.map Prod.snd).map (LMonoTy.subst tySubst')).length := by
      simp only [List.length_map]
      exact (h_args.length_eq.symm.trans (FactoryG.callOfLFunc_arity hcall)).trans (List.length_map _).symm
    have ⟨h_τ_eq, h_argTys_eq⟩ := LMonoTy.mkArrow'_injective h_len h_ty_op_val
    subst h_τ_eq h_argTys_eq
    -- Get body typing from FactoryG.WellTyped
    obtain ⟨_, _, _, h_callee_op, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
    rw [h_callee_eq] at h_callee_op; cases h_callee_op
    have h_fn_mem : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
    have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
    have ⟨h_body_wt, h_body_annot⟩ := h_fn_eq ▸ hFwt name.name h_fn_mem fnbody (h_fn_eq ▸ hbody)
    -- applyTypeSubst preserves typing
    have h_applyTypeSubst_wt0 := applyTypeSubst_typeCheck tySubst' h_body_wt
    have h_applyTypeSubst_wt : LExpr.HasTypeA Δ (fnbody.applyTypeSubst tySubst')
        (LMonoTy.subst tySubst' fn.output) :=
      HasTypeA_weaken h_applyTypeSubst_wt0 (HasTypeA_nil_lcAt h_applyTypeSubst_wt0)
    -- Annotation after applyTypeSubst
    have h_annot_subst := applyTypeSubst_fvars_annotated (S := tySubst') h_body_annot
    have h_map_eq : fn.inputs.map (fun (k, v) => (k, LMonoTy.subst tySubst' v)) =
        (fn.inputs.map Prod.fst).zip (fn.inputs.map Prod.snd |>.map (LMonoTy.subst tySubst')) := by
      rw [List.map_map (l := fn.inputs)]; induction fn.inputs with
      | nil => rfl
      | cons h t ih => simp [ih]
    rw [h_map_eq] at h_annot_subst
    -- Connect bindings structure
    have h_arity := FactoryG.callOfLFunc_arity hcall
    have h_keys_len : fn.inputs.keys.length = args.length := by
      rw [ListMap.keys_eq_map_fst]; exact (List.length_map _).trans h_arity.symm
    have h_zip_fst : (fn.inputs.keys.zip args).map Prod.fst = fn.inputs.keys :=
      zip_map_fst_eq _ _ h_keys_len
    have h_zip_snd : (fn.inputs.keys.zip args).map Prod.snd = args :=
      zip_map_snd_eq _ _ h_keys_len
    -- Rel₂ for bindings
    have h_wt_bindings : List.Rel₂ (LExpr.HasTypeA Δ)
        ((fn.inputs.keys.zip args).map Prod.snd)
        (fn.inputs.map Prod.snd |>.map (LMonoTy.subst tySubst')) := by
      rw [h_zip_snd]; exact h_args
    -- Annotation matches
    have h_annot_match : fvars_annotated_by
        ((fn.inputs.keys.zip args).map Prod.fst |>.zip
          (fn.inputs.map Prod.snd |>.map (LMonoTy.subst tySubst')))
        (fnbody.applyTypeSubst tySubst') := by
      rw [h_zip_fst, ListMap.keys_eq_map_fst]; exact h_annot_subst
    exact substFvarsLifting_typeCheck h_wt_bindings h_annot_match h_applyTypeSubst_wt
  | eval_fn e callee e' args fn denotefn hcall heval hresult =>
    -- Get tySubst from OpsConsistent
    obtain ⟨tySubst, htySubst, h_ty_op_eq⟩ := OpsConsistent_callOfLFunc hOps hcall
    -- Get argTys and callee info from typing
    obtain ⟨argTys, ty_op, md, name, h_callee_eq, h_args, hty_op, _⟩ :=
      callOfLFunc_output_typeOpen hcall h₁
    have h_ty_op_val := h_ty_op_eq md name ty_op h_callee_eq
    have h_subst_arrow := subst_mkArrow' tySubst fn.output (fn.inputs.map Prod.snd)
    rw [h_subst_arrow] at h_ty_op_val
    rw [hty_op] at h_ty_op_val
    have h_len : argTys.length = ((fn.inputs.map Prod.snd).map (LMonoTy.subst tySubst)).length := by
      simp only [List.length_map]
      exact (h_args.length_eq.symm.trans (FactoryG.callOfLFunc_arity hcall)).trans (List.length_map _).symm
    have ⟨h_τ_eq, h_argTys_eq⟩ := LMonoTy.mkArrow'_injective h_len h_ty_op_val
    subst h_τ_eq h_argTys_eq
    -- Get fn membership
    obtain ⟨_, _, _, h_callee_op, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
    rw [h_callee_eq] at h_callee_op; cases h_callee_op
    have h_fn_mem : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
    have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
    rw [h_callee_eq, hty_op] at hresult
    subst h_fn_eq
    exact hFeval name.name h_fn_mem denotefn heval _ args e' tySubst hresult.symm
      (OpsConsistent_callOfLFunc_args hOps hcall) h_args
  | abs_subst_fvars body x hfv =>
    cases h₁ with
    | abs h_body =>
      apply LExpr.HasTypeA.abs
      exact substFvarsFromEnv_type_preserved h_body hEnvLC hEnvTy hAnnot
  | quant_subst_fvars_body tr body x hfv =>
    cases h₁ with
    | quant h_tr h_body =>
      have ⟨h_annot_tr, h_annot_body⟩ := hAnnot
      exact LExpr.HasTypeA.quant h_tr
        (substFvarsFromEnv_type_preserved h_body hEnvLC hEnvTy h_annot_body)
  | quant_subst_fvars_trigger tr body x hfv =>
    cases h₁ with
    | quant h_tr h_body =>
      have ⟨h_annot_tr, h_annot_body⟩ := hAnnot
      exact LExpr.HasTypeA.quant
        (substFvarsFromEnv_type_preserved h_tr hEnvLC hEnvTy h_annot_tr)
        h_body

/-- A single step preserves well-typedness, when the factory's function bodies are well-typed
(`hFwt`) and every concrete evaluator, called at an instance of its function's type on
`OpsConsistent` arguments well-typed at the instantiated input types, returns a result
well-typed at the instantiated output type (`hFeval`). The expression is `OpsConsistent`
(`hOps`), the environment's values are locally closed (`hEnvLC`) and typed by a type map
(`hEnvTy`), and the free-variable annotations of the expression agree with that map (`hAnnot`). -/
theorem Step.type_preservedWith
    {F : @Factory T} {env : Env T}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hstep : Step F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (hFwt : FactoryG.WellTyped F)
    (hFeval : ∀ (f : String), (hf : f ∈ F) → ∀ ceval, (F[f]).concreteEval = some ceval →
      ∀ (md : T.Metadata) (args : List (LExprM T)) (result : LExprM T) (tySubst : Subst),
        ceval md (some ((F[f]).instTy tySubst)) args = some result →
        (∀ a ∈ args, OpsConsistent F a) →
        List.Rel₂ (LExpr.HasTypeA []) args
          ((F[f]).inputs.map Prod.snd |>.map (LMonoTy.subst tySubst)) →
        LExpr.HasTypeA [] result (LMonoTy.subst tySubst (F[f]).output))
    (hOps : OpsConsistent F e₁)
    (hEnvLC : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → LExpr.lcAt 0 e = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e₁)
    : LExpr.HasTypeA [] e₂ τ :=
  Step.type_preservedOpenWith hstep h₁ hFwt hFeval hOps hEnvLC hEnvTy hAnnot

/-- A single step preserves well-typedness.

Assumptions:
- `hFwt`: factory function bodies are well-typed.
- `hFeval`: factory concrete evaluators produce well-typed results.
- `hOps`: every op referenced in `e₁` has a corresponding factory entry.
- `hFwf`: the factory is well-formed (arities, types match declarations).
- `hEnvLC`: environment values are locally closed.
- `hEnvTy`: environment values are well-typed (type map, consistency, coverage).
- `hAnnot`: free variable annotations in `e₁` match `hEnvTy.tyMap`. -/
theorem Step.type_preserved
    {F : @Factory T} {env : Env T}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hstep : Step F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (hFwt : FactoryG.WellTyped F)
    (hFeval : FactoryG.EvalWellTyped F)
    (hOps : OpsConsistent F e₁)
    (hEnvLC : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → LExpr.lcAt 0 e = true)
    (hEnvTy : Env.Typed env)
    (hAnnot : fvars_annotated_by hEnvTy.tyMap e₁)
    : LExpr.HasTypeA [] e₂ τ :=
  Step.type_preservedWith hstep h₁ hFwt
    (fun f hf ceval hc md args result tySubst hr _ hargs =>
      hFeval f hf ceval hc md args result tySubst hr hargs)
    hOps hEnvLC hEnvTy hAnnot

omit [Inhabited T.mono.base.IDMeta] [DecidableEq T.IDMeta] in
/-- `substFvarsFromEnv` preserves `fvars_annotated_by`, provided all environment
values satisfy `fvars_annotated_by`. -/
private theorem substFvarsFromEnv_fvars_annotated [DecidableEq T.IDMeta]
    {e : LExprM T}
    {env : Env T} {tyMap : Map T.Identifier LMonoTy}
    (h : fvars_annotated_by tyMap e)
    (hEnvAnnot : ∀ (x : T.Identifier) (v : LExprM T), env x = some v → fvars_annotated_by tyMap v)
    : fvars_annotated_by tyMap (LExpr.substFvarsFromEnv env e) := by
  induction e with
  | const m c => rw [LExpr.substFvarsFromEnv_const]; exact h
  | bvar m i => rw [LExpr.substFvarsFromEnv_bvar]; exact h
  | op m o ty => rw [LExpr.substFvarsFromEnv_op]; exact h
  | read m name ty =>
    simp only [LExpr.substFvarsFromEnv_read_identifier]
    cases henv : env name with
    | none => exact h
    | some v => exact fvars_annotated_by_replaceMetadata1 m (hEnvAnnot name v henv)
  | abs m nm ty body ih =>
    simp only [LExpr.substFvarsFromEnv_abs]
    exact ih h
  | quant m qk nm ty tr body ih_tr ih_body =>
    simp only [LExpr.substFvarsFromEnv_quant]
    simp only [fvars_annotated_by] at h ⊢
    exact ⟨ih_tr h.1, ih_body h.2⟩
  | app m fn arg ih_fn ih_arg =>
    simp only [LExpr.substFvarsFromEnv_app]
    simp only [fvars_annotated_by] at h ⊢
    exact ⟨ih_fn h.1, ih_arg h.2⟩
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.substFvarsFromEnv_eq]
    simp only [fvars_annotated_by] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | ite m c t f ihc iht ihf =>
    simp only [LExpr.substFvarsFromEnv_ite]
    simp only [fvars_annotated_by] at h ⊢
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩

omit [Inhabited T.mono.base.IDMeta] [DecidableEq T.IDMeta] in
/-- `substFvarsFromEnv` preserves `OpsConsistent`, provided all environment
values satisfy `OpsConsistent`. -/
private theorem substFvarsFromEnv_OpsConsistent
    {F : @Factory T} {e : LExprM T}
    {env : Env T}
    (hOps : OpsConsistent F e)
    (hEnvOps : ∀ (x : T.Identifier) (v : LExprM T), env x = some v → OpsConsistent F v)
    : OpsConsistent F (LExpr.substFvarsFromEnv env e) := by
  induction e with
  | const m c => rw [LExpr.substFvarsFromEnv_const]; exact hOps
  | bvar m i => rw [LExpr.substFvarsFromEnv_bvar]; exact hOps
  | op m o ty => rw [LExpr.substFvarsFromEnv_op]; exact hOps
  | read m name ty =>
    simp only [LExpr.substFvarsFromEnv_read_identifier]
    cases henv : env name with
    | none => exact hOps
    | some v => exact OpsConsistent_replaceMetadata1 m (hEnvOps name v henv)
  | abs m nm ty body ih =>
    simp only [LExpr.substFvarsFromEnv_abs, OpsConsistent]
    exact ih hOps
  | quant m qk nm ty tr body ih_tr ih_body =>
    simp only [LExpr.substFvarsFromEnv_quant, OpsConsistent]
    exact ⟨ih_tr hOps.1, ih_body hOps.2⟩
  | app m fn arg ih_fn ih_arg =>
    simp only [LExpr.substFvarsFromEnv_app, OpsConsistent]
    exact ⟨ih_fn hOps.1, ih_arg hOps.2⟩
  | ite m c t f ihc iht ihf =>
    simp only [LExpr.substFvarsFromEnv_ite, OpsConsistent]
    exact ⟨ihc hOps.1, iht hOps.2.1, ihf hOps.2.2⟩
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.substFvarsFromEnv_eq, OpsConsistent]
    exact ⟨ih1 hOps.1, ih2 hOps.2⟩

/-- A single step preserves `OpsConsistent`, when function bodies are `OpsConsistent` at the
type substitutions inlining computes (`FactoryG.BodyOpsConsistentOn`) and every evaluation of a
call the step rule `eval_fn` performs keeps `OpsConsistent` (`hFEvalOps`): for an
`OpsConsistent` call `e` of `fn` with callee `callee` and arguments `args`, a result `e'` of
`fn`'s concrete evaluator at `callee`'s operator type is `OpsConsistent`. -/
theorem Step.OpsConsistent_preservedWith
    {F : @Factory T} {env : Env T}
    {e₁ e₂ : LExprM T}
    (hstep : Step F env e₁ e₂)
    (hOps : OpsConsistent F e₁)
    (hEnvOps : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → OpsConsistent F e)
    (hFBodyOps : FactoryG.BodyOpsConsistentOn F)
    (hFEvalOps : ∀ (e callee e' : LExprM T) args fn ceval (md : T.Metadata),
      F.callOfLFunc e = some (callee, args, fn) → fn.concreteEval = some ceval →
      some e' = ceval md callee.opTy? args → OpsConsistent F e → OpsConsistent F e')
    : OpsConsistent F e₂ := by
  induction hstep with
  | expand_fvar x e henv => exact OpsConsistent_replaceMetadata1 _ (hEnvOps x e henv)
  | beta e1 v2 eres heq =>
    subst heq
    simp only [LExpr.betaReduce, LExpr.betaReduceWith]
    exact OpsConsistent_betaReduceK hOps.1 (fun _ => hOps.2)
  | reduce_1 e1 e1' e2 hstep ih =>
    exact ⟨ih hOps.1, hOps.2⟩
  | reduce_2 e1 e2 e2' hstep ih =>
    exact ⟨hOps.1, ih hOps.2⟩
  | ite_reduce_then ethen eelse =>
    exact hOps.2.1
  | ite_reduce_else ethen eelse =>
    exact hOps.2.2
  | ite_reduce_cond econd econd' ethen eelse hstep ih =>
    exact ⟨ih hOps.1, hOps.2.1, hOps.2.2⟩
  | ite_reduce_then_branch econd ethen ethen' eelse hstep ih =>
    exact ⟨hOps.1, ih hOps.2.1, hOps.2.2⟩
  | ite_reduce_else_branch econd ethen eelse eelse' hstep ih =>
    exact ⟨hOps.1, hOps.2.1, ih hOps.2.2⟩
  | eq_reduce_true e1 e2 heql =>
    trivial
  | eq_reduce_false e1 e2 heql =>
    trivial
  | eq_reduce_lhs e1 e1' e2 hstep ih =>
    exact ⟨ih hOps.1, hOps.2⟩
  | eq_reduce_rhs e1 e2 e2' hstep ih =>
    exact ⟨hOps.1, ih hOps.2⟩
  | expand_fn e callee fnbody new_body args fn tySubst hcall hbody htysubst heq =>
    subst heq
    -- Get fn membership and name
    obtain ⟨md, name, ty_callee, h_callee_op, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
    have h_fn_mem : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
    have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
    -- Body satisfies OpsConsistent after applyTypeSubst
    have h_body_eq : (F[name.name]).body = some fnbody := by rw [h_fn_eq]; exact hbody
    have h_body_ops : OpsConsistent F (fnbody.applyTypeSubst tySubst) :=
      hFBodyOps name.name h_fn_mem fnbody callee args tySubst h_body_eq
        (by rw [h_fn_eq]; exact htysubst)
    -- Args satisfy OpsConsistent
    have h_args_ops : ∀ a ∈ args, OpsConsistent F a :=
      OpsConsistent_callOfLFunc_args hOps hcall
    -- substFvarsLifting preserves OpsConsistent
    have h_sm_ops : ∀ k v, Map.find? (fn.inputs.keys.zip args) k = some v → OpsConsistent F v := by
      intro k v hfind
      have h_mem := Map.find?_mem _ _ _ hfind
      have h_in_args : v ∈ args := (List.of_mem_zip h_mem).2
      exact h_args_ops v h_in_args
    exact OpsConsistent_substFvarsLifting h_body_ops h_sm_ops
  | eval_fn e callee e' args fn denotefn hcall heval hresult =>
    exact hFEvalOps e callee e' args fn denotefn _ hcall heval hresult hOps
  | abs_subst_fvars body x hfv =>
    exact substFvarsFromEnv_OpsConsistent hOps hEnvOps
  | quant_subst_fvars_body tr body x hfv =>
    exact ⟨hOps.1, substFvarsFromEnv_OpsConsistent hOps.2 hEnvOps⟩
  | quant_subst_fvars_trigger tr body x hfv =>
    exact ⟨substFvarsFromEnv_OpsConsistent hOps.1 hEnvOps, hOps.2⟩

/-- A single step preserves `OpsConsistent`, when function bodies are `OpsConsistent` at the
type substitutions inlining computes (`FactoryG.BodyOpsConsistentOn`) and the factory's concrete
evaluators return `OpsConsistent` results on `OpsConsistent` arguments
(`FactoryG.EvalOpsConsistentOn`). -/
theorem Step.OpsConsistent_preservedOn
    {F : @Factory T} {env : Env T}
    {e₁ e₂ : LExprM T}
    (hstep : Step F env e₁ e₂)
    (hOps : OpsConsistent F e₁)
    (hEnvOps : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → OpsConsistent F e)
    (hFBodyOps : FactoryG.BodyOpsConsistentOn F)
    (hFEvalOps : FactoryG.EvalOpsConsistentOn F)
    : OpsConsistent F e₂ :=
  Step.OpsConsistent_preservedWith hstep hOps hEnvOps hFBodyOps
    fun _ _ e' args fn ceval _ hcall heval hresult hOpsE => by
      obtain ⟨_, name, _, _, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
      have h_fn_mem : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
      have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
      exact hFEvalOps name.name h_fn_mem ceval _ _ args e' (h_fn_eq ▸ heval) hresult
        (OpsConsistent_callOfLFunc_args hOpsE hcall)

/-- A single step preserves `OpsConsistent`. -/
theorem Step.OpsConsistent_preserved
    {F : @Factory T} {env : Env T}
    {e₁ e₂ : LExprM T}
    (hstep : Step F env e₁ e₂)
    (hOps : OpsConsistent F e₁)
    (hEnvOps : ∀ (x : T.Identifier) (e : LExprM T), env x = some e → OpsConsistent F e)
    (hFBodyOps : FactoryG.BodyOpsConsistent F)
    (hFEvalOps : FactoryG.EvalOpsConsistent F)
    : OpsConsistent F e₂ :=
  Step.OpsConsistent_preservedOn hstep hOps hEnvOps hFBodyOps.on hFEvalOps.on

/-- A single step preserves `fvars_annotated_by`, when inlined function bodies are annotated
(`FactoryG.BodyInlineAnnotated`) and the factory's concrete evaluators return annotated results on
annotated arguments (`FactoryG.EvalAnnotatedOn`). -/
theorem Step.fvars_annotated_preservedOn
    {F : @Factory T} {env : Env T} {tyMap : Map T.Identifier LMonoTy}
    {e₁ e₂ : LExprM T}
    (hstep : Step F env e₁ e₂)
    (hAnnot : fvars_annotated_by tyMap e₁)
    (hEnvAnnot : ∀ (x : T.Identifier) (e : LExprM T), env x = some e →
        fvars_annotated_by tyMap e)
    (hFBodyAnnot : FactoryG.BodyInlineAnnotated F tyMap)
    (hFEvalAnnot : FactoryG.EvalAnnotatedOn F tyMap)
    : fvars_annotated_by tyMap e₂ := by
  induction hstep with
  | expand_fvar x e henv => exact fvars_annotated_by_replaceMetadata1 _ (hEnvAnnot x e henv)
  | beta e1 v2 eres heq =>
    subst heq
    simp only [LExpr.betaReduce, LExpr.betaReduceWith]
    exact fvars_annotated_by_betaReduceK hAnnot.1 (fun _ => hAnnot.2)
  | reduce_1 e1 e1' e2 hstep ih => exact ⟨ih hAnnot.1, hAnnot.2⟩
  | reduce_2 e1 e2 e2' hstep ih => exact ⟨hAnnot.1, ih hAnnot.2⟩
  | ite_reduce_then ethen eelse => exact hAnnot.2.1
  | ite_reduce_else ethen eelse => exact hAnnot.2.2
  | ite_reduce_cond econd econd' ethen eelse hstep ih =>
    exact ⟨ih hAnnot.1, hAnnot.2.1, hAnnot.2.2⟩
  | ite_reduce_then_branch econd ethen ethen' eelse hstep ih =>
    exact ⟨hAnnot.1, ih hAnnot.2.1, hAnnot.2.2⟩
  | ite_reduce_else_branch econd ethen eelse eelse' hstep ih =>
    exact ⟨hAnnot.1, hAnnot.2.1, ih hAnnot.2.2⟩
  | eq_reduce_true e1 e2 heql => trivial
  | eq_reduce_false e1 e2 heql => trivial
  | eq_reduce_lhs e1 e1' e2 hstep ih => exact ⟨ih hAnnot.1, hAnnot.2⟩
  | eq_reduce_rhs e1 e2 e2' hstep ih => exact ⟨hAnnot.1, ih hAnnot.2⟩
  | expand_fn e callee fnbody new_body args fn tySubst hcall hbody htysubst heq =>
    subst heq
    obtain ⟨_, name, _, _, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
    have h_fn_mem : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
    have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
    have h := hFBodyAnnot name.name h_fn_mem fnbody tySubst args (by rw [h_fn_eq]; exact hbody)
      (by rw [h_fn_eq]; exact FactoryG.callOfLFunc_arity hcall)
      (fvars_annotated_by_callOfLFunc_args hAnnot hcall)
    rwa [h_fn_eq] at h
  | eval_fn e callee e' args fn denotefn hcall heval hresult =>
    obtain ⟨_, name, _, _, h_get⟩ := FactoryG.callOfLFunc_getElem? hcall
    have h_fn_mem : name.name ∈ F := FactoryG.getElem?_some_implies_mem h_get
    have h_fn_eq : F[name.name] = fn := FactoryG.getElem?_some_getElem h_get
    have h_eval_eq : (F[name.name]).concreteEval = some denotefn := by rw [h_fn_eq]; exact heval
    exact hFEvalAnnot name.name h_fn_mem denotefn _ _ args e' h_eval_eq hresult
      (fvars_annotated_by_callOfLFunc_args hAnnot hcall)
  | abs_subst_fvars body x hfv =>
    exact substFvarsFromEnv_fvars_annotated hAnnot hEnvAnnot
  | quant_subst_fvars_body tr body x hfv =>
    exact ⟨hAnnot.1, substFvarsFromEnv_fvars_annotated hAnnot.2 hEnvAnnot⟩
  | quant_subst_fvars_trigger tr body x hfv =>
    exact ⟨substFvarsFromEnv_fvars_annotated hAnnot.1 hEnvAnnot, hAnnot.2⟩

/-- A single step preserves `fvars_annotated_by`. -/
theorem Step.fvars_annotated_preserved
    {F : @Factory T} {env : Env T} {tyMap : Map T.Identifier LMonoTy}
    {e₁ e₂ : LExprM T}
    (hstep : Step F env e₁ e₂)
    (hAnnot : fvars_annotated_by tyMap e₁)
    (hEnvAnnot : ∀ (x : T.Identifier) (e : LExprM T), env x = some e →
        fvars_annotated_by tyMap e)
    (hFBodyAnnot : FactoryG.BodyAnnotated F tyMap)
    (hFEvalAnnot : FactoryG.EvalAnnotated F tyMap)
    : fvars_annotated_by tyMap e₂ :=
  Step.fvars_annotated_preservedOn hstep hAnnot hEnvAnnot hFBodyAnnot.inline hFEvalAnnot.on

/-- Multi-step preservation in the context `Δ`: `StepStar` preserves `HasTypeA` in `Δ`,
`OpsConsistent` and `fvars_annotated_by` under `FactoryG.StepWFIn`: the conditions of
`FactoryG.StepWFOn`, with concrete evaluators that preserve well-typedness in `Δ`. -/
theorem StepStar.type_preservedOpenOn
    {F : @Factory T} {env : Env T} {Δ : List LMonoTy}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hsteps : StepStar F env e₁ e₂)
    (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWFIn F hEnvWF.typed.tyMap Δ)
    (hOps : OpsConsistent F e₁)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e₁)
    : LExpr.HasTypeA Δ e₂ τ ∧ OpsConsistent F e₂ ∧ fvars_annotated_by hEnvWF.typed.tyMap e₂ := by
  induction hsteps with
  | refl => exact ⟨h₁, hOps, hAnnot⟩
  | step x y z hstep hrest ih =>
    exact ih (Step.type_preservedOpenWith hstep h₁ hFWF.wt
        (fun f hf c hc md a r s he _ ha => hFWF.evalWt f hf c hc md a r s he ha)
        hOps hEnvWF.lc hEnvWF.typed hAnnot)
      (Step.OpsConsistent_preservedOn hstep hOps hEnvWF.ops hFWF.bodyOps hFWF.evalOps)
      (Step.fvars_annotated_preservedOn hstep hAnnot hEnvWF.annot hFWF.bodyAnnot hFWF.evalAnnot)

/-- Multi-step version of `Step.type_preserved`, `Step.OpsConsistent_preservedOn` and
`Step.fvars_annotated_preservedOn`: `StepStar` preserves `HasTypeA`, `OpsConsistent` and
`fvars_annotated_by` under `FactoryG.StepWFOn`. -/
theorem StepStar.type_preservedOn
    {F : @Factory T} {env : Env T}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hsteps : StepStar F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWFOn F hEnvWF.typed.tyMap)
    (hOps : OpsConsistent F e₁)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e₁)
    : LExpr.HasTypeA [] e₂ τ ∧ OpsConsistent F e₂ ∧ fvars_annotated_by hEnvWF.typed.tyMap e₂ :=
  StepStar.type_preservedOpenOn hsteps h₁ hEnvWF hFWF.toIn_nil hOps hAnnot

/-- Multi-step version of `Step.denote_preservedOpenAt`: if `e₁` reduces to `e₂` and both are
well-typed at `τ` in the context `Δ`, they have the same denotation at `vt` under every
bound-variable valuation `bvarVal` of `Δ`, when the environment is consistent with `fvarVal` at
`vt`, the factory meets `FactoryG.StepWFIn` in `Δ`, its function bodies denote consistently with
`opInterp` (`FactoryG.BodyInterpConsistent`), and its concrete evaluators denote consistently with
`opInterp` on expressions typed in `Δ` (`FactoryG.EvalInterpConsistentIn`). -/
theorem StepStar.denote_preservedOpenAt
    {F : @Factory T} {env : Env T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy} {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ)
    (hsteps : StepStar F env e₁ e₂)
    (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (h₂ : LExpr.HasTypeA Δ e₂ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWFIn F hEnvWF.typed.tyMap Δ)
    (hFacWF : FactoryG.WF F tf)
    (hFbody : FactoryG.BodyInterpConsistent tcInterp opInterp F)
    (hFeval : FactoryG.EvalInterpConsistentIn tcInterp opInterp F Δ)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    (hEnv : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env)
    (hOps : OpsConsistent F e₁)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e₁)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e₂ τ h₂ := by
  induction hsteps with
  | refl => rfl
  | step x y z hstep hrest ih =>
    have h_mid := Step.type_preservedOpenWith hstep h₁ hFWF.wt
      (fun f hf c hc md a r s he _ ha => hFWF.evalWt f hf c hc md a r s he ha)
      hOps hEnvWF.lc hEnvWF.typed hAnnot
    have hOps_mid :=
      Step.OpsConsistent_preservedOn hstep hOps hEnvWF.ops hFWF.bodyOps hFWF.evalOps
    have h_step_eq := Step.denote_preservedOpenAt tcInterp opInterp fvarVal vt bvarVal hstep h₁
      h_mid hFbody hFeval hFWF.wt hEnv hOps hOps_mid hFacWF.factoryWF hFacWF.constrWF hConstrIC
      hFacWF.tfWF hEnvWF.lc hEnvWF.typed hAnnot
    exact h_step_eq.trans (ih h_mid h₂ hOps_mid
      (Step.fvars_annotated_preservedOn hstep hAnnot hEnvWF.annot
        hFWF.bodyAnnot hFWF.evalAnnot))

/-- Multi-step version of `Step.denote_preservedAt`: if `e₁` reduces to `e₂` and both are
well-typed at `τ`, they have the same denotation at `vt`, when the environment is consistent with
`fvarVal` at `vt` and the factory meets `FactoryG.StepWFOn`. -/
theorem StepStar.denote_preservedAt
    {F : @Factory T} {env : Env T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hsteps : StepStar F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (h₂ : LExpr.HasTypeA [] e₂ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWFOn F hEnvWF.typed.tyMap)
    (hFacWF : FactoryG.WF F tf)
    (hF : FactoryG.InterpConsistent tcInterp opInterp F)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    (hEnv : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env)
    (hOps : OpsConsistent F e₁)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e₁)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ h₂ :=
  StepStar.denote_preservedOpenAt tcInterp opInterp fvarVal vt .nil hsteps h₁ h₂ hEnvWF
    hFWF.toIn_nil hFacWF hF.1 (FactoryG.InterpConsistent.evalIn_nil tcInterp opInterp hF) hConstrIC
    hEnv hOps hAnnot

/-- Multi-step version: `HasTypeA` is preserved by `StepStar`.

Assumptions:
- `hEnvWF`: environment well-formedness (local closure, typing, annotations, ops).
- `hFWF`: factory well-formedness for step preservation (body typing, eval typing, etc.).
- `hOps`: every op referenced in `e₁` has a corresponding factory entry.
- `hAnnot`: free variable annotations in `e₁` match the environment type map. -/
theorem StepStar.type_preserved
    {F : @Factory T} {env : Env T}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hsteps : StepStar F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWF F hEnvWF.typed.tyMap)
    (hOps : OpsConsistent F e₁)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e₁)
    : LExpr.HasTypeA [] e₂ τ :=
  (StepStar.type_preservedOn hsteps h₁ hEnvWF hFWF.toOn hOps hAnnot).1

/-- Multi-step version: if `e₁` reduces to `e₂` in zero or more steps, and
both are well-typed at `τ`, they have the same denotation.

Assumptions:
- `hEnvWF`: environment well-formedness (local closure, typing, annotations, ops).
- `hFWF`: factory well-formedness for step preservation (body typing, eval typing, etc.).
- `hFacWF`: factory and type-factory well-formedness.
- `hIC`: interpretation consistency (factory bodies and environment values denote correctly).
- `hOps`: every op referenced in `e₁` has a corresponding factory entry.
- `hAnnot`: free variable annotations in `e₁` match the environment type map. -/
theorem StepStar.denote_preserved
    {F : @Factory T} {env : Env T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hsteps : StepStar F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (h₂ : LExpr.HasTypeA [] e₂ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWF F hEnvWF.typed.tyMap)
    (hFacWF : FactoryG.WF F tf)
    (hIC : InterpConsistent tcInterp opInterp fvarVal F env)
    (hOps : OpsConsistent F e₁)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e₁)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ h₂ :=
  StepStar.denote_preservedAt tcInterp opInterp fvarVal vt hsteps h₁ h₂ hEnvWF hFWF.toOn hFacWF
    hIC.factory hIC.constr (fun x e ty hx hty => hIC.env vt x e ty hx hty) hOps hAnnot

/-- Corollary of `StepStar.denote_preserved` that requires no assumptions
on`e₂`. It derives the typing proof for `e₂` via `StepStar.type_preserved`. -/
theorem StepStar.denote_preserved'
    {F : @Factory T} {env : Env T} {tf : @TypeFactory T.IDMeta}
    {e₁ e₂ : LExprM T} {τ : LMonoTy}
    (hsteps : StepStar F env e₁ e₂)
    (h₁ : LExpr.HasTypeA [] e₁ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWF F hEnvWF.typed.tyMap)
    (hFacWF : FactoryG.WF F tf)
    (hIC : InterpConsistent tcInterp opInterp fvarVal F env)
    (hOps : OpsConsistent F e₁)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e₁)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e₁ τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ
        (StepStar.type_preserved hsteps h₁ hEnvWF hFWF hOps hAnnot) :=
  StepStar.denote_preserved tcInterp opInterp fvarVal vt hsteps h₁
    (StepStar.type_preserved hsteps h₁ hEnvWF hFWF hOps hAnnot)
    hEnvWF hFWF hFacWF hIC hOps hAnnot

end

section
variable [DecidableEq T.IDMeta]

/-- **Evaluator soundness in an open context.** If `e₂` is the result of `LExpr.eval` on `e`,
`e` is well-typed at `τ` in the context `Δ`, and the environment is consistent with `fvarVal` at
`vt`, then `e₂` is well-typed at `τ` in `Δ` and has the denotation of `e` at `vt` under every
bound-variable valuation `bvarVal` of `Δ`, under the conditions of `eval_denote_soundAt` with two
changes: the factory meets `FactoryG.StepWFIn` in `Δ`, and `hF` is replaced by function bodies that
denote consistently with `opInterp` (`FactoryG.BodyInterpConsistent`) and concrete evaluators that
do so on expressions typed in `Δ` (`FactoryG.EvalInterpConsistentIn`). -/
theorem eval_denote_soundOpenAt
    [DecidableEq T.Metadata] [Inhabited T.IDMeta]
    [Std.ToFormat T.Metadata] [Std.ToFormat T.IDMeta]
    [Traceable LExpr.EvalProvenance T.Metadata]
    {F : @Factory T} {env : Env T} {e : LExprM T} {τ : LMonoTy} {n : Nat}
    {tf : @TypeFactory T.IDMeta} {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ)
    (h₁ : LExpr.HasTypeA Δ e τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWFIn F hEnvWF.typed.tyMap Δ)
    (hFacWF : FactoryG.WF F tf)
    (hFbody : FactoryG.BodyInterpConsistent tcInterp opInterp F)
    (hFeval : FactoryG.EvalInterpConsistentIn tcInterp opInterp F Δ)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    (hEnv : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env)
    (hOps : OpsConsistent F e)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e)
    : ∃ h₂ : LExpr.HasTypeA Δ (LExpr.eval n F env e).fst τ,
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h₁ =
        LExpr.denote tcInterp opInterp fvarVal vt bvarVal (LExpr.eval n F env e).fst τ h₂ := by
  obtain ⟨e', hsteps, h_erase⟩ := eval_StepStar F env e _ n hFacWF.factoryWF rfl
  have h_ty_e' := (StepStar.type_preservedOpenOn hsteps h₁ hEnvWF hFWF hOps hAnnot).1
  have h₂ : LExpr.HasTypeA Δ (LExpr.eval n F env e).fst τ := by
    rw [LExpr.HasTypeA_iff_typeCheck, replaceMetadata_typeCheck (fun _ => ()),
      ← LExpr.eraseMetadata, ← h_erase, LExpr.eraseMetadata, ← replaceMetadata_typeCheck,
      ← LExpr.HasTypeA_iff_typeCheck]
    exact h_ty_e'
  refine ⟨h₂, ?_⟩
  rw [StepStar.denote_preservedOpenAt tcInterp opInterp fvarVal vt bvarVal hsteps h₁ h_ty_e'
    hEnvWF hFWF hFacWF hFbody hFeval hConstrIC hEnv hOps hAnnot,
    denote_replaceMetadata tcInterp opInterp fvarVal vt bvarVal (fun _ => ()) h_ty_e',
    denote_replaceMetadata tcInterp opInterp fvarVal vt bvarVal (fun _ => ()) h₂]
  congr 1

/-- **Evaluator soundness at one type-variable valuation.** If `e₂` is the result of `LExpr.eval`
on `e`, `e` is well-typed at `τ`, and the environment is consistent with `fvarVal` at `vt`, then
`e₂` is well-typed at `τ` and has the denotation of `e` at `vt`, under a factory satisfying
`FactoryG.StepWFOn` and `FactoryG.WF` and interpretations consistent with it. -/
theorem eval_denote_soundAt
    [DecidableEq T.Metadata] [Inhabited T.IDMeta]
    [Std.ToFormat T.Metadata] [Std.ToFormat T.IDMeta]
    [Traceable LExpr.EvalProvenance T.Metadata]
    {F : @Factory T} {env : Env T} {e : LExprM T} {τ : LMonoTy} {n : Nat}
    {tf : @TypeFactory T.IDMeta}
    (h₁ : LExpr.HasTypeA [] e τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWFOn F hEnvWF.typed.tyMap)
    (hFacWF : FactoryG.WF F tf)
    (hF : FactoryG.InterpConsistent tcInterp opInterp F)
    (hConstrIC : ConstrInterpConsistent tcInterp opInterp F)
    (hEnv : Env.InterpConsistentAt tcInterp opInterp fvarVal vt env)
    (hOps : OpsConsistent F e)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e)
    : ∃ h₂ : LExpr.HasTypeA [] (LExpr.eval n F env e).fst τ,
      LExpr.denote tcInterp opInterp fvarVal vt .nil e τ h₁ =
        LExpr.denote tcInterp opInterp fvarVal vt .nil (LExpr.eval n F env e).fst τ h₂ :=
  eval_denote_soundOpenAt tcInterp opInterp fvarVal vt .nil h₁ hEnvWF hFWF.toIn_nil hFacWF hF.1
    (FactoryG.InterpConsistent.evalIn_nil tcInterp opInterp hF) hConstrIC hEnv hOps hAnnot

/-- Soundness of the evaluator w.r.t. denotational semantics: if `e₂ = eval n σ e`
and both `e` and `e₂` are well-typed at `τ`, then `denote e = denote e₂`.
This is a simple composition of `eval_StepStar` and `StepStar.denote_preserved`.
-/
theorem eval_denote_sound
    [DecidableEq T.Metadata] [Inhabited T.IDMeta]
    [Std.ToFormat T.Metadata] [Std.ToFormat T.IDMeta]
    [Traceable LExpr.EvalProvenance T.Metadata]
    {F : @Factory T} {env : Env T} {e e₂ : LExprM T} {τ : LMonoTy} {n : Nat}
    {tf : @TypeFactory T.IDMeta}
    (hEval : e₂ = (LExpr.eval n F env e).fst)
    (h₁ : LExpr.HasTypeA [] e τ)
    (h₂ : LExpr.HasTypeA [] e₂ τ)
    (hEnvWF : Env.StepWF F env)
    (hFWF : FactoryG.StepWF F hEnvWF.typed.tyMap)
    (hFacWF : FactoryG.WF F tf)
    (hIC : InterpConsistent tcInterp opInterp fvarVal F env)
    (hOps : OpsConsistent F e)
    (hAnnot : fvars_annotated_by hEnvWF.typed.tyMap e)
    : LExpr.denote tcInterp opInterp fvarVal vt .nil e τ h₁ =
      LExpr.denote tcInterp opInterp fvarVal vt .nil e₂ τ h₂ := by
  subst hEval
  obtain ⟨_, h⟩ := eval_denote_soundAt tcInterp opInterp fvarVal vt (n := n) h₁ hEnvWF hFWF.toOn
    hFacWF hIC.factory hIC.constr (fun x e ty hx hty => hIC.env vt x e ty hx hty) hOps hAnnot
  exact h

end

end Lambda
