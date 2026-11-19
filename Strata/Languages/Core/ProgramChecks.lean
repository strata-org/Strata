/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.DL.Lambda.LExprType
public import Strata.DL.Lambda.LExprWF
public import Strata.Util.ListUtils

/-! # Whether function inlining may unfold a function (`inlineableB`) -/

public section

namespace Core.ProgramChecks

open Lambda

/-- Whether every type annotation of `e` is ground, so that no type substitution changes `e`. -/
@[expose] def groundAnnotsB (e : LExpr CoreLParams.mono) : Bool :=
  LExpr.allUserProvidedTypes e (fun t => (LMonoTy.freeVars t).isEmpty)

/-- Whether every free variable of `e` is annotated, with the type `tyMap` gives it if it
    gives one. -/
@[expose] def fvarsAnnotatedB (tyMap : Map CoreLParams.Identifier LMonoTy) :
    LExpr CoreLParams.mono → Bool
  | .fvar _ name (some ty) =>
    match Map.find? tyMap name with
    | some ty' => decide (ty = ty')
    | none => true
  | .fvar _ _ none => false
  | .app _ f a => fvarsAnnotatedB tyMap f && fvarsAnnotatedB tyMap a
  | .abs _ _ _ b => fvarsAnnotatedB tyMap b
  | .ite _ c t f => fvarsAnnotatedB tyMap c && fvarsAnnotatedB tyMap t && fvarsAnnotatedB tyMap f
  | .eq _ a b => fvarsAnnotatedB tyMap a && fvarsAnnotatedB tyMap b
  | .quant _ _ _ _ tr b => fvarsAnnotatedB tyMap tr && fvarsAnnotatedB tyMap b
  | _ => true

/-- Whether every operator of `e` that names a function `look` finds is annotated with the
    instance of the function's type that `LFunc.opTypeSubst` computes. -/
@[expose] def opsAgreeB (look : String → Option (LFunc CoreLParams)) : LExpr CoreLParams.mono → Bool
  | e@(.op _ name ty) =>
    match look name.name with
    | some fn =>
      match LFunc.opTypeSubst fn e, ty with
      | some S, some ty_op =>
        decide (ty_op = (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)).subst S)
      | _, _ => false
    | none => true
  | .app _ f a => opsAgreeB look f && opsAgreeB look a
  | .abs _ _ _ b => opsAgreeB look b
  | .ite _ c t f => opsAgreeB look c && opsAgreeB look t && opsAgreeB look f
  | .eq _ a b => opsAgreeB look a && opsAgreeB look b
  | .quant _ _ _ _ tr b => opsAgreeB look tr && opsAgreeB look b
  | _ => true

/-- Whether a program function satisfies, in the factory `F`, what evaluating soundly asks
    of it: it is well formed (`LFuncWF`), not a constructor, and its
    body is typed at its output, annotated, ground, and consistent with `F`'s signatures. -/
@[expose] def funcEvalSoundB (F : Lambda.Factory CoreLParams) (f : Function) : Bool :=
  !f.isConstr &&
  decide ((f.inputs.map (·.1.name)).Nodup) && decide f.typeArgs.Nodup &&
  f.inputs.values.all (fun ty => (LMonoTy.freeVars ty).all (· ∈ f.typeArgs)) &&
  (LMonoTy.freeVars f.output).all (· ∈ f.typeArgs) &&
  f.preconditions.all (fun pc =>
    ((LExpr.freeVars pc.expr).map (·.1.name)).all (· ∈ f.inputs.map (·.1.name))) &&
  f.typeArgs.all (fun ta => !genTyPrefix.toList.isPrefixOf ta.toList) &&
  f.body.all (fun b =>
    ((LExpr.freeVars b).map (·.1.name)).all (· ∈ f.inputs.map (·.1.name)) &&
    LExpr.typeCheck [] b == some f.output && fvarsAnnotatedB f.inputs b && fvarsAnnotatedB [] b &&
    groundAnnotsB b && opsAgreeB (F[·]?) b)

/-- **Whether inlining may unfold `f`**, over the factory `F` of the functions before it: `f`
    is monomorphic and passes `funcEvalSoundB F`, so that evaluating a call agrees with the
    function's meaning. -/
@[expose] def inlineableB (F : Lambda.Factory CoreLParams) (f : Function) : Bool :=
  f.typeArgs.isEmpty && funcEvalSoundB F f

end Core.ProgramChecks

end -- public section
