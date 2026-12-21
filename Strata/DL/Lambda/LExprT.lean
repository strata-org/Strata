/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all Strata.DL.Lambda.LExprWFProps

public import Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprWF
import Strata.DL.Lambda.LTyUnifyProps

/-! ## Type Inference Transform for Lambda Expressions.

Type inference that transforms `LExpr` to annotated `LExprT`. `LExprT` is very
similar to `LExpr`, except that we mandate every constructor's annotation with
an inferred (mono)type.
-/

---------------------------------------------------------------------

namespace Lambda

open Std (ToFormat Format format)
open LTy
open Strata.Util (HMap HMaps)

public section

variable {T : LExprParams} [ToString T.IDMeta] [DecidableEq T.IDMeta] [Hashable T.IDMeta] [ToFormat T.IDMeta] [HasGen T.IDMeta] [ToFormat (LFunc T)]

abbrev LExprT (T : LExprParamsT) :=
  LExprId (LExprParamsT.typed T)

/-- Typed expressions of Core-style parameters, with the identifier type written without
projections through the parameter structure. -/
abbrev LExprTM (T : LExprParams) : Type :=
  LExpr (LExprParamsT.typed T.mono) (Identifier T.IDMeta)

partial def LExprT.format {T : LExprParamsT} [ToFormat T.base.IDMeta] (et : LExprT T) : Std.Format :=
  match et with
  | .const m c => f!"(#{c} : {m.type})"
  | .op m o _ => f!"(~{o} : {m.type})"
  | .bvar m i => f!"(%{i} : {m.type})"
  | .read m x _ => f!"({x} : {m.type})"
  | .abs m _ _ e => f!"((λ {LExprT.format e}) : {m.type})"
  | .quant m .all _ _ _ e => f!"(∀({m.type}) {LExprT.format e})"
  | .quant m .exist _ _ _ e => f!"(∃({m.type}) {LExprT.format e})"
  | .app m e1 e2 => f!"({LExprT.format e1} {LExprT.format e2}) : {m.type})"
  | .ite m c t f => f!"(if {LExprT.format c} then \
                            {LExprT.format t} else \
                            {LExprT.format f}) : {m.type})"
  | .eq m e1 e2 => f!"({LExprT.format e1} == {LExprT.format e2}) : {m.type})"

instance (priority := high) {T : LExprParamsT} [ToFormat T.base.IDMeta] : ToFormat (LExprT T) where
  format := LExprT.format

-- More specific instance that matches when the metadata is explicitly Typed
instance (priority := high) {M : Type} {IDMeta : Type} [ToFormat IDMeta] : ToFormat (LExprId ⟨⟨Typed M, IDMeta⟩, LMonoTy⟩) where
  format e := LExprT.format (T := ⟨⟨M, IDMeta⟩, LMonoTy⟩) e

---------------------------------------------------------------------

namespace LExpr

/--
Obtain the monotype from `LExprT e`.
-/
def toLMonoTy {T : LExprParamsT} {L : Type} (e : LExpr (LExprParamsT.typed T) L) : LMonoTy :=
  match e with
  | .const m _ | .op m _ _ | .bvar m _ | .read m _ _
  | .app m _ _ | .abs m _ _ _ | .ite m _ _ _ | .eq m _ _ => m.type
  | .quant _ _ _ _ _ _ => LMonoTy.bool

/--
Convert a typed `LExprT` back to an `LExpr`:
- Strip the type annotation from metadata for all sub-expressions.
- Set the optional type annotation field (not in metadata) to the type
  previously stored in metadata for `.op`, `.read`, `.abs`, and `.quant`.
  Any pre-existing optional annotation is overwritten unconditionally.
-/
@[expose] def unresolved {T : LExprParamsT} {L : Type} (e : LExpr (LExprParamsT.typed T) L) : LExpr T.base.mono L :=
  match e with
  | .const m c => .const m.underlying c
  | .op m o _ => .op m.underlying o (some m.type)
  | .bvar m b => .bvar m.underlying b
  | .read m f _ => .read m.underlying f (some m.type)
  | .app m e1 e2 =>
    .app m.underlying e1.unresolved e2.unresolved
  | .abs m name t e =>
    match m.type.isArrow with
    | some (aty, _) => .abs m.underlying name (some aty) e.unresolved
    | none => .abs m.underlying name t e.unresolved
  -- Since quantifiers are bools, the type stored in their
  -- metadata is the type of the argument
  | .quant m qk name _ tr e => .quant m.underlying qk name (some m.type) tr.unresolved e.unresolved
  | .ite m c t f => .ite m.underlying c.unresolved t.unresolved f.unresolved
  | .eq m e1 e2 => .eq m.underlying e1.unresolved e2.unresolved


/--
Apply type substitution `S` to `LExpr e`.
This is for metadata-stored types.
To change user-defined types, use applyTypeSubst
-/
def applySubstT (e : LExprTM T) (S : Subst) : LExprTM T :=
  LExpr.replaceMetadata (T:=T.mono.typed) (NewMetadata:=T.mono.typed.base.Metadata) e <|
    fun ⟨m, ty⟩ =>
      let ty := LMonoTy.subst S ty
      ⟨m, ty⟩


/--
This function turns some free variables into bound variables to build an
abstraction, given its body. `varCloseT k x e` keeps track of the number `k`
of abstractions that have passed by; it replaces all `(.read x)` with
`(.bvar k)` in an `LExprT e`.

Also see `LExpr.varClose` for an analogous function for `LExpr`s.
-/
protected def varCloseT (k : Nat) (x : T.Identifier) (e : (LExprTM T)) : (LExprTM T) :=
  match e with
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m y yty => if (x == y) then (.bvar m k)
                                else (.read m y yty)
  | .abs m name ty e' => .abs m name ty (.varCloseT (k + 1) x e')
  | .quant m qk name ty tr' e' => .quant m qk name ty (.varCloseT (k + 1) x tr') (.varCloseT (k + 1) x e')
  | .app m e1 e2 => .app m (.varCloseT k x e1) (.varCloseT k x e2)
  | .ite m c t e => .ite m (.varCloseT k x c) (.varCloseT k x t) (.varCloseT k x e)
  | .eq m e1 e2 => .eq m (.varCloseT k x e1) (.varCloseT k x e2)

---------------------------------------------------------------------

/--
Generate a fresh identifier `xv` for a bound variable, outside both the context
and `avoid` (the free variables of the binder's body). Use the type annotation
`ty` if present, otherwise generate a fresh type variable. Add `xv` along with
its type to the type context.
-/
def typeBoundVar (C: LContext T) (Env : TEnv T.IDMeta) (ty : Option LMonoTy)
    (avoid : List T.Identifier) :
  Except Format (T.Identifier × LMonoTy × TEnv T.IDMeta) := do
  let (xv, Env) ← liftGenEnv (HasGen.genVar avoid) Env
  let (xty, Env) ← match ty with
    | some bty =>
      let ans := LMonoTy.instantiateWithCheck bty C Env
      match ans with
      | .error e => .error e
      | .ok (bty, Env) => .ok (bty, Env)
    | none =>
      let (xtyid, Env) ← TEnv.genTyVar Env
      let xty := (LMonoTy.ftvar xtyid)
      .ok (xty, Env)
  let Env := Env.addInNewestContext (HMap.single xv (.forAll [] xty))
  return (xv, xty, Env)

/-- Infer the type of `.read x fty`. -/
def inferFVar (C: LContext T) (Env : TEnv T.IDMeta) (x : T.Identifier) (fty : Option LMonoTy) :
  Except Format (LMonoTy × (TEnv T.IDMeta)) :=
  match Env.context.types.find? x with
  | none => .error f!"Cannot find this fvar in the context! \
                      {x}"
  | some ty => do
    let (ty, Env) ← LTy.instantiateWithCheck ty C Env
    match fty with
    | none => .ok (ty, Env)
    | some fty =>
      let (fty, Env) ← LMonoTy.instantiateWithCheck fty C Env
      let S ← Constraints.unify [(fty, ty)] Env.stateSubstInfo |>.mapError format
      .ok (ty, TEnv.updateSubst Env S)

/--
Infer the type of `.const c cty`. Here, we use the term "constant" in the same
sense as "literal".

For now, we have built-in support for booleans, integers, and strings. Note that
`LExpr` is extensible in the sense that support for new constants can be added
in the `Factory`, where a 0-ary function could be used to stand in for a
constant. However, pragmatically, we may want to incorporate first-class support
for some kinds of constants, especially for types with really large or infinite
members (e.g., bitvectors, natural numbers, etc.). `.const` is the place to do
that.

A constant containing a datatype value (`LConst.hasData`) is rejected: no source program
contains one.
-/
def inferConst (C: LContext T) (Env : TEnv T.IDMeta) (c : LConst) :
  Except Format (LMonoTy × (TEnv T.IDMeta)) :=
  if C.knownTypes.containsName c.tyName && c.wt &&
      (c.isPrimitive || c.ty.knownInstance C.knownTypes) && !c.hasData then
    .ok (c.ty, Env)
  else .error (if c.hasData then
                f!"The literal {c} contains a datatype value, which only the evaluator \
                  builds."
              else if !c.wt then
                f!"Ill-typed literal: an element of {c} does not have the sort its \
                  literal declares."
              else if C.knownTypes.containsName c.tyName then
                f!"The type {c.ty} of the literal {c} uses a type constructor that is \
                  not registered in the known types.\n\
                  Known Types: {C.knownTypes}"
              else c.tyNameFormat ++ f!" are not registered in the known types.\n\
                Don't know how to interpret the following constant:\n\
                {c}\n\
                Known Types: {C.knownTypes}")

def resolveAux (C: LContext T) (Env : TEnv T.IDMeta) (e : LExprM T) :
    Except Format (LExprTM T × TEnv T.IDMeta) :=
  open LTy.Syntax in do
  match e with
  | .const m c =>
    let (ty, Env) ← inferConst C Env c
    .ok (.const ⟨m, ty⟩ c, Env)
  | .op m o oty =>
    /- Infer the type of an operation `.op o oty`, where an operation is defined in
      the factory. -/
    let (ty, Env) ← do
      match C.functions[o.name]? with
      | none =>
        .error f!"Function names: {toString $ C.functions.getFunctionNames} Cannot infer the type of this operation: \
                  `{o}`"
      | some func => do
          -- `LFuncG.type` below will also catch any ill-formed functions (e.g.,
          -- where there are duplicates in the formals, etc.).
          let type ← func.type
          let (ty, Env) ← LTy.instantiateWithCheck type C Env
          match oty with
          | none => .ok (ty, Env)
          | some oty =>
            let (oty, Env) ← LMonoTy.instantiateWithCheck oty C Env
            let S ← Constraints.unify [(ty, oty)] Env.stateSubstInfo |>.mapError format
            .ok (ty, TEnv.updateSubst Env S)
    .ok (.op ⟨m, ty⟩ o (.some ty), Env)

  | .bvar _ _ => .error f!"Cannot infer the type of this bvar: {e}"
  | .read m x fty =>
    let (ty, Env) ← inferFVar C Env x fty
    .ok (.read ⟨m, ty⟩ x ty, Env)

  | .app m e1 e2   =>
    let (e1t, Env) ← resolveAux C Env e1
    let ty1 := e1t.toLMonoTy
    let (e2t, Env) ← resolveAux C Env e2
    let ty2 := e2t.toLMonoTy
    -- `freshty` is the type variable whose identifier is `fresh_name`. It denotes
    -- the type of `(.app e1 e2)`.
    let (fresh_name, Env) ← TEnv.genTyVar Env
    let freshty := (.ftvar fresh_name)
    -- `ty1` must be of the form `ty2 → freshty`.
    let constraints := [(ty1, (.tcons "arrow" [ty2, freshty]))]
    let S ← Constraints.unify constraints Env.stateSubstInfo |>.mapError format
    let mty := LMonoTy.subst S.subst freshty
    -- `freshty` can now be safely removed from the substitution list.
    have hWF : SubstWF (HMaps.remove S.subst fresh_name) := by
      apply SubstWF_of_remove fresh_name S.isWF
    let S := { S with subst := S.subst.remove fresh_name, isWF := hWF }
    .ok (.app ⟨m, mty⟩ e1t e2t, TEnv.updateSubst Env S)

  | .abs m name bty e    =>
    -- Generate a fresh expression variable to stand in for the bound variable,
    -- outside the free variables of `e` so that opening `e` captures none of them.
    -- For the bound variable, use type annotation if present. Otherwise,
    -- generate a fresh type variable.
    let (xv, xty, Env) ← typeBoundVar C Env bty (e.freeVars.map (·.1))
    -- Construct `e'` from `e`, where the bound variable has been replaced by
    -- `xv`.
    let e' := LExpr.varOpen 0 (xv, some xty) e
    have He'_size: (varOpen 0 (xv, some xty) e).sizeOf < 2 + e.sizeOf := by
      rw [varOpen_sizeOf]
      omega
    let (et, Env) ← resolveAux C Env e'
    let etclosed := .varCloseT 0 xv et
    let ety := etclosed.toLMonoTy
    let mty := LMonoTy.subst Env.stateSubstInfo.subst (.tcons "arrow" [xty, ety])
    -- Safe to erase fresh variable from context after closing the expressions.
    -- Note that we don't erase `xty` (if it was a fresh type variable) from the substitution
    -- list because it may occur in `etclosed`, which hasn't undergone a
    -- substitution. We could, of course, substitute `xty` in `etclosed`, but
    -- that'd require crawling over that expression, which could be expensive.
    let Env := Env.eraseFromContext xv
    .ok ((.abs ⟨m, mty⟩ name bty etclosed), Env)

  | .quant m qk name bty triggers e =>
    let (xv, xty, Env) ← typeBoundVar C Env bty ((triggers.freeVars ++ e.freeVars).map (·.1))
    let e' := LExpr.varOpen 0 (xv, some xty) e
    have He'_size: (varOpen 0 (xv, some xty) e).sizeOf < 2 + e.sizeOf := by
      rw [varOpen_sizeOf]
      omega

    let triggers' := LExpr.varOpen 0 (xv, some xty) triggers
    have He'_size_w_trigger:
      (varOpen 0 (xv, some xty) triggers).sizeOf < 3 + e.sizeOf + triggers.sizeOf := by
      rw [varOpen_sizeOf]
      omega

    let (et, Env) ← resolveAux C Env e'
    let (triggersT, Env) ← resolveAux C Env triggers'
    let ety := et.toLMonoTy
    let S ← Constraints.unify [(ety, LMonoTy.bool)] Env.stateSubstInfo |>.mapError format
    let Env := TEnv.updateSubst Env S
    let xty := LMonoTy.subst Env.stateSubstInfo.subst xty
    let etclosed := Lambda.LExpr.varCloseT 0 xv et
    let triggersClosed := Lambda.LExpr.varCloseT 0 xv triggersT
    -- Safe to erase fresh variable from context after closing the expressions.
    -- Again, as in `abs`, we do not erase `xty` (if it was a fresh variable) from the
    -- substitution list.
    let Env := Env.eraseFromContext xv
    .ok (.quant ⟨m, xty⟩ qk name xty triggersClosed etclosed, Env)

  | .eq m e1 e2    =>
    -- `.eq A B` is well-typed if there is some instantiation of
    -- type parameters in `A` and `B` that makes them have the same type.
    let (e1t, Env) ← resolveAux C Env e1
    let (e2t, Env) ← resolveAux C Env e2
    let ty1 := e1t.toLMonoTy
    let ty2 := e2t.toLMonoTy
    let S ← Constraints.unify [(ty1, ty2)] Env.stateSubstInfo |>.mapError format
    .ok (.eq ⟨m, LMonoTy.bool⟩ e1t e2t, TEnv.updateSubst Env S)

  | .ite m c th el =>
    let (ct, Env) ← resolveAux C Env c
    let (tt, Env) ← resolveAux C Env th
    let (et, Env) ← resolveAux C Env el
    let cty := ct.toLMonoTy
    let tty := tt.toLMonoTy
    let ety := et.toLMonoTy
    let S ← Constraints.unify [(cty, LMonoTy.bool), (tty, ety)] Env.stateSubstInfo |>.mapError format
    .ok (.ite ⟨m, tty⟩ ct tt et, Env.updateSubst S)

  termination_by e.sizeOf

/-- Check that all context types are closed (no free type variables).
    This is a precondition for soundness: `resolve_HasType` requires it. -/
def checkContextTypesClosed (Env : TEnv T.IDMeta) : Bool :=
  Env.context.types.all (·.all (fun _ ty => ty.freeVars == []))

protected def resolve (C: LContext T) (Env : TEnv T.IDMeta) (e : LExprM T) :
    Except Format (LExprTM T × TEnv T.IDMeta) := do
  -- Ensure the context has at least one scope for type bindings.
  -- This is required by resolveAux for the abs/quant cases, where
  -- addInNewestContext/eraseFromContext round-trip correctly only
  -- when there is at least one scope.
  let Env := if Env.context.types.isEmpty then
      Env.updateContext { Env.context with types := [.empty] }
    else Env
  let (et, Env) ← resolveAux C Env e
  .ok (LExpr.applySubstT et Env.stateSubstInfo.subst, Env)

/-- Wrapper around `resolve` that checks the closed-context-types precondition
    required by the soundness theorem `resolve_HasType`. All context types must
    be closed (no free type variables), as `resolve` assumes, but it has
    an explicit check. -/
protected def resolveChecked (C: LContext T) (Env : TEnv T.IDMeta) (e : LExprM T) :
    Except Format (LExprTM T × TEnv T.IDMeta) := do
  if !checkContextTypesClosed Env then
    throw f!"resolveChecked: context has non-closed types — all context types must have empty freeVars"
  LExpr.resolve C Env e

protected def resolves (C: LContext T) (Env : TEnv T.IDMeta) (es : List (LExprM T)) :
    Except Format (List (LExprTM T) × TEnv T.IDMeta) := do
  go Env es []
  where
    go (Env : TEnv T.IDMeta) (rest : List (LExprM T))
        (acc : List (LExprTM T)) := do
      match rest with
      | [] => .ok (acc.reverse, Env)
      | e :: erest =>
        let (et, T) ← LExpr.resolve C Env e
        go T erest (et :: acc)

end LExpr

---------------------------------------------------------------------

/--
Annotate an `LExpr e` with inferred monotypes.
-/
def LExpr.annotate (C: LContext T) (Env : TEnv T.IDMeta) (e : (LExprM T)) :
    Except Format (LExprM T × TEnv T.IDMeta) := do
  let (e_a, Env) ← LExpr.resolve C Env e
  return (unresolved e_a, Env)

---------------------------------------------------------------------

end -- public section
end Lambda
