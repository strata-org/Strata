/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.TypeFactory

/-!
## Axiom Generation for Recursive Functions

Given a recursive function with a `cases` parameter over an algebraic datatype,
generates per-constructor axioms. Each axiom is a quantified equation:

  ∀ (other_params..., fields...). f(..., C(fields...), ...) = PE(f(..., C(fields...), ...))

The LHS is left unevaluated (it serves as the trigger pattern). The RHS is obtained by
passing the LHS to the partial evaluator, which inlines the function (since the recursive
argument is a constructor application) and reduces.
-/

namespace Lambda

public section

open Std (Format format)
open Strata.DL.Util (FuncAttr)

/-- Check well-formedness of a recursive function and extract the components
    needed for axiom generation: recParam index, datatype, and the type
    arguments at which the recParam instantiates the datatype (e.g. `[int]`
    for a parameter of type `List int`).
    The `inlineIfConstr` attribute must have been previously set
    to an index containing a datatype-valued argument. -/
def checkRecursiveFunc [DecidableEq T.IDMeta]
    (func : LFunc T) (tf : @TypeFactory T.IDMeta)
    : Except Format (Nat × LDatatype T.IDMeta × List LMonoTy) := do
  if func.inputs.isEmpty then
    .error f!"Recursive function {func.name} must have at least one parameter"
  let recIdx ← FuncAttr.findInlineIfConstr func.attr |>.elim
    (.error f!"Recursive function {func.name} has no inlineIfConstr attribute") .ok
  let inputTys := func.inputs.values
  let recTy ← inputTys[recIdx]? |>.elim
    (.error f!"Recursive function {func.name}: recParam index {recIdx} out of bounds") .ok
  let (dtName, dtArgs) ← match recTy with
    | LMonoTy.tcons n args => .ok (n, args)
    | _ => .error f!"Recursive function {func.name}: cases parameter type is not a datatype"
  let dt ← tf.getType dtName |>.elim
    (.error f!"Recursive function {func.name}: datatype {dtName} not found") .ok
  -- Type checking rejects a type that applies a datatype to the wrong number of
  -- arguments, so a checked program never fails this; it guards the substitution below.
  if dtArgs.length != dt.typeArgs.length then
    .error f!"Recursive function {func.name}: internal error: cases parameter type {recTy} \
             applies {dtName} to {dtArgs.length} type arguments, but it takes \
             {dt.typeArgs.length}"
  return (recIdx, dt, dtArgs)

/-- Generate per-constructor axiom LExprs for a recursive function.
    Assumes the function is well-formed (use `checkRecursiveFunc` first).
    `dtArgs` are the type arguments at which the recParam instantiates `dt`:
    constructors and their fields are annotated at that instance.
    The PE must have the function in its factory with `inlineIfConstr`. -/
def mkRecursiveAxioms [Inhabited T.Metadata] [DecidableEq T.Metadata] [DecidableEq T.IDMeta]
    (func : LFunc T) (recIdx : Nat) (dt : LDatatype T.IDMeta) (dtArgs : List LMonoTy)
    (pe : LExpr T.mono → LExpr T.mono) (m : T.Metadata)
    : Except Format (List (LExpr T.mono)) :=
  let formals := func.inputs.keys
  let inputTys := func.inputs.values
  dt.constrs.mapM fun c => do
    let fieldTys := c.instFieldTys dt dtArgs
    let numFields := fieldTys.length
    let totalBvs := numFields + formals.length - 1
    /-
    De Bruijn indices (bvar 0 = innermost binder).
    Binding order outer→inner: other params (excl. recIdx), then fields.
      field i       → bvar (numFields - 1 - i)
      other formal  → bvar (totalBvs - 1 - otherIdx idx)
        where otherIdx skips recIdx: idx if idx < recIdx, else idx - 1

    E.g. f(a:int, xs:IntList, b:bool), recIdx=1, Cons(hd, tl):
      ∀ a. ∀ b. ∀ hd. ∀ tl. f(a=%3, Cons(hd=%1, tl=%0), b=%2) = ...
    -/
    let constrTy := c.instTy dt dtArgs
    let constrApp := fieldTys.foldlIdxVal (fun acc i _ =>
      .app m acc (.bvar m (numFields - 1 - i))
    ) (.op m c.name (.some constrTy) : LExpr T.mono)
    let otherIdx (idx : Nat) : Nat := if idx < recIdx then idx else idx - 1
    let formalExpr (idx : Nat) : LExpr T.mono :=
      if idx == recIdx then constrApp
      else .bvar m (totalBvs - 1 - otherIdx idx)
    -- LHS: f(bvars..., C(fields...), bvars...) — not PE'd (serves as trigger)
    let lhs := formals.foldlIdxVal (fun acc idx _ =>
      .app m acc (formalExpr idx)
    ) (LFunc.opExpr func)
    -- RHS: PE inlines the function since the recursive arg is a constructor
    let rhs := pe lhs
    if lhs.beqIgnoringMetadata rhs then
      .error f!"Recursive function {func.name}: PE did not reduce axiom for \
               constructor {c.name}. Ensure the function is in the factory \
               and that the function body can be partially evaluated when \
               the recursive parameter is a constructor."
    let eq : LExpr T.mono := .eq m lhs rhs
    /-
    Quantifiers are wrapped innermost-first: field types (reversed so the
    last field becomes bvar 0), then other param types (also reversed).
    The innermost quantifier carries the LHS as a trigger pattern for SMT;
    the rest use noTrigger.
    -/
    let allTys := fieldTys.reverse ++ (inputTys.eraseIdx recIdx).reverse
    match allTys with
    | [] => .ok eq
    | ty :: rest =>
      let inner := LExpr.quant m .all "" (.some ty) lhs eq
      .ok (rest.foldl (fun body ty =>
        .quant m .all "" (.some ty) (LExpr.noTrigger m) body
      ) inner)

/-- Generate per-constructor axiom LExprs for a recursive function,
    including well-formedness checking. -/
def genRecursiveAxioms [Inhabited T.Metadata] [DecidableEq T.Metadata] [DecidableEq T.IDMeta]
    (func : LFunc T) (tf : @TypeFactory T.IDMeta)
    (pe : LExpr T.mono → LExpr T.mono) (m : T.Metadata)
    : Except Format (List (LExpr T.mono)) := do
  let (recIdx, dt, dtArgs) ← checkRecursiveFunc func tf
  mkRecursiveAxioms func recIdx dt dtArgs pe m

end

end Lambda
