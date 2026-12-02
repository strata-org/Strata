/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerCompositesRef

/-! # The concrete representation of references

The second half of the composite lowering, after `LowerCompositesRef`. The internal sort of
references `$Ref` becomes the datatype `$Composite` (`$MkComposite(ref : int,
typeTag : $TypeTag)`), and the internal sort of tags `$Tag` the datatype `$TypeTag`, with one
constructor `C$TypeTag` per class and array type:

- `$Ref.tag` becomes the destructor `$Composite..typeTag!`, and each tag constant `$Tag.C`
  the constructor `C$TypeTag`, distinct by construction, so the axioms of `$Ref.tag` go;
- the null case of a class constraint, `$composite == $Null || tags`, goes: the constraint
  becomes `tags`, the class constraint of `LowerComposites.run`. `$Null` has no concrete
  representation here: on the interpreter route, `LowerHeapExec` gives every reference to no
  object the one value `LowerHeapExec.noObject` and admits it in each class constraint
  (`LowerHeapExec.withNoObject`). The pass throws on a class constraint of another shape and
  on any other `$Null`. Neither reaches it, since `LowerCompositesRef` refuses a program that
  uses `$Null` and emits it only in the class constraints, so the throw marks a broken
  internal invariant;
- the declarations of `$Ref`, `$Tag`, `$Null`, `$Ref.tag` and the tag constants go, and the
  datatypes `$TypeTag` and `$Composite` come first among the program's datatypes.

Only these internal names are rewritten: the program's own names, such as a datatype
constructor `Null`, are kept.
-/

namespace Cortex.ConcretizeRef

open Imperative Lambda
open Cortex.LowerComposites (arrayTypes arrayTag compositeTy tagAccessor tagCtor
  compositeBinder typeTagTy typeTagDt compositeDt)
open Cortex.LowerCompositesRef (refTy tagTy nullName refTagName tagName typedOp)

public section

/-- The program's types with `$Ref` as `$Composite`. -/
def concreteTy : LMonoTy → LMonoTy :=
  mapMonoTy fun n => if n == refTy then some (tcon compositeTy) else none

/-- `$composite == $Null || e`, the null case of a class constraint, as `e`. -/
def dropNullCase : Expr → Option Expr
  | .app _ (.app _ (.op _ or _) (.eq _ (.fvar _ x _) (.op _ n _))) e =>
    if or.name == "Bool.Or" && x.name == compositeBinder && n.name == nullName then some e
    else none
  | _ => none

/-- An operator of the reference vocabulary other than `$Null` in its concrete
representation, given the concrete names of the tag constants. -/
def concreteOp (tags : List (String × String)) (n : String) : Option Expr :=
  if n == refTagName then
    some (typedOp tagAccessor (.arrow (tcon compositeTy) (tcon typeTagTy)))
  else
    (tags.lookup n).map fun name => typedOp name (tcon typeTagTy)

/-- `e` with the reference vocabulary other than `$Null` in its concrete representation. -/
def concreteExpr (tags : List (String × String)) (e : Expr) : Expr :=
  mapExpr (fun
    | .op _ n _ => concreteOp tags n.name
    | _ => none) e

/-- `p` with `g` applied to every expression: the constraints and their witnesses, the
preconditions, the postconditions, the global initialization and the bodies. -/
def mapProgramExprs (g : Expr → Expr) (p : UnorderedProgram) : UnorderedProgram :=
  { p with
    constrained := p.constrained.map fun c =>
      { c with constraint := g c.constraint, witness := c.witness.map g }
    globalInit := p.globalInit.map (mapBaseCmd g id)
    procedures := p.procedures.map fun pr =>
      { pr with
        requires := pr.requires.map fun r => { r with cond := g r.cond }
        ensures := pr.ensures.map fun e => { e with cond := g e.cond }
        body := pr.body.map (mapBody (fun c => [mapCmdExprs g id c]) g) } }

/-- The error of a `$Null` that survives the composite lowering. -/
def nullSurvives : String := "internal error: '$Null' survives the composite lowering"

def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  let arrays := arrayTypes p
  let concreteArrays := arrays.map concreteTy
  let tags : List (String × String) :=
    p.composites.map (fun c => (tagName c.name, tagCtor c.name)) ++
      arrays.map fun a => (tagName (arrayTag a), tagCtor (arrayTag (concreteTy a)))
  let tagDt := typeTagDt p concreteArrays
  let p' := (p.mapMonoTys concreteTy).mapFunctionMonoTys concreteTy
  let constrained ← p'.constrained.mapM fun c =>
    if p.composites.any (·.name == c.name) then
      match dropNullCase c.constraint with
      | some e => pure { c with constraint := e }
      | none => throw nullSurvives
    else pure c
  let p'' := { p' with constrained }
  if (ProgramNames.used p'').contains nullName then throw nullSurvives
  let q := mapProgramExprs (concreteExpr tags) p''
  let isRefFunc (n : String) : Bool := n == nullName || n == refTagName || tags.any (·.1 == n)
  pure { q with
    opaqueTypes := q.opaqueTypes.filter fun t => t.name != refTy && t.name != tagTy
    functions := q.functions.filter (!isRefFunc ·.name.name)
    datatypes := [tagDt, compositeDt] ++ q.datatypes }

def pass : Pass := Pass.onUnordered "ConcretizeRef" run

end

end Cortex.ConcretizeRef
