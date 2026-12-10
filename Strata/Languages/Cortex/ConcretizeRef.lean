/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerCompositesRef

/-! # The concrete representation of class values

The second half of the composite lowering, after `LowerCompositesRef`. The abstract sort of
class values `$Composite` becomes the datatype `$Composite` (`$MkComposite(ref : int,
typeTag : $TypeTag)`), and the internal sort of tags `$Tag` becomes the datatype `$TypeTag`,
with one constructor `C$TypeTag` per class and array type:

- `$Composite.tag` becomes the destructor `$Composite..typeTag!`, and each tag constant `$Tag.C`
  the constructor `C$TypeTag`, distinct by construction, so the axioms of `$Composite.tag` go;
- a class constraint is `tags`, the class constraint of `LowerComposites.run`. On the interpreter
  route, every reference to no object is the one value `noObject` (`HeapState.lean`), which
  `withNoObject` (`HeapDefaults.lean`) admits in each class constraint;
- the declarations of `$Tag`, `$Composite.tag`, the tag constants and the abstract type
  `$Composite` go, and the datatypes `$TypeTag` and `$Composite` come first among the program's
  datatypes.

Only these internal names are rewritten: the program's own names, such as a datatype
constructor `Null`, are kept.
-/

namespace Cortex.ConcretizeRef

open Imperative Lambda
open Cortex.LowerComposites (arrayTypes arrayTag compositeTy tagAccessor tagCtor
  compositeBinder typeTagTy typeTagDt compositeDt)
open Cortex.LowerCompositesRef (tagTy compositeTagName tagName typedOp)

public section

/-- The program's types with `$Tag` as `$TypeTag`. -/
def concreteTy : LMonoTy → LMonoTy :=
  mapMonoTy fun n => if n == tagTy then some (tcon typeTagTy) else none

/-- An operator of the internal vocabulary in its concrete representation, given the concrete
names of the tag constants. -/
def concreteOp (tags : List (String × String)) (n : String) : Option Expr :=
  if n == compositeTagName then
    some (typedOp tagAccessor (.arrow (tcon compositeTy) (tcon typeTagTy)))
  else
    (tags.lookup n).map fun name => typedOp name (tcon typeTagTy)

/-- `e` with the internal vocabulary in its concrete representation. -/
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

def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  let arrays := arrayTypes p
  let tags : List (String × String) :=
    p.composites.map (fun c => (tagName c.name, tagCtor c.name)) ++
      arrays.map fun a => (tagName (arrayTag a), tagCtor (arrayTag a))
  let tagDt := typeTagDt p arrays
  let p' := p.mapMonoTys concreteTy
  let q := mapProgramExprs (concreteExpr tags) p'
  let isTagFunc (n : String) : Bool := n == compositeTagName || tags.any (·.1 == n)
  pure { q with
    opaqueTypes := q.opaqueTypes.filter fun t => t.name != tagTy && t.name != compositeTy
    functions := q.functions.filter (!isTagFunc ·.name.name)
    datatypes := [tagDt, compositeDt] ++ q.datatypes }

def pass : Pass := Pass.onUnordered "ConcretizeRef" run

end

end Cortex.ConcretizeRef
