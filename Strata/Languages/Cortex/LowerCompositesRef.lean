/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerComposites

/-! # References over the heap API's reference vocabulary

The first half of the composite lowering. A reference becomes a value of an opaque sort of
references, and its class a value of an opaque sort of tags read by a tag function: the
vocabulary of the heap API block of Core (`type Ref; type Tag; const Null : Ref;
function Ref.tag(o : Ref) : Tag;`), under internal names with the prefix `$` (`$Ref`, `$Tag`,
`$Null`, `$Ref.tag`), since `ConcretizeRef` removes it on the routes that run it, and a
program may declare the API's names for its own types and functions. The pass refuses a
program that declares or uses a name of that internal vocabulary, or of a tag constant
`$Tag.C`: front ends must not use these names.

- every `$Any…` type becomes `$Ref`;
- every class `C` becomes a constrained type over `$Ref`, whose constraint holds of `$Null`
  and of a reference whose tag is the tag of a subtype of `C`, a class or an array type;
- each class and each array type has a tag constant `$Tag.C : $Tag`, and the tag constants
  are pairwise distinct (axioms of `$Ref.tag`).

`ConcretizeRef` then gives `$Ref` its concrete representation, `$Composite`; the two passes
together are the composite lowering of `LowerComposites.run`.
-/

namespace Cortex.LowerCompositesRef

open Imperative Lambda
open Cortex.LowerComposites (arrayTypes arrayTag compositeBinder compositeTy compositeCtor
  typeTagTy)

public section

/-- The internal name of the heap API's sort of references. -/
def refTy : String := "$Ref"
/-- The internal name of the heap API's sort of class tags. -/
def tagTy : String := "$Tag"
/-- The internal name of the heap API's null reference. -/
def nullName : String := "$Null"
/-- The internal name of the heap API's tag of a reference. -/
def refTagName : String := "$Ref.tag"

/-- The name of the tag constant of the class or array type named `c`. -/
def tagName (c : TypeName) : String := s!"$Tag.{c}"

/-- A typed operator of the internal reference vocabulary. -/
def typedOp (name : String) (ty : LMonoTy) : Expr :=
  .op Core.coreLoc ⟨name, ()⟩ (some ty)

/-- A typed application of an operator of the internal reference vocabulary. -/
def typedCall (name : String) (ty : LMonoTy) (args : List Expr) : Expr :=
  mkApp (typedOp name ty) args

/-- The tag constant of `c`. -/
def tagOf (c : TypeName) : Expr := typedOp (tagName c) (tcon tagTy)

/-- `$Ref.tag(e)`. -/
def refTagOf (e : Expr) : Expr :=
  typedCall refTagName (.arrow (tcon refTy) (tcon tagTy)) [e]

/-- The constraint of the class `c` on the reference `$composite`: it is `$Null`, or its tag is
the tag of a subtype of `c`. -/
def tagConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (c : TypeName) : Expr :=
  mkApp (Lambda.boolOrFunc (T := Core.CoreLParams)).opExpr
    [Lambda.LExpr.eq Core.coreLoc (mkFvar compositeBinder) (typedOp nullName (tcon refTy)),
     LowerComposites.tagTest refTagOf tagOf p arrays c]

/-- The constrained type of the class `c`: a reference that `tagConstraint` admits. -/
def compositeConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (c : CompositeDecl) :
    ConstrainedDecl :=
  { name := c.name, base := mono (tcon refTy), binder := ⟨compositeBinder, ()⟩,
    constraint := tagConstraint p arrays c.name, free := true }

/-- A function without a body: a constant when it has no inputs. -/
def opaqueFunc (name : String) (inputs : List (Core.Expression.Ident × LMonoTy))
    (output : LMonoTy) (axioms : List Expr := []) : LFunc Core.CoreLParams :=
  LFunc.mk ⟨name, ()⟩ (inputs := inputs) (output := output) (axioms := axioms)

/-- `!(a == b)` for every pair of distinct tag constants of `tags`. -/
def distinctTags (tags : List TypeName) : List Expr :=
  let rec go : List TypeName → List Expr
    | [] => []
    | a :: rest => rest.map (fun b =>
        mkApp (Lambda.boolNotFunc (T := Core.CoreLParams)).opExpr
          [Lambda.LExpr.eq Core.coreLoc (tagOf a) (tagOf b)]) ++ go rest
  go tags

/-- The declarations of the internal reference vocabulary, and the tag constants of `tags`,
each before the axioms that mention it. -/
def refDecls (tags : List TypeName) : List TypeConstructor × List (LFunc Core.CoreLParams) :=
  ([{ name := refTy, params := [] }, { name := tagTy, params := [] }],
   opaqueFunc nullName [] (tcon refTy) :: tags.map (fun t => opaqueFunc (tagName t) [] (tcon tagTy))
    ++ [opaqueFunc refTagName [(⟨"o", ()⟩, tcon refTy)] (tcon tagTy) (distinctTags tags)])

/-- A name of the internal reference vocabulary: `$Ref`, `$Tag`, `$Null`, `$Ref.tag`, or a tag
constant `$Tag.C`; or a name of its concrete representation, which `ConcretizeRef` introduces
whatever the program: `$Composite`, its constructor `$MkComposite`, its destructors
`$Composite..f`, `$TypeTag`, its constructor `$MkTypeTag` and its testers `$TypeTag..f`. -/
def isInternalName (n : String) : Bool :=
  n == refTy || n == tagTy || n == nullName || n == refTagName || n.startsWith "$Tag." ||
    n == compositeTy || n == compositeCtor || n.startsWith s!"{compositeTy}.." ||
    n == typeTagTy || n == "$MkTypeTag" || n.startsWith s!"{typeTagTy}.."

/-- A name `ConcretizeRef` gives a constructor of `$TypeTag` in `p`: `C$TypeTag` for a class `C`
of `p`, or for an array type `Array$…`. -/
def isTagCtorName (p : UnorderedProgram) (n : String) : Bool :=
  n.endsWith typeTagTy && (let c := String.ofList (n.toList.take (n.length - typeTagTy.length))
    c.startsWith "Array$" || p.composites.any (·.name == c))

/-- The pass refuses a program that declares or uses an internal name (`isInternalName`), or that
declares or uses as an operator a constructor name of `$TypeTag` (`isTagCtorName`), which
`ConcretizeRef` rewrites or introduces as its own. A constructor can clash only with an
operator, so a type or a procedure named `C$TypeTag` is accepted. This is a contract of the pass
with the front ends: a program must not use these names, and a front end whose source language
allows them (Java allows `$` in identifiers) mangles them. -/
def refuseInternalNames (p : UnorderedProgram) : Except String Unit := do
  let refuse (what : String) (n : String) : Except String Unit :=
    throw s!"the program {what} '{n}', a name of the internal reference vocabulary"
  if let some n := (ProgramNames.declared p).find? isInternalName then refuse "declares" n
  if let some n := (ProgramNames.declaredOps p).find? (isTagCtorName p) then refuse "declares" n
  if let some n := (ProgramNames.used p).find? isInternalName then refuse "uses" n
  if let some n := (ProgramNames.usedOps p).find? (isTagCtorName p) then refuse "uses" n

/-- The composite lowering's first half, on a program that passes `refuseInternalNames`. -/
def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  refuseInternalNames p
  let m := mapMonoTy fun n => if n.startsWith "$Any" then some (tcon refTy) else none
  let q := (p.mapMonoTys m).mapFunctionMonoTys m
  let arrays := arrayTypes q
  let (types, funcs) := refDecls (p.composites.map (·.name) ++ arrays.map arrayTag)
  pure { q with
    constrained := p.composites.map (compositeConstraint p arrays) ++ q.constrained
    opaqueTypes := types ++ q.opaqueTypes
    functions := funcs ++ q.functions }

def pass : Pass := Pass.onUnordered "LowerCompositesRef" run

end

end Cortex.LowerCompositesRef
