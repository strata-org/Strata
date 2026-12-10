/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerComposites
public import Strata.Languages.Cortex.CollapseNullable

/-! # Class values over an abstract sort with a tag

The first half of the composite lowering. A class value becomes a value of the abstract sort
`$Composite`, which has no null, and its class a value of an opaque sort of tags `$Tag`, read by
the tag function `$Composite.tag`. The names are internal, with the prefix `$`, since
`ConcretizeRef` removes them on the routes that run it, and a program may declare names of the
heap API block of Core (`type Ref; type Tag; function Ref.tag(o : Ref) : Tag;`) for its own types
and functions. The pass refuses a program that declares or uses a name of the internal
vocabulary (`isInternalName`): front ends must not use these names.

- every `$Any…` type becomes `$Composite`;
- every class `C` becomes the constrained type `{o : $Composite | $Composite.tag(o) ∈
  subclasses(C)}`: the tag of `o` is the tag of a subtype of `C`, a class or an array type;
- every array type `Array<T>` of the program gets the constrained type `Array$…`, the name
  `conTyName?` gives it, `{o : $Composite | $Composite.tag(o) ∈ subtypes(Array<T>)}`: the tag of
  `o` is the tag of an array type of the program that is a subtype of `Array<T>`
  (`arrayConstraint`), so that an array type is read through its constrained base like a class;
- the pass declares `type $Tag`, `type $Composite`, a tag constant `$Tag.C : $Tag` for each
  class and each array type, and `$Composite.tag : $Composite → $Tag` with the axioms that the
  tag constants are pairwise distinct (`tagDecls`). It declares no reference: no `$Ref`, `$Null`
  or `$Ref.ofComposite`.

`ConcretizeRef` then replaces `$Composite` and `$Tag` by their concrete representations, the
datatypes `$Composite` and `$TypeTag`; the two passes together are the composite lowering of
`LowerComposites.run`. On the route over the heap API, `lowerNullable` declares the references
instead (`refDecls`), and `ExposeRef` gives them the heap API's names.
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
/-- The internal name of `$Composite.tag : $Composite → $Tag`, the tag of a class value.
`$Composite` (`compositeTy`) is the sort of the class values, which have no null. -/
def compositeTagName : String := "$Composite.tag"

/-- The name of the tag constant of the class or array type named `c`. -/
def tagName (c : TypeName) : String := s!"$Tag.{c}"

/-- A typed operator of the internal vocabulary. -/
def typedOp (name : String) (ty : LMonoTy) : Expr :=
  .op Core.coreLoc ⟨name, ()⟩ (some ty)

/-- A typed application of an operator of the internal vocabulary. -/
def typedCall (name : String) (ty : LMonoTy) (args : List Expr) : Expr :=
  mkApp (typedOp name ty) args

/-- The tag constant of `c`. -/
def tagOf (c : TypeName) : Expr := typedOp (tagName c) (tcon tagTy)

/-- `$Composite.tag(e)`. -/
def compositeTagOf (e : Expr) : Expr :=
  typedCall compositeTagName (.arrow (tcon compositeTy) (tcon tagTy)) [e]

/-- The constraint of the class `c` on the class value `$composite`: its tag is the tag of a
subtype of `c`. -/
def tagConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (c : TypeName) : Expr :=
  LowerComposites.tagTest compositeTagOf tagOf p arrays c

/-- The constrained type of the class `c` over class values:
`{o : $Composite | $Composite.tag(o) ∈ subclasses(c)}`. -/
def classConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (c : CompositeDecl) :
    ConstrainedDecl :=
  { name := c.name, base := mono (tcon compositeTy), binder := ⟨compositeBinder, ()⟩,
    constraint := tagConstraint p arrays c.name, free := true }

/-- The tags of the array types of `arrays` that are subtypes of the array type `a`
(`UnorderedProgram.isSubtypeTy`), `a` included: the array part of `LowerComposites.descendants`,
at an array type, of which no class is a subtype. -/
def arrayDescendants (p : UnorderedProgram) (arrays : List LMonoTy) (a : LMonoTy) :
    List TypeName :=
  (arrays.filter fun b => p.isSubtypeTy b a).map arrayTag

/-- The constraint of the array type `a` on the class value `$composite`: its tag is the tag of
an array type that is a subtype of `a` (`arrayDescendants`), as `tagConstraint` states it for a
class. -/
def arrayTagConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (a : LMonoTy) : Expr :=
  let tag := compositeTagOf (mkFvar compositeBinder)
  match (arrayDescendants p arrays a).map
      (fun d => (Lambda.LExpr.eq Core.coreLoc tag (tagOf d) : Expr)) with
  | [] => ff
  | e :: es => es.foldl (fun acc x =>
      mkApp (Lambda.boolOrFunc (T := Core.CoreLParams)).opExpr [acc, x]) e

/-- The constrained type of the array type `a` over class values, named `mangledName a`, the name
`conTyName?` gives `a`: `{o : $Composite | $Composite.tag(o) ∈ subtypes(a)}`. -/
def arrayConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (a : LMonoTy) :
    ConstrainedDecl :=
  { name := mangledName a, base := mono (tcon compositeTy), binder := ⟨compositeBinder, ()⟩,
    constraint := arrayTagConstraint p arrays a, free := true }

/-- `p`, the output of a pass that maps the types of its input by `m`, with the vocabulary of each
array type `a` of `arrays` (the array types of the input) moved to `m a`: the constrained type of
`a` is renamed `mangledName (m a)`, the name `conTyName?` gives `m a`, and the tag constant
`tagName (arrayTag a)` is renamed `n` where `tag (m a) = some n`, in every constraint and every
function. Array types that `m` maps to one type get one constrained type, the disjunction of their
constraints, and one tag constant; the distinctness axiom of their two tag constants, which
becomes `!(t == t)`, is dropped. On the route over the heap API, `lowerNullable` maps the
array types `Array<NullableRef<A>>` and `Array<NullableRef<B>>` of the generic `NullableRef` to one
type, which only Laurel programs have (the Java front end's `NullableRef` is monomorphic). Their
merged tags are observable only by a type test of an array type or a component test, which no
Laurel program states: the Laurel front end refuses a type test or a cast against a type that is
not a class (`FromLaurel`, `.IsType`, `.AsType`), and emits no component test. -/
def moveArrayVocab (arrays : List LMonoTy) (m : LMonoTy → LMonoTy)
    (tag : LMonoTy → Option String) (p : UnorderedProgram) : UnorderedProgram :=
  let g (n : String) : Option String :=
    (arrays.find? fun a => tagName (arrayTag a) == n).bind (tag ∘ m)
  let ren := mapExpr fun
    | .op md n ty => (g n.name).map fun n' => .op md ⟨n', ()⟩ ty
    | _ => none
  let trivial : Expr → Bool
    | .app _ (.op _ n _) (.eq _ a b) => n.name == "Bool.Not" && a == b
    | _ => false
  let cs := p.constrained.map fun c =>
    let c := { c with constraint := ren c.constraint, witness := c.witness.map ren }
    match arrays.find? (mangledName · == c.name) with
    | some a => { c with name := mangledName (m a) }
    | none => c
  let cs := cs.foldl (fun acc c =>
    if Sem.isArrayName c.name && acc.any (·.name == c.name) then
      acc.map fun d => if d.name == c.name then
        { d with constraint := Sem.orT d.constraint c.constraint } else d
    else acc ++ [c]) []
  let fns := p.functions.map fun fn =>
    { fn with
      name := ⟨(g fn.name.name).getD fn.name.name, ()⟩
      body := fn.body.map ren
      axioms := (fn.axioms.map ren).filter (!trivial ·) }
  let fns := fns.foldl (fun acc fn =>
    if acc.any (·.name.name == fn.name.name) then acc else acc ++ [fn]) []
  { p with constrained := cs, functions := fns }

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

/-- The declarations of the internal vocabulary of class values: the sorts `$Tag` and
`$Composite`, the tag constants of `tags`, and `$Composite.tag` with the axioms that the tag
constants are pairwise distinct, each constant before the axioms that mention it. -/
def tagDecls (tags : List TypeName) : List TypeConstructor × List (LFunc Core.CoreLParams) :=
  ([{ name := tagTy, params := [] }, { name := compositeTy, params := [] }],
   tags.map (fun t => opaqueFunc (tagName t) [] (tcon tagTy)) ++
    [opaqueFunc compositeTagName [(⟨"o", ()⟩, tcon compositeTy)] (tcon tagTy) (distinctTags tags)])

/-- The internal name of `$Ref.ofComposite : $Composite → $Ref`, the reference of a class
value. -/
def refOfCompositeName : String := "$Ref.ofComposite"
/-- The internal name of `$Ref.composite : $Ref → $Composite`, the inverse of
`$Ref.ofComposite`. -/
def refCompositeName : String := "$Ref.composite"

/-- The internal name of `$Ref.value : $Ref → $Composite`, `$Ref.composite` with the precondition
that the reference is not `$Null`, the unwrap of Laurel's safe destructor `NullableRef..value`. -/
def refValueName : String := "$Ref.value"

/-- `$Ref.ofComposite(e)`. -/
def refOfCompositeOf (e : Expr) : Expr :=
  typedCall refOfCompositeName (.arrow (tcon compositeTy) (tcon refTy)) [e]

/-- `$Ref.composite(e)`. -/
def refCompositeOf (e : Expr) : Expr :=
  typedCall refCompositeName (.arrow (tcon refTy) (tcon compositeTy)) [e]

/-- The axioms of `$Ref.ofComposite` and `$Ref.composite`:
`forall o : $Composite :: !($Ref.ofComposite(o) == $Null)`,
`forall o : $Composite :: $Ref.composite($Ref.ofComposite(o)) == o`, and
`forall r : $Ref :: !(r == $Null) ==> $Ref.ofComposite($Ref.composite(r)) == r`:
`$Ref.ofComposite` is injective and its images are exactly the references that are not
`$Null`. -/
def compositeAxioms : List Expr :=
  let m := Core.coreLoc
  let null := typedOp nullName (tcon refTy)
  let notE (e : Expr) : Expr := mkApp (Lambda.boolNotFunc (T := Core.CoreLParams)).opExpr [e]
  let o : Expr := .bvar m 0
  [.quant m .all "o" (some (tcon compositeTy)) (LExpr.noTrigger m)
     (notE (.eq m (refOfCompositeOf o) null)),
   .quant m .all "o" (some (tcon compositeTy)) (LExpr.noTrigger m)
     (.eq m (refCompositeOf (refOfCompositeOf o)) o),
   .quant m .all "r" (some (tcon refTy)) (LExpr.noTrigger m)
     (mkApp (Lambda.boolImpliesFunc (T := Core.CoreLParams)).opExpr
       [notE (.eq m o null), .eq m (refOfCompositeOf (refCompositeOf o)) o])]

/-- `$Ref.value(e)`. -/
def refValueOf (e : Expr) : Expr :=
  typedCall refValueName (.arrow (tcon refTy) (tcon compositeTy)) [e]

/-- `$Ref.value(r) := $Ref.composite(r)`, with the precondition `!(r == $Null)`, whose call a
verifier checks. -/
def refValueFunc : LFunc Core.CoreLParams :=
  let r : Expr := .fvar Core.coreLoc ⟨"r", ()⟩ (some (tcon refTy))
  let notNull : Expr := mkApp (Lambda.boolNotFunc (T := Core.CoreLParams)).opExpr
    [.eq Core.coreLoc r (typedOp nullName (tcon refTy))]
  LFunc.mk ⟨refValueName, ()⟩ (inputs := [(⟨"r", ()⟩, tcon refTy)]) (output := tcon compositeTy)
    (body := some (refCompositeOf r)) (preconditions := [⟨notNull, default⟩])

/-- The declarations of the internal reference vocabulary, which the route over the heap API
declares after `run` (`lowerNullable`): the sort of references `$Ref`, `$Null`,
`$Ref.ofComposite` and `$Ref.composite` with their axioms (`compositeAxioms`), and `$Ref.value`
(`refValueFunc`). -/
def refDecls : List TypeConstructor × List (LFunc Core.CoreLParams) :=
  ([{ name := refTy, params := [] }],
   [opaqueFunc nullName [] (tcon refTy),
    opaqueFunc refOfCompositeName [(⟨"o", ()⟩, tcon compositeTy)] (tcon refTy),
    opaqueFunc refCompositeName [(⟨"r", ()⟩, tcon refTy)] (tcon compositeTy) compositeAxioms,
    refValueFunc])

/-- A name of the internal vocabulary: `$Tag`, `$Composite`, `$Composite.tag`, a tag constant
`$Tag.C`, or one of `$Ref`, `$Null`, `$Ref.ofComposite`, `$Ref.composite`, which the route over
the heap API declares after `run`; or a name of the concrete representation, which
`ConcretizeRef` introduces whatever the program: the datatype `$Composite`, its constructor
`$MkComposite`, its destructors `$Composite..f`, `$TypeTag`, its constructor `$MkTypeTag` and its
testers `$TypeTag..f`. -/
def isInternalName (n : String) : Bool :=
  n == refTy || n == tagTy || n == nullName || n == compositeTagName || n.startsWith "$Tag." ||
    n == refOfCompositeName || n == refCompositeName || n == refValueName ||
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

/-- The composite lowering's first half, on a program that passes `refuseInternalNames`: every
`$Any…` type becomes `$Composite`, every class `C` becomes the constrained type
`{o : $Composite | $Composite.tag(o) ∈ subclasses(C)}` (`classConstraint`), every array type of
the program the constrained type of `arrayConstraint`, and the vocabulary `tagDecls` is declared.
It refuses a program that declares a type with a name `Array$…` of such a constrained type
(`Sem.isArrayName`). -/
def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  refuseInternalNames p
  let tyNames := p.composites.map (·.name) ++ p.constrained.map (·.name) ++
    p.datatypes.map (·.name) ++ p.opaqueTypes.map (·.name)
  if let some n := tyNames.find? Sem.isArrayName then
    throw s!"the prefix `Array$` is reserved for array types: the program declares the type '{n}'"
  let m := mapMonoTy fun n => if n.startsWith "$Any" then some (tcon compositeTy) else none
  let q := p.mapMonoTys m
  let arrays := arrayTypes q
  let (types, funcs) := tagDecls (p.composites.map (·.name) ++ arrays.map arrayTag)
  pure { q with
    constrained := p.composites.map (classConstraint p arrays) ++
      arrays.map (arrayConstraint p arrays) ++ q.constrained
    opaqueTypes := types ++ q.opaqueTypes
    functions := funcs ++ q.functions }

def pass : Pass := Pass.onUnordered "LowerCompositesRef" run

/-- On the route over the heap API, after `run`: the reference vocabulary `refDecls` is declared,
and `NullableRef<C>` at a class `C` becomes `$Ref`. `Null()` becomes `$Null`, `NonNull(o)` becomes
`$Ref.ofComposite(o)`, `isNonNull(n)` becomes `!(n == $Null)`, `isNull(n)` becomes `n == $Null`,
`value!(n)` becomes `$Ref.composite(n)`, and `value(n)` becomes `$Ref.value(n)`, which keeps its
precondition that `n` is not `$Null` (`refValueFunc`). The constrained type and the tag
constant of an array type whose element type changes move with it (`moveArrayVocab`). -/
def lowerNullable (p : UnorderedProgram) : UnorderedProgram :=
  let q := CollapseNullable.run p (tcon refTy) (typedOp nullName (tcon refTy)) refOfCompositeOf
    refCompositeOf refValueOf
  let q := moveArrayVocab (arrayTypes p) (CollapseNullable.collapseTy p (tcon refTy))
    (fun a => some (tagName (arrayTag a))) q
  { q with
    opaqueTypes := refDecls.1 ++ q.opaqueTypes
    functions := refDecls.2 ++ q.functions }

/-- `lowerNullable` as a pass. -/
def nullablePass : Pass := Pass.onUnordered "LowerNullable" fun p => .ok (lowerNullable p)



end

end Cortex.LowerCompositesRef
