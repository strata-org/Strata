/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerComposites
public import Strata.Languages.Cortex.CollapseNullable
import Strata.Languages.Cortex.HeapProps
import all Strata.Languages.Cortex.LowerComposites

/-! # Class values over an abstract sort with a tag

The first half of the composite lowering. A class value becomes a value of the abstract sort
`$Composite`, which has no null, and its class a value of an opaque sort of tags, read by the tag
function `$Composite.tag`. On the routes that run `ConcretizeRef`, the sort of tags and the tag
constants have internal names, `$Tag` and `$Tag.C`, which it replaces, as a program may declare
names of the heap API of Core (`type Ref; type Tag;`) for its own types there. On the route over
the heap API they have the names of Core's heap API (`heapApiPass`): `Tag`, `C$Tag` for a class
`C` (`Sem.tagConst`), and `Array$Tag$…` for an array type (`Sem.arrayTagName`). The pass refuses
a program that declares or uses a name of the internal vocabulary (`isInternalName`): front ends
must not use these names.

- every `$Any…` type becomes `$Composite`, except, on the route over the heap API, inside an array
  type, which keeps the element type it has in the source (`keepArrays`), so that distinct array
  types keep distinct tags;
- every class `C` becomes the constrained type `{o : $Composite | $Composite.tag(o) ∈
  subclasses(C)}`: the tag of `o` is the tag of a subtype of `C`, a class or an array type;
- every nullable reference type `NullableRef<C>` at a class `C` becomes the constrained type
  `NullableRef$C = {n : NullableRef<$Composite> | isNull(n) || $Composite.tag(value!(n)) ∈
  subclasses(C)}` (`nullableConstraint`): the reference is null or holds an object of a subtype
  of `C`. Like a class constraint it is free: assumed where a value of the type enters, never
  asserted, since the front end states the type of each reference. Its `component` is `C`, so an
  `Array<NullableRef<C>>` is a subtype of `Array<NullableRef<D>>` when `C` is a subtype of `D`
  and arrays are covariant; its witness is `Null()`. Likewise `NullableRef<A>` at an array type
  `A` becomes `NullableRef$Array$…` (the name `mangledName` gives `A`), whose payload is an array
  of a subtype of `A`. A payload that is neither, `NullableRef<int>` say, stays a datatype
  instance. On the route over the heap API a `NullableRef<C>` inside an array type stays, like
  every type there (`keepArrays`);
- every array type `Array<T>` of the program gets the constrained type `Array$…`, the name
  `conTyName?` gives it, `{o : $Composite | $Composite.tag(o) ∈ subtypes(Array<T>)}`: the tag of
  `o` is the tag of an array type of the program that is a subtype of `Array<T>`
  (`arrayConstraint`), so that an array type is read through its constrained base like a class;
- the pass declares the sort of tags, `type $Composite`, a tag constant for each class and each
  array type, and `$Composite.tag` with the axioms that the tag constants are pairwise distinct
  (`tagDecls`). It declares no reference.

`ConcretizeRef` then replaces `$Composite` and `$Tag` by their concrete representations, the
datatypes `$Composite` and `$TypeTag`; the two passes together are the composite lowering of
`LowerComposites.run`. On the route over the heap API, `lowerNullable` declares the references
instead (`refDecls`): Core's `Ref` and `Ref.null`.
-/

namespace Cortex.LowerCompositesRef

open Imperative Lambda
open Cortex.LowerComposites (arrayTypes arrayTag compositeBinder compositeTy compositeCtor
  typeTagTy)

public section

/-- The internal name of the sort of references, reserved on every route
(`isInternalName`). -/
def refTy : String := "$Ref"
/-- The internal name of the sort of class tags, which `ConcretizeRef` replaces. -/
def tagTy : String := "$Tag"
/-- The internal name of a null reference, reserved on every route (`isInternalName`). -/
def nullName : String := "$Null"
/-- The internal name of `$Composite.tag : $Composite → Tag`, the tag of a class value.
`$Composite` (`compositeTy`) is the sort of the class values, which have no null. -/
def compositeTagName : String := "$Composite.tag"

/-- The internal name of the tag constant of the class or array type named `c`, which
`ConcretizeRef` replaces. -/
def tagName (c : TypeName) : String := s!"$Tag.{c}"

/-- The names of the sort of tags and of the tag constants that `run` declares. -/
structure Vocab where
  /-- The sort of tags. -/
  tagTy : String
  /-- The tag constant of the class or array type named `c` (`arrayTag` for an array type). -/
  tagName : TypeName → String
  /-- The tag of a class value. -/
  compositeTagName : String

/-- The internal names `$Tag` and `$Tag.C`, which `ConcretizeRef` replaces by the datatype
`$TypeTag` and its constructors. -/
def internal : Vocab := ⟨tagTy, tagName, compositeTagName⟩

/-- The final element type, on the route over the heap API, of the element type `t` of an array
type of `p`, were the passes to rewrite element types: `NullableRef` at a reference payload
becomes `Ref` (`lowerNullable`) and `$Composite` becomes `Ref` (`ExposeRef`). The route does not
name tags by it: the passes keep the element types of array types (`keepArrays`). -/
def heapApiElemTy (p : UnorderedProgram) (t : LMonoTy) : LMonoTy :=
  mapMonoTy (fun n => if n == compositeTy then some (tcon "Ref") else none)
    (CollapseNullable.collapseTy p (tcon "Ref") t)

mutual
/-- `t` with each type `u` that is no array type and lies in no array type replaced by `r u` when
that is defined, the outer types first: an array type is kept whole. On the route over the heap
API the passes that rewrite types (`run`, `lowerNullable`) rewrite them so, and so keep the element
type that each array type has in the source, until `dropArrayTypesToRef` makes it `Ref`. The tag
of an array type is named after that element type (`heapApiVocab`), as the relation names the tag
of a new array (`Sem.arrayTagT`), so that `Array<NullableRef<$AnyFoo>>` and
`Array<NullableRef<$AnyBar>>`, or `Array<NullableRef<A>>` and `Array<NullableRef<B>>`, keep
distinct tags. -/
def keepArrays (r : LMonoTy → Option LMonoTy) : LMonoTy → LMonoTy
  | t@(.tcons n args) =>
    if (arrayElem? t).isSome then t else (r t).getD (.tcons n (keepArraysList r args))
  | t => t

/-- `keepArrays` on each type of a list. -/
def keepArraysList (r : LMonoTy → Option LMonoTy) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => keepArrays r t :: keepArraysList r ts
end

/-- The names of Core's heap API, on the route over it, for a program whose array types are
`arrays`: the sort `Tag`, the tag constant `C$Tag` of a class `C` (`Sem.tagConst`), and the tag
constant `Sem.arrayTagName e` of the array type `Array<e>` named `c` (`arrayTag`), the tag the
relation gives a new array of `e` (`Sem.arrayTagT`); and `Composite.tag`, the tag of a class
value (`Sem.tagOfT`), which `ExposeRef` renames `Ref.tag`. The program is not read. Distinct array
types of `arrays` have distinct tag constants (`heapApiVocab_arrayTag_inj`), and none is that of a
class (`heapApiVocab_arrayTag_ne`). -/
def heapApiVocab (_p : UnorderedProgram) (arrays : List LMonoTy) : Vocab :=
  ⟨"Tag", fun c => match (arrays.find? (arrayTag · == c)).bind arrayElem? with
    | some e => Sem.arrayTagName e
    | none => s!"{c}$Tag", "Composite.tag"⟩

/-- A type with the element type `e` is `Array<e>`. -/
private theorem eq_arrayTy {a e : LMonoTy} (h : arrayElem? a = some e) : a = arrayTy e := by
  unfold arrayElem? at h
  split at h <;> simp_all [arrayTy]

/-- Distinct array types have distinct names `arrayTag` (`Sem.mangle_array_inj`). -/
theorem arrayTag_inj {a b : LMonoTy} (ha : (arrayElem? a).isSome) (hb : (arrayElem? b).isSome)
    (h : arrayTag a = arrayTag b) : a = b := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hb
  rw [eq_arrayTy he, eq_arrayTy hf] at h ⊢
  rw [Sem.mangle_array_inj (x := e) (y := f) (by simpa [arrayTag, arrayTy] using h)]

/-- The array type of a list `arrays` of array types that `heapApiVocab` finds by the name of an
array type `a` of `arrays` is `a` (`arrayTag_inj`). -/
private theorem find?_arrayTag {arrays : List LMonoTy}
    (hs : ∀ x ∈ arrays, (arrayElem? x).isSome) {a : LMonoTy} (ha : a ∈ arrays) :
    arrays.find? (arrayTag · == arrayTag a) = some a := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := (arrayTag · == arrayTag a))).2 ⟨a, ha, beq_self_eq_true _⟩)
  have hm := List.mem_of_find?_eq_some hx
  rw [hx, arrayTag_inj (hs x hm) (hs a ha) (by simpa using List.find?_some hx)]

/-- Two array types of a list `arrays` of array types with one tag constant on the route over the
heap API (`heapApiVocab`) are equal. -/
theorem heapApiVocab_arrayTag_inj {p : UnorderedProgram} {arrays : List LMonoTy}
    (hs : ∀ x ∈ arrays, (arrayElem? x).isSome) {a b e f : LMonoTy} (ha : a ∈ arrays)
    (hb : b ∈ arrays) (he : arrayElem? a = some e) (hf : arrayElem? b = some f)
    (hk : (heapApiVocab p arrays).tagName (arrayTag a) =
      (heapApiVocab p arrays).tagName (arrayTag b)) : a = b := by
  simp only [heapApiVocab, find?_arrayTag hs ha, find?_arrayTag hs hb, Option.bind_some, he, hf]
    at hk
  rw [eq_arrayTy he, eq_arrayTy hf, Sem.arrayTagName_inj hk]

/-- The tag constant of an array type of a list `arrays` of array types on the route over the
heap API (`heapApiVocab`) is not that of a name `c` of no array type of `arrays`, such as a
class. -/
theorem heapApiVocab_arrayTag_ne {p : UnorderedProgram} {arrays : List LMonoTy}
    (hs : ∀ x ∈ arrays, (arrayElem? x).isSome) {a e : LMonoTy} {c : TypeName} (ha : a ∈ arrays)
    (he : arrayElem? a = some e) (hc : arrays.find? (arrayTag · == c) = none) :
    (heapApiVocab p arrays).tagName (arrayTag a) ≠ (heapApiVocab p arrays).tagName c := by
  simp only [heapApiVocab, find?_arrayTag hs ha, hc, Option.bind_some, Option.bind_none, he]
  exact Sem.arrayTagName_ne_tagName e c

/-- A typed operator of the internal vocabulary. -/
def typedOp (name : String) (ty : LMonoTy) : Expr :=
  .op Core.coreLoc ⟨name, ()⟩ (some ty)

/-- A typed application of an operator of the internal vocabulary. -/
def typedCall (name : String) (ty : LMonoTy) (args : List Expr) : Expr :=
  mkApp (typedOp name ty) args

/-- The tag constant of `c`. -/
def tagOf (c : TypeName) (v : Vocab := internal) : Expr := mkOpAt (v.tagName c) (tcon v.tagTy)

/-- `$Composite.tag(e)`. -/
def compositeTagOf (e : Expr) (v : Vocab := internal) : Expr :=
  mkCallAt v.compositeTagName (.arrow (tcon compositeTy) (tcon v.tagTy)) [e]

/-- For each class `t`, the composites of `p` that are subtypes of `t`
(`UnorderedProgram.isSubtype`), in the reverse order of `p.composites`: the supertypes of each
composite are found once (`reachBy` over `parentsMap`), so the map takes the time of its size. -/
def subclassesRev (p : UnorderedProgram) : Std.HashMap TypeName (List TypeName) :=
  let pm := p.parentsMap
  p.composites.foldl (fun m c =>
    let sups : Std.HashSet TypeName :=
      Std.HashSet.ofList (reachBy pm (p.composites.length + 1) [c.name])
    sups.fold (fun m t => m.insert t (c.name :: m.getD t [])) m) {}

/-- One step of `subclassesRev`: the fold over the supertypes `s` of `x` puts `x` first in the
list of each of them and leaves the other lists as they are. -/
theorem fold_prepend_getD (s : Std.HashSet TypeName) (x c : TypeName)
    (m : Std.HashMap TypeName (List TypeName)) :
    (s.fold (fun m t => m.insert t (x :: m.getD t [])) m).getD c [] =
      if c ∈ s then x :: m.getD c [] else m.getD c [] := by
  suffices h : ∀ (l : List TypeName) (m : Std.HashMap TypeName (List TypeName)), l.Pairwise (fun a b => (a == b) = false) →
      (l.foldl (fun m t => m.insert t (x :: m.getD t [])) m).getD c [] =
        if c ∈ l then x :: m.getD c [] else m.getD c [] by
    rw [Std.HashSet.fold_eq_foldl_toList, h _ m s.distinct_toList]
    simp only [Std.HashSet.mem_toList]
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro m hd
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hd
    rw [List.foldl_cons, ih _ hl]
    by_cases hc : c = a
    · subst hc
      have : c ∉ l := fun h => by simpa using ha c h
      simp [this]
    · have : (a == c) = false := by simpa using Ne.symm hc
      by_cases hm : c ∈ l <;> simp [hc, hm, Std.HashMap.getD_insert, this]

/-- `subclassesRev p` lists, for each class `c`, the composites of `p` that are subtypes of `c`
(`UnorderedProgram.isSubtype`) in the reverse order of `p.composites`. -/
theorem subclassesRev_getD (p : UnorderedProgram) (c : TypeName) :
    ((subclassesRev p).getD c []).reverse =
      (p.composites.filter (p.isSubtype ·.name c)).map (·.name) := by
  suffices h : ∀ (cs : List CompositeDecl) (m : Std.HashMap TypeName (List TypeName)),
      (cs.foldl (fun m d =>
        (Std.HashSet.ofList (reachBy p.parentsMap (p.composites.length + 1) [d.name])).fold
          (fun m t => m.insert t (d.name :: m.getD t [])) m) m).getD c [] =
      ((cs.filter (p.isSubtype ·.name c)).map (·.name)).reverse ++ m.getD c [] by
    simpa [subclassesRev] using congrArg List.reverse (h p.composites {})
  intro cs
  induction cs with
  | nil => simp
  | cons d cs ih =>
    intro m
    rw [List.foldl_cons, ih, fold_prepend_getD]
    simp only [Std.HashSet.mem_ofList, ← isSubtypeBy_eq_reach, ← UnorderedProgram.isSubtype_eq_by]
    by_cases h : p.isSubtype d.name c <;> simp [h]

/-- The subtypes of the class `c`: the classes of `subs`, built by `subclassesRev`, in the order
of `p.composites`, then the array types of `arrays` (`descendantsBy_subclassesRev`). -/
def descendantsBy (p : UnorderedProgram) (arrays : List LMonoTy)
    (subs : Std.HashMap TypeName (List TypeName)) (c : TypeName) : List TypeName :=
  (subs.getD c []).reverse ++ (arrays.filter fun a => p.isSubtypeTy a (tcon c)).map arrayTag

/-- Over `subclassesRev p`, `descendantsBy` lists the subtypes `LowerComposites.descendants`
lists, in the same order. -/
theorem descendantsBy_subclassesRev (p : UnorderedProgram) (arrays : List LMonoTy)
    (c : TypeName) :
    descendantsBy p arrays (subclassesRev p) c = LowerComposites.descendants p arrays c := by
  simp only [descendantsBy, subclassesRev_getD, LowerComposites.descendants_eq]

/-- The constraint of the class `c` on the class value `$composite`: its tag is the tag of a
subtype of `c` (`descendantsBy`, over `subs` built by `subclassesRev`, which lists the subtypes
`LowerComposites.descendants` lists: `descendantsBy_subclassesRev`), as
`LowerComposites.tagTest` states it. -/
def tagConstraint (p : UnorderedProgram) (arrays : List LMonoTy)
    (subs : Std.HashMap TypeName (List TypeName)) (c : TypeName) (v : Vocab := internal) : Expr :=
  let tag := compositeTagOf (mkFvar compositeBinder) v
  let ds := descendantsBy p arrays subs c
  match ds.map (fun d => (Lambda.LExpr.eq Core.coreLoc tag (tagOf d v) : Expr)) with
  | [] => ff
  | e :: es => es.foldl mkOr e

/-- The constrained type of the class `c` over class values:
`{o : $Composite | $Composite.tag(o) ∈ subclasses(c)}`. -/
def classConstraint (p : UnorderedProgram) (arrays : List LMonoTy)
    (subs : Std.HashMap TypeName (List TypeName)) (v : Vocab) (c : CompositeDecl) :
    ConstrainedDecl :=
  { name := c.name, base := mono (tcon compositeTy), binder := ⟨compositeBinder, ()⟩,
    constraint := tagConstraint p arrays subs c.name v, free := true }

/-- The tags of the array types of `arrays` that are subtypes of the array type `a`
(`UnorderedProgram.isSubtypeTy`), `a` included: the array part of `LowerComposites.descendants`,
at an array type, of which no class is a subtype. -/
def arrayDescendants (p : UnorderedProgram) (arrays : List LMonoTy) (a : LMonoTy) :
    List TypeName :=
  (arrays.filter fun b => p.isSubtypeTy b a).map arrayTag

/-- The constraint of the array type `a` on the class value `$composite`: its tag is the tag of
an array type that is a subtype of `a` (`arrayDescendants`), as `tagConstraint` states it for a
class. -/
def arrayTagConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (v : Vocab)
    (a : LMonoTy) : Expr :=
  let tag := compositeTagOf (mkFvar compositeBinder) v
  match (arrayDescendants p arrays a).map
      (fun d => (Lambda.LExpr.eq Core.coreLoc tag (tagOf d v) : Expr)) with
  | [] => ff
  | e :: es => es.foldl (fun acc x =>
      mkApp (LocExpr.ofCore (Lambda.boolOrFunc (T := Core.CoreLParams)).opExpr) [acc, x]) e

/-- The constrained type of the array type `a` over class values, named `mangledName a`, the name
`conTyName?` gives `a`: `{o : $Composite | $Composite.tag(o) ∈ subtypes(a)}`. -/
def arrayConstraint (p : UnorderedProgram) (arrays : List LMonoTy) (v : Vocab) (a : LMonoTy) :
    ConstrainedDecl :=
  { name := mangledName a, base := mono (tcon compositeTy), binder := ⟨compositeBinder, ()⟩,
    constraint := arrayTagConstraint p arrays v a, free := true }

/-- `p`, the output of a pass that maps the types of its input by `m`, with the constrained type
of each array type `a` of `arrays` (the array types of the input) moved to `m a`: it is renamed
`mangledName (m a)`, the name `conTyName?` gives `m a`. Array types that `m` maps to one type get
one constrained type, the disjunction of their constraints. On the route over the heap API the
passes keep every array type whole (`keepArrays`), so `m` maps each one to itself, and no two
array types share a name (`arrayTag_inj`): no constrained type moves or merges there. -/
def moveArrayVocab (arrays : List LMonoTy) (m : LMonoTy → LMonoTy) (p : UnorderedProgram) :
    UnorderedProgram :=
  let cs := p.constrained.map fun c =>
    match arrays.find? (mangledName · == c.name) with
    | some a => { c with name := mangledName (m a) }
    | none => c
  let cs := cs.foldl (fun acc c =>
    if Sem.isArrayName c.name && acc.any (·.name == c.name) then
      acc.map fun d => if d.name == c.name then
        { d with constraint := Sem.orT d.constraint c.constraint } else d
    else acc ++ [c]) []
  { p with constrained := cs }

/-- A function without a body: a constant when it has no inputs. -/
def opaqueFunc (name : String) (inputs : List (Core.Expression.Ident × LMonoTy))
    (output : LMonoTy) (axioms : List Expr := []) : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨name, ()⟩ (inputs := inputs) (output := output)
    (axioms := axioms.filterMap LocExpr.toCore?)

/-- `!(a == b)` for every pair of distinct tag constants of `tags`. -/
def distinctTags (tags : List TypeName) (v : Vocab := internal) : List Expr :=
  let rec go : List TypeName → List Expr
    | [] => []
    | a :: rest =>
        rest.map (fun b => mkNot (Lambda.LExpr.eq Core.coreLoc (tagOf a v) (tagOf b v))) ++ go rest
  go tags

/-- The declarations of the vocabulary of class values: the sorts of tags and `$Composite`, the
tag constants of `tags`, one per name (`Vocab.tagName`), and `$Composite.tag` with the axioms that
the tag constants are pairwise distinct, each constant before the axioms that mention it. -/
def tagDecls (tags : List TypeName) (v : Vocab := internal) :
    List TypeConstructor × List (LFunc Core.CoreLParams) :=
  let tags := tags.foldl (fun acc t =>
    if acc.any (v.tagName · == v.tagName t) then acc else acc ++ [t]) []
  ([{ name := v.tagTy, params := [] }, { name := compositeTy, params := [] }],
   tags.map (fun t => opaqueFunc (v.tagName t) [] (tcon v.tagTy)) ++
    [opaqueFunc v.compositeTagName [(⟨"o", ()⟩, tcon compositeTy)] (tcon v.tagTy)
      (distinctTags tags v)])

/-- The internal name `$Ref.ofComposite`, reserved on every route (`isInternalName`). -/
def refOfCompositeName : String := "$Ref.ofComposite"
/-- The internal name `$Ref.composite`, reserved with every name it prefixes
(`isInternalName`). -/
def refCompositeName : String := "$Ref.composite"

/-- The internal name of `$Ref.value : Ref → Ref`, the identity with the precondition that the
reference is not `Ref.null`, the unwrap of Laurel's safe destructor `NullableRef..value`. -/
def refValueName : String := "$Ref.value"

/-- Core's sort of references, `Ref`. -/
def apiRefTy : LMonoTy := tcon "Ref"

/-- Core's null reference, `Ref.null`. -/
def apiNull : Expr := typedOp "Ref.null" apiRefTy

/-- `$Ref.value(e)`. -/
def refValueOf (e : Expr) : Expr :=
  typedCall refValueName (.arrow apiRefTy (tcon compositeTy)) [e]

/-- `$Ref.composite(e)`, the unsafe unwrap of Laurel's `NullableRef..value!`. -/
def refCompositeOf (e : Expr) : Expr :=
  typedCall refCompositeName (.arrow apiRefTy (tcon compositeTy)) [e]

/-- The name of the value of the unsafe unwrap `$Ref.composite` at `Ref.null`. -/
def compositeNullName : String := s!"{refCompositeName}$null"

/-- The unsafe unwrap once `$Composite` and `NullableRef` are `Ref`: a constant
`$Ref.composite$null` with the axiom that it is not `Ref.null`, and `$Ref.composite(r)` defined as
`if r == Ref.null then $Ref.composite$null else r`. Its value is `r` when `r` is not `Ref.null`,
and otherwise a reference that is not `Ref.null` and that nothing else constrains. The unwrap of
`Null` must not be `Ref.null`: in the relation `value!(Null())` is an unknown object, and
`Ref.null` would decide its identity and its type tests, so that assertions on it that fail in the
source would pass. -/
def compositeDecls : List (LFunc Core.CoreLParams) :=
  let m := Core.coreLoc
  let c : Expr := typedOp compositeNullName apiRefTy
  let x : Expr := .read m (.var ⟨"r", ()⟩) (some apiRefTy)
  [opaqueFunc compositeNullName [] apiRefTy [Sem.notT (.eq m c apiNull)],
   LFuncG.mk ⟨refCompositeName, ()⟩ (inputs := [(⟨"r", ()⟩, apiRefTy)]) (output := apiRefTy)
     (body := LocExpr.toCore? (.ite m (.eq m x apiNull) c x))]

/-- `$Ref.value(r) := $Ref.composite(r)`, with the precondition `!(r == Ref.null)`, whose call a
verifier checks: the safe destructor of a nullable reference once `$Composite` and `NullableRef`
are `Ref`. -/
def refValueFunc : LFunc Core.CoreLParams :=
  let r : Expr := .read Core.coreLoc (.var ⟨"r", ()⟩) (some apiRefTy)
  let notNull : Expr := mkApp (LocExpr.ofCore (Lambda.boolNotFunc (T := Core.CoreLParams)).opExpr)
    [.eq Core.coreLoc r apiNull]
  LFuncG.mk ⟨refValueName, ()⟩ (inputs := [(⟨"r", ()⟩, apiRefTy)]) (output := apiRefTy)
    (body := LocExpr.toCore? (typedCall refCompositeName (.arrow apiRefTy apiRefTy) [r]))
    (preconditions := (LocExpr.toCore? notNull).toList.map fun e => ⟨e, default⟩)

/-- The declarations of the reference vocabulary, which the back end of the route over the heap
API declares (`lowerNullable`): Core's sort of references `Ref` and its `Ref.null`, the unsafe
unwrap `$Ref.composite` (`compositeDecls`) and `$Ref.value` (`refValueFunc`). -/
def refDecls : List TypeConstructor × List (LFunc Core.CoreLParams) :=
  ([{ name := "Ref", params := [] }],
    opaqueFunc "Ref.null" [] apiRefTy :: compositeDecls ++ [refValueFunc])

/-- A name of the internal vocabulary: `$Tag`, `$Composite`, `$Composite.tag`, a tag constant
`$Tag.C`, `$Ref`, `$Null`, or one of `$Ref.ofComposite`, `$Ref.composite`, `$Ref.composite$null`,
`$Ref.value`, which the route over the heap API declares; or a name of the concrete
representation, which `ConcretizeRef` introduces whatever the program: the datatype
`$Composite`, its constructor `$MkComposite`, its destructors `$Composite..f`, `$TypeTag`, its
constructor `$MkTypeTag` and its testers `$TypeTag..f`. -/
def isInternalName (n : String) : Bool :=
  n == refTy || n == tagTy || n == nullName || n == compositeTagName || n.startsWith "$Tag." ||
    n == refOfCompositeName || n.startsWith refCompositeName || n == refValueName ||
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


/-- The name of the constrained type of `NullableRef<T>` at the payload `T`, a class or an array
type: `NullableRef$C` at the class `C`, `NullableRef$Array$…` at an array type (`mangledName`).
The prefix `NullableRef$` is reserved for these names (`isNullableTyName`). -/
def nullableTyName (t : LMonoTy) : String := s!"{Sem.nullableName}${mangledName t}"

/-- The name `n` has the prefix `NullableRef$` of the constrained types of `nullableTyName`. -/
def isNullableTyName (n : String) : Bool := n.startsWith s!"{Sem.nullableName}$"

/-- The nullable reference type `NullableRef<$Composite>`, the base of the constrained type of
each `NullableRef<C>`, and the type of its testers and destructors once the classes are erased. -/
def nullableBaseTy : LMonoTy := .tcons Sem.nullableName [tcon compositeTy]

/-- `t` is a payload that `NullableRef<t>` constrains: a class of `p` or an array type. -/
def isNullablePayload (p : UnorderedProgram) : LMonoTy → Bool
  | .tcons c [] => Sem.isClassName p c
  | t => (arrayElem? t).isSome

mutual
/-- `t` with every `NullableRef<T>` at a payload `T` (`isNullablePayload`, of `T` once rewritten
itself) that `ok` accepts made the constrained type `nullableTyName T`, innermost first. With
`keepArrays`, as on the route over the heap API, an array type is kept whole
(`LowerCompositesRef.keepArrays`): a payload that is an array type is the source array type. -/
def lowerNullableTy (p : UnorderedProgram) (ok : LMonoTy → Bool) (keepArrays : Bool) :
    LMonoTy → LMonoTy
  | t@(.tcons n args) =>
    if keepArrays && (arrayElem? t).isSome then t else
    let args := lowerNullableTyList p ok keepArrays args
    match n == Sem.nullableName, args with
    | true, [t] => if isNullablePayload p t && ok t then tcon (nullableTyName t) else .tcons n args
    | _, _ => .tcons n args
  | t => t

/-- `lowerNullableTy` on each type of a list. -/
def lowerNullableTyList (p : UnorderedProgram) (ok : LMonoTy → Bool) (keepArrays : Bool) :
    List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => lowerNullableTy p ok keepArrays t :: lowerNullableTyList p ok keepArrays ts
end

mutual
/-- The payloads of the types `NullableRef<T>` that `t` mentions, `t` itself included, that
`lowerNullableTy` (with `keepArrays`) constrains, each as it rewrites it: with `keepArrays`, none
inside an array type. -/
def nullablePayloadsIn (p : UnorderedProgram) (keepArrays : Bool) : LMonoTy → List LMonoTy
  | t@(.tcons n args) =>
    if keepArrays && (arrayElem? t).isSome then [] else
    nullablePayloadsInList p keepArrays args ++
    (match n == Sem.nullableName, args with
      | true, [t] =>
        let t := lowerNullableTy p (fun _ => true) keepArrays t
        if isNullablePayload p t then [t] else []
      | _, _ => [])
  | _ => []

/-- `nullablePayloadsIn` on each type of a list. -/
def nullablePayloadsInList (p : UnorderedProgram) (keepArrays : Bool) : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => nullablePayloadsIn p keepArrays t ++ nullablePayloadsInList p keepArrays ts
end

/-- The payloads `T` such that `p` declares something of the type `NullableRef<T>` (a field, a
constrained type, a datatype, a function, a global, a parameter or a command) and
`lowerNullableTy` (with `keepArrays`) constrains it, each once: the classes in the order of
`p.composites`, then the array types in the order of their first mention. A `NullableRef<T>`
written only inside an expression (a binder of a quantifier, say) does not count, nor, with
`keepArrays`, one written only as the element type of an array command: `run` leaves it a
datatype instance. -/
def nullablePayloads (p : UnorderedProgram) (keepArrays : Bool) : List LMonoTy :=
  let ty := fun (t : LTy) => match t with | .forAll _ m => nullablePayloadsIn p keepArrays m
  let params := fun (ps : List (Core.Expression.Ident × LTy)) => ps.flatMap (ty ·.2)
  let base : Imperative.Cmd CortexExpression → List LMonoTy := fun
    | .init _ t _ _ => ty t
    | _ => []
  -- with `keepArrays` the element types the array commands state are not rewritten (`run` maps
  -- them by `id`), so they declare no payload
  let cmd : IRCmd → List LMonoTy := fun
    | .cmd c => base c
    | .instanceOf _ _ t _ => ty t
    | .newArray _ t _ _ | .readElem _ _ _ t _ | .writeElem _ _ _ t _ => if keepArrays then [] else ty t
    | _ => []
  let found := p.composites.flatMap (·.fields.flatMap (ty ·.ty)) ++
    p.constrained.flatMap (fun c =>
      ty c.base ++ (c.component.map (nullablePayloadsIn p keepArrays)).getD []) ++
    p.datatypes.flatMap (·.constrs.flatMap (·.args.flatMap (nullablePayloadsIn p keepArrays ·.2))) ++
    p.functions.flatMap (fun f =>
      f.inputs.flatMap (nullablePayloadsIn p keepArrays ·.2) ++
        nullablePayloadsIn p keepArrays f.output) ++
    params p.globals ++ p.globalInit.flatMap base ++
    p.procedures.flatMap fun pr =>
      params pr.inputs ++ params pr.outputs ++
        (pr.body.map (·.cfg.blocks.flatMap (·.2.cmds.flatMap cmd))).getD []
  (p.composites.map (tcon ·.name)).filter found.contains ++
    (found.filter fun t => (arrayElem? t).isSome).eraseDups

/-- The constraint of `NullableRef<T>` on the nullable reference `$nullable`, at the payload `T`,
a class or an array type: it is `Null`, or the tag of its payload is the tag of a subtype of `T`
(`tagConstraint` on `value!($nullable)` at a class, `arrayTagConstraint` at an array type).
`isNull` is the tester of `Null` of the program's `NullableRef` datatype (`isNull` for the Java
prelude's, `NullableRef..isNull` for Laurel's). -/
def nullableConstraint (p : UnorderedProgram) (arrays : List LMonoTy)
    (subs : Std.HashMap TypeName (List TypeName)) (isNull : String) (v : Vocab) (t : LMonoTy) :
    ConstrainedDecl :=
  let n : Expr := mkFvar nullableBinder
  let value := typedCall s!"{Sem.nullableName}..value!" (.arrow nullableBaseTy (tcon compositeTy)) [n]
  let tag := compositeTagOf value v
  let ds := match t with
    | .tcons c [] => descendantsBy p arrays subs c
    | a => arrayDescendants p arrays a
  let isT := match ds.map (fun d => (Lambda.LExpr.eq Core.coreLoc tag (tagOf d v) : Expr)) with
    | [] => ff
    | e :: es => es.foldl mkOr e
  { name := nullableTyName t, base := mono nullableBaseTy, binder := ⟨nullableBinder, ()⟩,
    constraint := mkOr (typedCall isNull (.arrow nullableBaseTy .bool) [n]) isT, free := true,
    witness := some (typedOp "Null" nullableBaseTy), component := some t }
where
  /-- The binder of the constraint. -/
  nullableBinder : String := "$nullable"

/-- The composite lowering's first half, on a program that passes `refuseInternalNames`: every
`$Any…` type becomes `$Composite`, every class `C` becomes the constrained type
`{o : $Composite | $Composite.tag(o) ∈ subclasses(C)}` (`classConstraint`), every
`NullableRef<T>` at a class or an array type `T` the constrained type `NullableRef$…` of
`nullableConstraint`, every array type of the program the constrained type of
`arrayConstraint`, and the vocabulary `tagDecls` is declared, with the internal names
(`internal`), or, with `heapApi`, with the names of Core's heap API (`heapApiVocab`). With
`heapApi`, the `$Any…` and `NullableRef<T>` types inside array types and the element types of
the array commands stay (`keepArrays`), so that each array type of the output is one of the
input, named and tagged after its element type there: `Array<NullableRef<$AnyFoo>>` and
`Array<NullableRef<$AnyBar>>` keep two tags. Distinct array types have distinct names
(`arrayTag_inj`), so that `Array<A$B>` of a class `A$B` and `Array<A<B>>` keep two constrained
types and two tags. It refuses a program that declares a type with a name `Array$…` of such a
constrained type (`Sem.isArrayName`) or `NullableRef$…` (`isNullableTyName`). -/
def run (p : UnorderedProgram) (heapApi : Bool := false) : Except String UnorderedProgram := do
  refuseInternalNames p
  let tyNames := p.composites.map (·.name) ++ p.constrained.map (·.name) ++
    p.datatypes.map (·.name) ++ p.opaqueTypes.map (·.name)
  if let some n := tyNames.find? Sem.isArrayName then
    throw s!"the prefix `Array$` is reserved for array types: the program declares the type '{n}'"
  if let some n := tyNames.find? isNullableTyName then
    throw s!"the prefix `NullableRef$` is reserved for nullable reference types: the program \
      declares the type '{n}'"
  let any := fun n => if n.startsWith "$Any" then some (tcon compositeTy) else none
  -- `NullableRef<T>` at a class or an array type `T` becomes `NullableRef$…` where the program's
  -- `NullableRef` datatype declares `Null`; without the datatype the type has no tester to
  -- constrain.
  let hasNull := match p.datatypes.find? (·.name == Sem.nullableName) with
    | some d => d.constrs.any (·.name.name == "Null")
    | none => false
  let payloads := if hasNull then nullablePayloads p heapApi else []
  let isNull := match p.datatypes.find? (·.name == Sem.nullableName) with
    | some d => ((d.constrs.find? (·.name.name == "Null")).map (·.testerName)).getD "isNull"
    | none => "isNull"
  let nullables := if hasNull then lowerNullableTy p payloads.contains heapApi else id
  let q := if heapApi then
      p.mapMonoTys (nullables ∘ keepArrays fun | .tcons n [] => any n | _ => none) (elem := id)
    else p.mapMonoTys (nullables ∘ mapMonoTy any)
  -- an array type that is only a payload has left `q`'s types: it keeps its tag and constraint
  let arrays := (arrayTypes q ++ payloads.filter fun t => (arrayElem? t).isSome).eraseDups
  let v := if heapApi then heapApiVocab q arrays else internal
  let (types, funcs) := tagDecls (p.composites.map (·.name) ++ arrays.map arrayTag) v
  let subs := subclassesRev p
  pure { q with
    constrained := p.composites.map (classConstraint p arrays subs v) ++
      payloads.map (nullableConstraint p arrays subs isNull v) ++
      arrays.map (arrayConstraint p arrays v) ++ q.constrained
    opaqueTypes := types ++ q.opaqueTypes
    functions := funcs ++ q.functions }

def pass : Pass := Pass.onUnordered "LowerCompositesRef" run

/-- `run` with the names of Core's heap API, on the route over it. -/
def heapApiPass : Pass := Pass.onUnordered "LowerCompositesRef" (run · true)

/-- On the route over the heap API, after `HeapExplicit`: the reference vocabulary `refDecls` is
declared, and `NullableRef<C>` at a class `C` becomes `Ref`, except inside an array type, which
keeps its element type until `dropArrayTypesToRef` (`keepArrays`). `Null()` becomes `Ref.null`,
`NonNull(o)` becomes `o`, a value of `$Composite`, which `ExposeRef` then makes `Ref`,
`value!(n)` becomes `$Ref.composite(n)`, not `n`, so that the unwrap of `Null` is an unknown
reference that is not `Ref.null` (`compositeDecls`), `isNonNull(n)` becomes `!(n == Ref.null)`, `isNull(n)` becomes `n == Ref.null`, and
`value(n)` becomes `$Ref.value(n)`, which keeps its precondition that `n` is not `Ref.null`
(`refValueFunc`). -/
def lowerNullable (p : UnorderedProgram) : UnorderedProgram :=
  let m := keepArrays fun t => if CollapseNullable.isNullableRef p t then some apiRefTy else none
  let q := CollapseNullable.runWith p m id apiNull id refCompositeOf refValueOf
  let q := moveArrayVocab (arrayTypes p) m q
  { q with
    opaqueTypes := refDecls.1 ++ q.opaqueTypes
    functions := refDecls.2 ++ q.functions }

/-- `lowerNullable` as a pass. -/
def nullablePass : Pass := Pass.onUnordered "LowerNullable" fun p => .ok (lowerNullable p)

end

end Cortex.LowerCompositesRef
