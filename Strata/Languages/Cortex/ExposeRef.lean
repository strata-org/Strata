/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.ConcretizeRef
public import Strata.Languages.Cortex.Semantics
public import Strata.Languages.Core.HeapSignatures
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicit

/-! # Class values as references

On the route over the heap API, after `HeapExplicit` and `LowerNullable`, in place of
`ConcretizeRef`, which have declared the heap API over objects and the reference vocabulary under
the names of Core's heap API (`Ref`, `Ref.null`, `Tag`, the tag constants `C$Tag` and
`Array$Tag$…`). The pass changes the sort of objects: `$Composite` becomes `Ref`, so that a value
of a class type becomes a reference that is not `Ref.null`; the tag of an object `Composite.tag`
becomes `Ref.tag`, the tag of its reference, and the element field of the arrays of objects is
named after `Ref` (`renameTag`). The constrained type of an array type whose element type changes
is renamed with it (`moveArrayVocab`), so that `conTyName?` still names it. Each class constraint
and each constraint of an array type states that its value is not `Ref.null`: it becomes
`!(o == Ref.null) && tags`. The relation assumes a class or array constraint where a value of the
type enters a procedure (`entryChecks`, `callPostChecks`, the checks after a nondeterministic write
and after a field or element read, `checkedCmd`), so these assumptions are the free
`!= Ref.null` facts of the output, as no object is `Ref.null`. A value of the type `$Composite`
itself, such as a thrown value, has no constraint: the output states only that it is not
`Ref.null` (`compositeT`), as free preconditions, free postconditions and assumptions after its
nondeterministic writes (`assumeComposite`), since the relation gives such a value no tag of the
program (a nondeterministic write chooses any object, allocated or not).

A type test against a class `C` becomes the test that the reference is not `Ref.null` and that
its tag is the tag of a subtype of `C`, the class constraint `!(o == Ref.null) && tags`. A type
test against an array type becomes the test that the reference is not `Ref.null` and that its tag
is the tag of an array type that is a subtype of it.

The route reserves the names of the heap API: `refuseApiNames`, run before `LowerCompositesRef`,
refuses a program that declares or uses one of them, rather than renaming it.
-/

namespace Cortex.ExposeRef

open Imperative Lambda
open Cortex.LowerComposites (arrayTypes)
open Cortex.ConcretizeRef (mapProgramExprs)

public section

/-- The variables a procedure declares: its parameters, locals and handlers' binders. -/
def procVarNames (pr : Procedure) : List String :=
  (pr.inputs ++ pr.outputs).map (·.1.name) ++ (pr.body.toList.flatMap fun b =>
    b.cfg.blocks.flatMap (fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init x _ _ _) => some x.name
      | _ => none) ++ b.handlers.map (·.binder.name))

/-- The variables a program declares: its globals, and each procedure's parameters, locals and
handlers' binders. -/
def varNames (p : UnorderedProgram) : List String :=
  p.globals.map (·.1.name) ++ p.procedures.flatMap procVarNames

/-- The type names the route over the heap API reserves: those of the relation's heap API
(`Sem.heapApiTypeNames`) and of Core's (`Core.Heap.publicTypeNames`). -/
def apiTypeNames : List String := Sem.heapApiTypeNames ++ Core.Heap.publicTypeNames

/-- The test that a name is a name the route over the heap API introduces for the program `p`,
besides the type names (`apiTypeNames`): an operation of the relation's heap API or of Core's
(`Sem.heapApiFuncNames`, `Core.Heap.publicOpNames`), a field constant `C.f` of a field of `p`
(`Sem.fieldConstName`), a tag constant `C$Tag` of a class of `p` (`Sem.refTagNames`) or
`Array$Tag$…` of an array type (`Sem.arrayTagName`), the closedness predicate `$Heap.closed`
(`Sem.closedName`), the length `Array$length` (`Sem.lengthName`) or an element field
`Array$elems$…` of an array (`Sem.elemsName`), the two prefixes reserving every name of that form,
not only those of the array types of `p`; the procedure `Heap.arrayTypes` that mentions the array
types (`HeapExplicit.arrayTypesProc`); or a private function of Core's heap API
(`Core.Heap.privateApiFuncs`): one of the names of `apiNameSet p`, or a name with one of the two
prefixes. A caller that tests many names builds the set once and tests each name in a time
independent of the size of `p`. -/
def isApiNameIn (names : Std.HashSet String) (n : String) : Bool :=
  names.contains n || n.startsWith "Array$Tag$" || n.startsWith "Array$elems$"

/-- The names, besides those of the two prefixes, that `isApiNameIn` reserves for the program `p`,
in a hash set. -/
def apiNameSet (p : UnorderedProgram) : Std.HashSet String :=
  Std.HashSet.ofList (Sem.heapApiFuncNames ++ Core.Heap.publicOpNames ++
    (Sem.programFields p).map (fun (r, _) => Sem.fieldConstName r) ++ Sem.refTagNames p ++
    [Sem.closedName, Sem.lengthName, HeapExplicit.arrayTypesName] ++
    Core.Heap.privateApiFuncs.map (·.name.name))

/-- The name `n` is a name the route over the heap API introduces for the program `p`, besides the
type names (`isApiNameIn`). -/
def isApiName (p : UnorderedProgram) (n : String) : Bool := isApiNameIn (apiNameSet p) n

/-- The route over the heap API refuses a program that declares or uses a name of the heap API
(`apiTypeNames`, `isApiName`), as a type, an operator, a procedure or a variable. This is a
contract of the route with the front ends, as `LowerCompositesRef.refuseInternalNames`: the route
introduces each name of the heap API once, with Core's spelling, and renames none. The
translations from Laurel and from wire programs rename the names a program declares so
(`Cortex.renameApiNames`). -/
def refuseApiNames (p : UnorderedProgram) : Except String Unit := do
  let refuse (what : String) (n : String) : Except String Unit :=
    throw s!"the program {what} '{n}', a name of the heap API"
  let isApi := isApiNameIn (apiNameSet p)
  let api (n : String) : Bool := apiTypeNames.contains n || isApi n
  if let some n := (ProgramNames.declared p ++ varNames p).find? api then refuse "declares" n
  if let some n := (ProgramNames.used p).find? api then refuse "uses" n

/-- The tags, as the relation's terms, of the array types of `arrays` that are subtypes of the
type `t` (`UnorderedProgram.isSubtypeTy`): `Sem.arrayTagT e` for the arrays of the element type
`e`. -/
def arrayTagsBelow (p : UnorderedProgram) (arrays : List LMonoTy) (t : LMonoTy) : List Expr :=
  (arrays.filter fun a => p.isSubtypeTy a t).filterMap fun a => (arrayElem? a).map Sem.arrayTagT

/-- The test that `o` is not `Ref.null` and that its tag is one of `tags`. -/
def tagIn (o : Expr) (tags : List Expr) : Expr :=
  let tests := match tags.map
      (fun d => (Lambda.LExpr.eq Core.coreLoc (Sem.tagOfT o) d : Expr)) with
    | [] => ff
    | e :: es => es.foldl Sem.orT e
  Sem.andT (Sem.notT (Lambda.LExpr.eq Core.coreLoc o Sem.nullRef)) tests

/-- The test that `o` is not `Ref.null` and has the tag of a subtype of the class `c`, built from
the relation's typed terms, so the relation evaluates it: a class tag `Sem.tagConst d` or an
array tag `Sem.arrayTagT e` (`arrayTagsBelow`). -/
def typeTest (p : UnorderedProgram) (arrays : List LMonoTy) (c : TypeName) (o : Expr) : Expr :=
  tagIn o ((p.composites.filter fun d => p.isSubtype d.name c).map (Sem.tagConst ·.name) ++
    arrayTagsBelow p arrays (tcon c))

/-- The type `$Composite` itself, the type of class values that no class constrains, such as
the thrown values of `LowerExceptions` (`$AnyComposite`). -/
def isCompositeTy (t : LTy) : Bool := t == .forAll [] (tcon LowerComposites.compositeTy)

/-- The fact that the sort `$Composite` gives a value `o` that `ExposeRef` erases to `Ref` and
that no class constrains: `o` is not `Ref.null`, as no object is. No tag is assumed: the relation
gives a value of `$Composite` written nondeterministically any object, allocated or not, of any
tag, and an allocated one the tag of a class or of arrays of any element type (`WellTagged`). -/
def compositeT (o : Expr) : Expr := Sem.notT (Lambda.LExpr.eq Core.coreLoc o Sem.nullRef)

/-- The variables of `pr` declared at `$Composite` (`isCompositeTy`): its parameters and the
variables its body initializes, but the temporaries of `HeapExplicit`, whose names have the prefix
`$heap`; none for `Heap.new`, which the translation to Core drops. -/
def compositeVars (pr : Procedure) : List String :=
  if pr.name == HeapExplicit.heapNewName then [] else
  (((pr.inputs ++ pr.outputs).filter (isCompositeTy ·.2)).map (·.1.name) ++
    (pr.body.toList.flatMap fun b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init x t _ _) => if isCompositeTy t then some x.name else none
      | _ => none)).filter (!HeapExplicit.pfx.isPrefixOf ·)

/-- `pr`, whose variables `vars` were declared at `$Composite`, with the facts `compositeT` of
each of them where its value is arbitrary: a free precondition for each input, a free
postcondition for each output, and an assumption after each nondeterministic write. A class
constraint states these facts for a value of a class type (`run`); these state them for a value
that no class constrains. -/
def assumeComposite (vars : List String) (pr : Procedure) : Procedure :=
  let ok (x : String) : Expr := compositeT (mkFvar x)
  let label (x : String) : String := s!"composite_{x}"
  let ins := (pr.inputs.filter fun (x, _) => vars.contains x.name).map (·.1.name)
  let outs := (pr.outputs.filter fun (x, _) => vars.contains x.name).map (·.1.name)
  let ensures := outs.foldl (fun (acc : List Postcondition) x =>
    acc ++ [{ label := freshLabel (label x) ((pr.ensures ++ acc).map (·.label)), cond := ok x,
              free := true }]) []
  let after : IRCmd → List IRCmd
    | c@(.cmd (.init x _ .nondet md)) | c@(.cmd (.set (.var x) .nondet md)) =>
      if vars.contains x.name then [c, .cmd (.assume (label x.name) (ok x.name) md)] else [c]
    | c => [c]
  { pr with
    requires := pr.requires ++ ins.map fun x => { cond := ok x, free := true }
    ensures := pr.ensures ++ ensures
    body := pr.body.map fun b =>
      { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
        (l, { blk with cmds := blk.cmds.flatMap after }) } } }

/-- `e` with the tag of an object, `Composite.tag` (`Sem.tagOfT`), renamed `Ref.tag`, Core's tag of
a reference, and the element field of the arrays of objects renamed after `Ref`. -/
def renameTagExpr (e : Expr) : Expr :=
  mapExpr (fun
    | .op m n ty => if n.name == "Composite.tag" then some (.op m ⟨"Ref.tag", ()⟩ ty)
      else if n.name == Sem.elemsName Sem.compositeTy then
        some (.op m ⟨Sem.elemsName Sem.refTy, ()⟩ ty)
      else none
    | _ => none) e

/-- `p` with `renameTagExpr` applied to every expression, the functions' included, the function
`Composite.tag` renamed `Ref.tag` and the element field of the arrays of objects renamed after
`Ref`. -/
def renameTag (p : UnorderedProgram) : UnorderedProgram :=
  let q := mapProgramExprs renameTagExpr p
  { q with functions := q.functions.map fun fn =>
      let fn := mapFunctionExprs (viaLoc renameTagExpr) fn
      if fn.name.name == "Composite.tag" then { fn with name := ⟨"Ref.tag", ()⟩ }
      else if fn.name.name == Sem.elemsName Sem.compositeTy then
        { fn with name := ⟨Sem.elemsName Sem.refTy, ()⟩ }
      else fn }

/-- The back end of the route over the heap API, after `HeapExplicit` and `LowerNullable`: the sort
of objects `$Composite` becomes `Ref` and its tag `Composite.tag` becomes `Ref.tag`; type tests,
class and array constraints and the facts of `assumeComposite` are stated first, over objects. -/
def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  let vars := p.procedures.map fun pr => (pr.name, compositeVars pr)
  let compositeToRef (n : String) : Option LMonoTy :=
    if n == LowerComposites.compositeTy then some LowerCompositesRef.apiRefTy else none
  let arrays := arrayTypes p
  let cmd : IRCmd → IRCmd
    | .instanceOf x o (.forAll [] (.tcons c [])) md =>
      if p.composites.any (·.name == c) then .cmd (.set (.var x) (.det (typeTest p arrays c o)) md)
      else .instanceOf x o (.forAll [] (.tcons c [])) md
    | .instanceOf x o (.forAll [] a@(.tcons "Array" [_])) md =>
      .cmd (.set (.var x) (.det (tagIn o (arrayTagsBelow p arrays a))) md)
    | c => c
  let classes := p.composites.map (·.name)
  let q : UnorderedProgram := { p with
    constrained := p.constrained.map (fun c =>
      if classes.contains c.name || Sem.isArrayName c.name then
        let nn := Sem.notT (Lambda.LExpr.eq Core.coreLoc (mkFvar c.binder.name) Sem.nullRef)
        { c with constraint := Sem.andT nn c.constraint }
      else c)
    opaqueTypes := p.opaqueTypes.filter (·.name != LowerComposites.compositeTy)
    procedures := p.procedures.map fun pr =>
      assumeComposite ((vars.lookup pr.name).getD [])
        { pr with body := pr.body.map fun b =>
          { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
            (l, { blk with cmds := blk.cmds.map cmd }) } } } }
  let q := LowerCompositesRef.moveArrayVocab arrays (mapMonoTy compositeToRef) q
  .ok ((renameTag q).mapTys compositeToRef)

def pass : Pass := Pass.onUnordered "ExposeRef" run

/-- `refuseApiNames` as a pass, which the route over the heap API runs before the type checker. -/
def apiNamesPass : Pass := Pass.onUnordered "ExposeRef" fun p => (refuseApiNames p).map fun _ => p

end

end Cortex.ExposeRef
