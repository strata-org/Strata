/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.ConcretizeRef
public import Strata.Languages.Cortex.Semantics
public import Strata.Languages.Core.HeapSignatures
public import Strata.Languages.Cortex.HeapExplicit

/-! # Class values as references

On the route over the heap API, after `LowerCompositesRef` (`heapApiPass`) and `LowerNullable`,
in place of `ConcretizeRef`, which have declared the reference vocabulary under the names of
Core's heap API (`Ref`, `Ref.null`, `Tag`, `Ref.tag`, the tag constants `C$Tag` and
`Array$Tag$…`). The pass changes the sort of class values: the sort `$Composite` is erased
through the isomorphism `Ref ≅ Ref.null | $Ref.ofComposite($Composite)`. `$Composite` becomes
`Ref` and `$Ref.ofComposite(x)` becomes `x`, so that a value of a class type becomes a reference
that is not `Ref.null`, and `Ref.tag`, the tag of a class value, becomes the tag of its reference.
The constrained type of an array type whose element type changes is renamed with it
(`moveArrayVocab`), so that `conTyName?` still names it. The unwraps stay functions, over `Ref`:
`$Ref.composite(x)` is `x` when `x` is not `Ref.null`, and a constant `$Ref.composite$null` that
is not `Ref.null` otherwise (`compositeDecls`), so that the unsafe unwrap of `Ref.null` is an
unknown object, and `$Ref.value(x)` keeps its precondition that `x` is not `Ref.null`. Each class
constraint and each constraint of an array type states that its value is not `Ref.null`: it
becomes `!(o == Ref.null) && tags`. The relation assumes a class or array constraint where a
value of the type enters a procedure (`entryChecks`, `callPostChecks`, the checks after a
nondeterministic write and after a field or element read, `checkedCmd`), so these assumptions
are the free `!= Ref.null` facts of the output, which the isomorphism justifies. A value of the
type `$Composite` itself, such as a thrown value, has no constraint: the output states only that
it is not `Ref.null` (`compositeT`), as free preconditions, free postconditions and assumptions
after its nondeterministic writes (`assumeComposite`), since the relation gives such a value no
tag of the program (a nondeterministic write chooses any object, allocated or not).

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

/-- The name `n` is a name the route over the heap API introduces for the program `p`, besides
the type names (`apiTypeNames`): an operation of the relation's heap API or of Core's
(`Sem.heapApiFuncNames`, `Core.Heap.publicOpNames`), a field constant `C.f` of a field of `p`
(`Sem.fieldConstName`), a tag constant `C$Tag` of a class of `p` (`Sem.refTagNames`) or
`Array$Tag$…` of an array type (`Sem.arrayTagName`), the closedness predicate `$Heap.closed`
(`Sem.closedName`), the length `Array$length` (`Sem.lengthName`) or an element field
`Array$elems$…` of an array (`Sem.elemsName`), the two prefixes reserving every name of that form,
not only those of the array types of `p`; the procedure `Heap.arrayTypes` that mentions the array
types (`HeapExplicit.arrayTypesProc`); or a private function of Core's heap API
(`Core.Heap.privateApiFuncs`). -/
def isApiName (p : UnorderedProgram) (n : String) : Bool :=
  Sem.heapApiFuncNames.contains n || Core.Heap.publicOpNames.contains n ||
    (Sem.programFields p).any (fun (r, _) => Sem.fieldConstName r == n) ||
    (Sem.refTagNames p).contains n || n.startsWith "Array$Tag$" ||
    n == Sem.closedName || n == Sem.lengthName || n.startsWith "Array$elems$" ||
    n == HeapExplicit.arrayTypesName || Core.Heap.privateApiFuncs.any (·.name.name == n)

/-- The route over the heap API refuses a program that declares or uses a name of the heap API
(`apiTypeNames`, `isApiName`), as a type, an operator, a procedure or a variable. This is a
contract of the route with the front ends, as `LowerCompositesRef.refuseInternalNames`: the route
introduces each name of the heap API once, with Core's spelling, and renames none. -/
def refuseApiNames (p : UnorderedProgram) : Except String Unit := do
  let refuse (what : String) (n : String) : Except String Unit :=
    throw s!"the program {what} '{n}', a name of the heap API"
  let api (n : String) : Bool := apiTypeNames.contains n || isApiName p n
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

/-- `e` with `$Ref.ofComposite(x)` as `x`: the isomorphism
`Ref ≅ Ref.null | $Ref.ofComposite($Composite)` read as an identity on the non-null
references. -/
partial def eraseCompositeExpr (e : Expr) : Expr :=
  mapExpr (fun
    | .app _ (.op _ n _) a =>
      if n.name == LowerCompositesRef.refOfCompositeName then some (eraseCompositeExpr a)
      else none
    | _ => none) e

/-- The name of the value of the unsafe unwrap `$Ref.composite` at `Ref.null`. -/
def compositeNullName : String := s!"{LowerCompositesRef.refCompositeName}$null"

/-- The unsafe unwrap of class values once `$Composite` is `Ref`, in place of the function `f`,
`$Ref.composite`: a constant `$Ref.composite$null` with the axiom that it is not `Ref.null`, and
`f` defined as `if r == Ref.null then $Ref.composite$null else r`. Its value is a reference that
is not `Ref.null`, and `r` when `r` is not `Ref.null`. -/
def compositeDecls (f : LFunc Core.CoreLParams) : List (LFunc Core.CoreLParams) :=
  let m := Core.coreLoc
  let refT := LowerCompositesRef.apiRefTy
  let null := LowerCompositesRef.apiNull
  let c : Expr := LowerCompositesRef.typedOp compositeNullName refT
  let x : Expr := .fvar m ⟨"r", ()⟩ (some refT)
  [LowerCompositesRef.opaqueFunc compositeNullName [] refT [Sem.notT (.eq m c null)],
   LFunc.mk f.name (inputs := [(⟨"r", ()⟩, refT)]) (output := refT)
     (body := some (.ite m (.eq m x null) c x))]

/-- `p` with `eraseCompositeExpr` applied to every expression, the functions' bodies and axioms
included, and `$Ref.composite` replaced by `compositeDecls`. -/
def eraseComposite (p : UnorderedProgram) : UnorderedProgram :=
  let q := mapProgramExprs eraseCompositeExpr p
  { q with functions := q.functions.flatMap fun fn =>
      if fn.name.name == LowerCompositesRef.refCompositeName then compositeDecls fn
      else [{ fn with body := fn.body.map eraseCompositeExpr,
                      axioms := fn.axioms.map eraseCompositeExpr }] }

/-- The type `$Composite` itself, the type of class values that no class constrains, such as
the thrown values of `LowerExceptions` (`$AnyComposite`). -/
def isCompositeTy (t : LTy) : Bool := t == .forAll [] (tcon LowerComposites.compositeTy)

/-- The fact that the sort `$Composite` gives a value `o` that `ExposeRef` erases to `Ref` and
that no class constrains: `o` is not `Ref.null` (`CompositeIso`). No tag is assumed: the relation
gives a value of `$Composite` written nondeterministically any object, allocated or not, of any
tag, and an allocated one the tag of a class or of arrays of any element type (`WellTagged`). -/
def compositeT (o : Expr) : Expr := Sem.notT (Lambda.LExpr.eq Core.coreLoc o Sem.nullRef)

/-- The variables of `pr` declared at `$Composite` (`isCompositeTy`): its parameters and the
variables its body initializes. -/
def compositeVars (pr : Procedure) : List String :=
  ((pr.inputs ++ pr.outputs).filter (isCompositeTy ·.2)).map (·.1.name) ++
    (pr.body.toList.flatMap fun b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init x t _ _) => if isCompositeTy t then some x.name else none
      | _ => none)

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
    | c@(.cmd (.init x _ .nondet md)) | c@(.cmd (.set x .nondet md)) =>
      if vars.contains x.name then [c, .cmd (.assume (label x.name) (ok x.name) md)] else [c]
    | c => [c]
  { pr with
    requires := pr.requires ++ ins.map fun x => { cond := ok x, free := true }
    ensures := pr.ensures ++ ensures
    body := pr.body.map fun b =>
      { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
        (l, { blk with cmds := blk.cmds.flatMap after }) } } }

def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  let vars := p.procedures.map fun pr => (pr.name, compositeVars pr)
  let compositeToRef (n : String) : Option LMonoTy :=
    if n == LowerComposites.compositeTy then some LowerCompositesRef.apiRefTy else none
  let p := LowerCompositesRef.moveArrayVocab (arrayTypes p) (mapMonoTy compositeToRef) p
  let p := (eraseComposite p).mapTys compositeToRef
  let arrays := arrayTypes p
  let cmd : IRCmd → IRCmd
    | .instanceOf x o (.forAll [] (.tcons c [])) md =>
      if p.composites.any (·.name == c) then .cmd (.set x (.det (typeTest p arrays c o)) md)
      else .instanceOf x o (.forAll [] (.tcons c [])) md
    | .instanceOf x o (.forAll [] a@(.tcons "Array" [_])) md =>
      .cmd (.set x (.det (tagIn o (arrayTagsBelow p arrays a))) md)
    | c => c
  let classes := p.composites.map (·.name)
  .ok { p with
    constrained := p.constrained.map (fun c =>
      if classes.contains c.name || Sem.isArrayName c.name then
        let nn := Sem.notT (Lambda.LExpr.eq Core.coreLoc (mkFvar c.binder.name) Sem.nullRef)
        { c with constraint := Sem.andT nn c.constraint }
      else c)
    functions := p.functions.filter (·.name.name != LowerCompositesRef.refOfCompositeName)
    opaqueTypes := p.opaqueTypes.filter (·.name != LowerComposites.compositeTy)
    procedures := p.procedures.map fun pr =>
      assumeComposite ((vars.lookup pr.name).getD [])
        { pr with body := pr.body.map fun b =>
          { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
            (l, { blk with cmds := blk.cmds.map cmd }) } } } }

def pass : Pass := Pass.onUnordered "ExposeRef" run

/-- `refuseApiNames` as a pass, which the route over the heap API runs before the type checker. -/
def apiNamesPass : Pass := Pass.onUnordered "ExposeRef" fun p => (refuseApiNames p).map fun _ => p

end

end Cortex.ExposeRef
