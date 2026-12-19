/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
import Strata.DL.Lambda.LExprTraversal

/-! # The heap API's public signatures

The Core grammar parses the heap vocabulary natively (`DDMTransform/Grammar.lean`),
like `Map` and `Set`. These are the matching Core declarations: the operator heads
the DDM translation emits, and the typing environment the admission check reads.
The concrete source elaboration (`Heap.Concrete.elaborateForPipeline`) installs
per-program definitions for every public name declared here. -/

namespace Core
public section

/-- The `Function` values a declaration carries: a function declaration's own, or a
    recursive block's. (A datatype's generated functions carry no `Function` value;
    their names are in `Decl.funcNames`.) -/
@[expose] def Decl.functions : Decl → List Function
  | .func f _ => [f]
  | .recFuncBlock fs _ => fs
  | _ => []

end
end Core

namespace Core.Heap
open Lambda
public section

/-- The API's heap type. -/
def heapTy : LMonoTy := .tcons "Heap" []
/-- The API's allocation-tag type. -/
def tagTy : LMonoTy := .tcons "Tag" []
/-- The API's reference type. -/
def refTy : LMonoTy := .tcons "Ref" []
/-- The API's field-identity type. -/
def fieldIdTy : LMonoTy := .tcons "FieldId" []
/-- The API's footprint (location-set) type. -/
def locsTy : LMonoTy := .tcons "Locs" []
/-- The name of the API's field type constructor. -/
def fieldTyName : String := "Field"
/-- The field type at payload type `a`. -/
def fieldTy (a : LMonoTy) : LMonoTy := .tcons fieldTyName [a]

private def boolTy : LMonoTy := .tcons "bool" []

private def tyDecl (name : String) (params : List Lambda.TyIdentifier := []) : Decl :=
  .type (.con { bound := .Infinite, name, params }) #[]

private def fn (name : String) (inputs : List (String × LMonoTy)) (output : LMonoTy)
    (typeArgs : List Lambda.TyIdentifier := []) : Function :=
  { name := ⟨name, ()⟩, typeArgs,
    inputs := inputs.map (fun (n, t) => (⟨n, ()⟩, t)), output }

/-- `const Ref.null : Ref`, the never-allocated reference. -/
def nullFunc : Function := fn "Ref.null" [] refTy
/-- `Field.id`: the identity of a field, for named footprints. -/
def fieldIdFunc : Function := fn "Field.id" [("f", fieldTy (.ftvar "T"))] fieldIdTy ["T"]
/-- `Heap.read(h, o, f)`: the value of field `f` at reference `o` in heap `h`. -/
def readFunc : Function :=
  fn "Heap.read" [("h", heapTy), ("o", refTy), ("f", fieldTy (.ftvar "T"))] (.ftvar "T") ["T"]
/-- `Heap.write(h, o, f, v)`: the heap `h` with field `f` at reference `o` set to `v`. -/
def writeFunc : Function :=
  fn "Heap.write" [("h", heapTy), ("o", refTy), ("f", fieldTy (.ftvar "T")), ("v", .ftvar "T")]
    heapTy ["T"]
/-- `Ref.tag(o)`: the allocation tag a reference was created with. -/
def refTagFunc : Function := fn "Ref.tag" [("o", refTy)] tagTy
/-- `Heap.allocated(h, o)`: whether reference `o` is allocated in heap `h`. -/
def allocatedFunc : Function := fn "Heap.allocated" [("h", heapTy), ("o", refTy)] boolTy
/-- `Locs.mem(L, o, k)`: membership of the location `(o, k)` in the footprint `L`. -/
def locsMemFunc : Function :=
  fn "Locs.mem" [("L", locsTy), ("o", refTy), ("k", fieldIdTy)] boolTy
/-- `Locs.none()`: the empty footprint. -/
def locsNoneFunc : Function := fn "Locs.none" [] locsTy
/-- `Locs.at(p, k)`: the single location `(p, k)`. -/
def locsAtFunc : Function := fn "Locs.at" [("p", refTy), ("k", fieldIdTy)] locsTy
/-- `Locs.objs(s, k)`: the field `k` of every reference that `s` holds. -/
def locsObjsFunc : Function :=
  fn "Locs.objs" [("s", .tcons "Map" [refTy, boolTy]), ("k", fieldIdTy)] locsTy
/-- `Locs.object(p)`: every field of the reference `p`. -/
def locsObjectFunc : Function := fn "Locs.object" [("p", refTy)] locsTy
/-- `Locs.unallocated(h)`: every location unallocated in `h`. -/
def locsUnallocatedFunc : Function := fn "Locs.unallocated" [("h", heapTy)] locsTy
/-- `Locs.unallocatedAt(h, k)`: the field `k` at every reference unallocated in `h`. -/
def locsUnallocatedAtFunc : Function :=
  fn "Locs.unallocatedAt" [("h", heapTy), ("k", fieldIdTy)] locsTy
/-- `Locs.union(A, B)`: the footprint holding the locations of `A` and those of `B`. -/
def locsUnionFunc : Function := fn "Locs.union" [("A", locsTy), ("B", locsTy)] locsTy
/-- `Locs.subset(A, B)`: is every location of `A` a location of `B`? -/
def locsSubsetFunc : Function := fn "Locs.subset" [("A", locsTy), ("B", locsTy)] boolTy
/-- `Heap.grows(h0, h1)`: every reference allocated in `h0` is allocated in `h1`. -/
def growsFunc : Function := fn "Heap.grows" [("h0", heapTy), ("h1", heapTy)] boolTy
/-- `Heap.onlyModifies(h0, h1, L)`: from `h0` to `h1`, only locations in `L` changed. -/
def onlyModifiesFunc : Function :=
  fn "Heap.onlyModifies" [("h0", heapTy), ("h1", heapTy), ("L", locsTy)] boolTy
/-- `Heap.allocatesExactly(h0, h1, r)`: `r` became live and every other
    reference kept its allocation status. -/
def allocatesExactlyFunc : Function :=
  fn "Heap.allocatesExactly" [("h0", heapTy), ("h1", heapTy), ("r", refTy)] boolTy

/-- The allocator: `procedure Heap.new(inout h : Heap, t : Tag, out r : Ref)`.
    Abstract here; the elaboration installs its concrete body. -/
def heapNewProc : Procedure :=
  { header := { name := ⟨"Heap.new", ()⟩, typeArgs := [],
                inputs := [(⟨"h", ()⟩, heapTy), (⟨"t", ()⟩, tagTy)],
                outputs := [(⟨"h", ()⟩, heapTy), (⟨"r", ()⟩, refTy)] },
    spec := { preconditions := [], postconditions := [] },
    body := .abstract }

/-- `$__heap.fresh(h, t)`: the private witness for the reference `Heap.new` returns.
    Its name is reserved (`$__`), and a client use is a heap outside the heap API; the
    elaboration installs the concrete allocator, which does not use it. -/
def freshFunc : Function := fn "$__heap.fresh" [("h", heapTy), ("t", tagTy)] refTy
/-- `$__heap.allocate(h, t)`: the private witness for the heap `Heap.new` returns. -/
def allocateFunc : Function := fn "$__heap.allocate" [("h", heapTy), ("t", tagTy)] heapTy
/-- The two private allocation witnesses: reserved names, never client-visible. -/
def privateApiFuncs : List Function := [freshFunc, allocateFunc]

/-- The API's function signatures, in reading order. -/
def publicApiFuncs : List Function :=
  [nullFunc, fieldIdFunc, readFunc, writeFunc, refTagFunc, allocatedFunc,
   locsMemFunc, locsNoneFunc, locsAtFunc, locsObjsFunc, locsObjectFunc,
   locsUnallocatedFunc, locsUnallocatedAtFunc, locsUnionFunc, locsSubsetFunc,
   growsFunc, onlyModifiesFunc, allocatesExactlyFunc]

/-- The source type checker's signatures: the API's types, functions, and allocator. -/
def publicApiDecls : List Decl :=
  [tyDecl "Heap", tyDecl "Tag", tyDecl "Ref", tyDecl fieldTyName ["T"],
   tyDecl "FieldId", tyDecl "Locs"]
  ++ publicApiFuncs.map (.func · #[])
  ++ [.proc heapNewProc #[]]

/-- The type names of the API's public signatures (`publicApiDecls`). -/
def publicTypeNames : List String := publicApiDecls.filterMap fun d => match d with
  | .type t _ => some t.name.name
  | _ => none

/-- The operation names of the API's public signatures (`publicApiDecls`): its functions,
    `Ref.null` and `Ref.tag` among them, and `Heap.new`. -/
def publicOpNames : List String :=
  publicApiFuncs.map (·.name.name) ++ [heapNewProc.header.name.name]

/-- The name of a type's constructor; empty for any other type. -/
def tyName : LMonoTy → String | .tcons n _ => n | _ => ""

/-- Explicit quantifier and lambda domains remain semantic when a checker erases
    inferred annotations to compare a parsed declaration with a type-checked one. -/
def binderDomains (e : Expression.Expr) : List (Option LMonoTy) :=
  LExpr.Traversal.visitDFS .preorder (fun n => match n with
    | .quant _ _ _ ty _ _ | .abs _ _ ty _ => [ty]
    | _ => []) e

/-- Whether a quantifier or lambda binds a heap or a value containing one. -/
def bindsHeap (e : Expression.Expr) : Bool :=
  (binderDomains e).any (fun ty => ty.any (·.mentionsTyCon [tyName heapTy]))

end -- public section
end Core.Heap
