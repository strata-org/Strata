/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicit
public import Strata.Languages.Cortex.LowerHeapPerField

/-! # The heap API made concrete in Cortex

The back end of the monolithic and per-field routes to Core, after `HeapExplicit`,
`HeapInitFirst` and `DropArrayTypes`: the heap API over objects, which `HeapExplicit` declares
and its lowered commands use, becomes concrete Cortex terms, those of `ConcretizeRef` with
`LowerHeap` (`monolithic`) or with `LowerHeapPerField` (`perField`).

On both variants:
- the sort of objects `$Composite` becomes the datatype `$Composite` (`$MkComposite(ref : int,
  typeTag : $TypeTag)`), and the sort of tags `Tag` the datatype `$TypeTag` with one constructor
  `C$TypeTag` per class (`LowerComposites.compositeDt`, `typeTagDt`). The tag of an object
  `Composite.tag` becomes the destructor `$Composite..typeTag!`, and each tag constant `C$Tag`
  the constructor `C$TypeTag`;
- `Heap.allocated(h, o)` becomes `0 <= ref(o) && ref(o) < next(h) && typeTag(o) ==
  $tagOfRef(ref(o))`, and `Heap.grows(h0, h1)` becomes `next(h0) <= next(h1)`, where `next(h)` is
  the next reference to allocate in `h` and `$tagOfRef`, a function without a body, gives the tag
  each reference was allocated with: the objects allocated in `h` are those that the allocations
  since an empty heap gave, at the references `0`, `1`, …, `next(h) - 1`. A body that reads
  `next($heap)` first assumes `0 <= next($heap)`, which every heap a run reaches satisfies, so that
  `Heap.grows` is the inclusion of the allocated objects and the object an allocation gives is
  allocated;
- `call $heap, x := Heap.new($heap, t)` becomes the assumption `0 <= next($heap)`, then
  `x := $MkComposite(next($heap), t)`, the assumption `$tagOfRef(next($heap)) == t`, then the
  increment of `next($heap)`, as `LowerHeap`'s allocation; the procedure `Heap.new` goes. Without
  the first assumption a heap with `next($heap) < 0` would allocate an object that is not
  allocated; every heap of a run has `0 <= next`, as `next` counts the allocated objects;
- `$Heap.closed(h)` becomes `true`, as the concrete heaps assume no closedness, and its
  assumptions and free postconditions go: the safety facts of the values read stay, as the
  assumptions of the field reads;
- the free postcondition `Heap.grows(old $heap, $heap)` of a procedure that does not write the
  heap goes (`dropsPost`), so that a procedure that touches no object reads no heap.

On the monolithic variant the heap stays the global `$heap`, of the datatype `$Heap`
(`$MkHeap(data : Map int (Map $Field $Dynamic), nextReference : int)`), with one constructor
`$field$C.f` of `$Field` per field: `next(h)` is `$Heap..nextReference!(h)`,
`Heap.read(h, o, C.f)` at the field type `T` is `$fromDynamic(data(h)[ref(o)][$field$C.f])` at `T`,
and `Heap.write(h, o, C.f, v)` is `$MkHeap(data(h)[ref(o) := data(h)[ref(o)][$field$C.f :=
$toDynamic(v)]], next(h))`. `LowerDynamic` then boxes the values.

On the per-field variant the global `$heap` gives way to `$heapNext : int`, the next reference,
and one global `$heap$C.f : Map int T` per field `C.f` that a body reads or writes, in the order of
the fields: a term reads the heap `$heap`, or `old $heap` in a postcondition, whose components are
`$heapNext` and `$heap$C.f`, or `old $heapNext` and `old $heap$C.f`. `Heap.read($heap, o, C.f)` is
`$heap$C.f[ref(o)]`, and `$heap := Heap.write($heap, o, C.f, v)` is
`$heap$C.f := $heap$C.f[ref(o) := v]`. Each `modifies` clause names these globals for `$heap`.
The names of the field maps are distinct, as no field name contains `.` (`HeapExplicit`'s
`fieldsDotFree`).

Both variants initialize the heap to an arbitrary value, as `HeapExplicit` does. A program with
an array type, whose arrays `HeapExplicit` declares (`Array$length`), is refused, as `LowerHeap`
refuses it (`LowerHeap.arrayTypeError`). The pass refuses its output if it still names the heap
API (`leftover?`): a heap term the variant does not concretize, such as `Heap.onlyModifies`,
`Field.id` or `Locs.*`, which only the postconditions of `Heap.new` state, or, on the per-field
variant, a heap that is not `$heap` or `old $heap`, or a write that is not the update of `$heap`.
-/

namespace Cortex.ConcretizeHeapApi

open Imperative Lambda
open Cortex.LowerComposites (compositeCtor tagAccessor tagCtor typeTagTy compositeDt typeTagDt)
open Cortex.LowerHeap (heapCtor heapData heapNext fieldCtor ident)

public section

/-- The two concrete heaps. -/
inductive Variant where
  /-- One global `$heap` of the datatype `$Heap`, whose nested map holds boxed values. -/
  | monolithic
  /-- One global map per field, and the next reference. -/
  | perField
  deriving Repr, DecidableEq

/-- The names the pass reads in the program: the field constants by name, with their fields, the
tag constants by name, with the names of their constructors of `$TypeTag`, and the tester of
`Null` of the program's `NullableRef`. -/
structure Env where
  /-- The field `C.f` of each field constant `C.f`. -/
  fields : Std.HashMap String FieldRef
  /-- The constructor `C$TypeTag` of each tag constant `C$Tag`. -/
  tags : Std.HashMap String String
  /-- The name of the tester of `Null` that the datatype `NullableRef` of the program declares:
  `NullableRef..isNull` for the generic declaration, `isNull` for the Java prelude's. -/
  nullTester : String
  /-- The functions whose first input is the heap `$heap`: the Core functions `f$heap` of the
  state-reading functions (`HeapExplicit.lowerStateFuncs`). -/
  heapFns : Std.HashSet String := {}
  /-- The variables that a heap stands for as an argument of a function of `heapFns`, with their
  types: none on the monolithic variant, which keeps `$heap`; the next reference and the map of
  each field on the per-field variant (`heapArgs`). -/
  heapArgs : List (Core.Expression.Ident × LMonoTy) := []

/-- The name of the tester of `Null` of the datatype `NullableRef` of `Γ`, `NullableRef..isNull`
when `Γ` declares none. -/
def nullTesterOf (Γ : UnorderedProgram) : String :=
  let dflt := s!"{Sem.nullableName}..isNull"
  match Γ.datatypes.find? (·.name == Sem.nullableName) with
  | some d => ((d.constrs.find? (·.name.name == "Null")).map (·.testerName)).getD dflt
  | none => dflt

/-- The names of the field constants and of the tag constants of `Γ`, and the tester of `Null`. -/
def env (Γ : UnorderedProgram) : Env :=
  { fields := (Sem.programFields Γ).foldl (fun m (r, _) => m.insert (Sem.fieldConstName r) r) {}
    tags := Γ.composites.foldl (fun m c => m.insert s!"{c.name}$Tag" (tagCtor c.name)) {}
    nullTester := nullTesterOf Γ }

/-- The head operator and the arguments of the application `e`, when its head is an operator. -/
def spine (e : Expr) : Option (String × List Expr) := go e []
where
  /-- `spine` with the arguments `acc` already read. -/
  go : Expr → List Expr → Option (String × List Expr)
    | .app _ f a, acc => go f (a :: acc)
    | .op _ n _, acc => some (n.name, acc)
    | _, _ => none

/-- The field and the field type `T` of the field constant `e : Field T`. -/
def fieldOf? (en : Env) : Expr → Option (FieldRef × LMonoTy)
  | .op _ n (some (.tcons "Field" [t])) => (en.fields.get? n.name).map (·, t)
  | _ => none

/-- The heap the per-field term `e` names: `some false` for `$heap`, `some true` for its entry
value `old $heap`. -/
def heapRef? : Expr → Option Bool
  | .read _ (.var n) _ =>
    if n.name == HeapExplicit.heapVar then some false
    else if n.name == (Core.CoreIdent.mkOld HeapExplicit.heapVar).name then some true
    else none
  | _ => none

/-- The variable `n`, or its entry value `old n` when `old`. -/
def atOld (old : Bool) (n : String) : Expr :=
  mkFvar (if old then (Core.CoreIdent.mkOld n).name else n)

/-- `true`. -/
def trueE : Expr := .const Core.coreLoc (.boolConst true)

/-- `next(h)`, the next reference to allocate in the heap `h`: `$Heap..nextReference!(h)` on the
monolithic variant, `$heapNext` (or `old $heapNext`) on the per-field one. -/
def nextOf (v : Variant) (h : Expr) : Option Expr :=
  match v with
  | .monolithic => some (heapNext h)
  | .perField => (heapRef? h).map (atOld · LowerHeapPerField.nextVar)

/-- `ref(o)`, the integer of the object `o`. -/
def refOfV (v : Variant) (o : Expr) : Expr :=
  match v with
  | .monolithic => LowerComposites.refOf o
  | .perField => LowerHeapPerField.refOf o

/-- The application of the operator `op`, from two arguments of the type `arg` to `bool`, to `a`
and `b`: untyped on the monolithic variant, typed on the per-field one. -/
def binOp (v : Variant) (op : String) (arg : LMonoTy) (a b : Expr) : Expr :=
  match v with
  | .monolithic => mkCall op [a, b]
  | .perField => LowerHeapPerField.typedCall op (.arrow arg (.arrow arg .bool)) [a, b]

/-- The name of the function `$tagOfRef : int -> $TypeTag`, the tag the reference `r` was
allocated with. -/
def tagOfRefName : String := "$tagOfRef"

/-- The declaration of `$tagOfRef`, a function without a body. -/
def tagOfRefFunc : LFunc Core.CoreLParams :=
  HeapExplicit.opaqueFunc tagOfRefName [] [("r", .int)] (tcon typeTagTy)

/-- `$tagOfRef(r)`. -/
def tagOfRefT (r : Expr) : Expr :=
  LowerHeapPerField.typedCall tagOfRefName (.arrow .int (tcon typeTagTy)) [r]

/-- The object `o` is allocated in the heap whose next reference is `next`: `ref(o) < next`, and
the tag of `o` is the one its reference was allocated with, `typeTag(o) == $tagOfRef(ref(o))`. The
heap stores the fields of an object by its reference alone, so without the second conjunct two
objects with one reference and different tags would both be allocated, distinct and share their
fields. -/
def allocatedTerm (v : Variant) (o next : Expr) : Expr :=
  binOp v "Bool.And" .bool (binOp v "Int.Lt" .int (refOfV v o) next)
    (.eq Core.coreLoc (LowerComposites.typeTagOf o) (tagOfRefT (refOfV v o)))

/-- The object `o` is allocated in the heap whose next reference is `next`:
`0 <= ref(o) && allocatedTerm v o next`. Without the lower bound every negative reference would
count as allocated. -/
def allocatedAt (v : Variant) (o next : Expr) : Expr :=
  binOp v "Bool.And" .bool (binOp v "Int.Le" .int (intLit 0) (refOfV v o)) (allocatedTerm v o next)

/-- `Heap.allocated($heap, o)` made concrete on the variant `v`, as `apiTerm` makes it
(`allocatedAt` at the next reference of `$heap`). -/
def allocTerm (v : Variant) (o : Expr) : Expr :=
  let next := match v with
    | .monolithic => heapNext (mkFvar HeapExplicit.heapVar)
    | .perField => mkFvar LowerHeapPerField.nextVar
  allocatedAt v o next

/-- The concrete term of the heap API's application of `n` to `args`, whose arguments are
already concrete, or `none` when the variant has none (`leftover?` then refuses it). An object is
allocated in `h` when its reference lies in `0 <= ref(o) < next(h)`. -/
def apiTerm (v : Variant) (en : Env) (n : String) (args : List Expr) : Option Expr :=
  match n, args with
  | "Heap.allocated", [h, o] => (nextOf v h).map (allocatedAt v o)
  | "Heap.grows", [h0, h1] => do binOp v "Int.Le" .int (← nextOf v h0) (← nextOf v h1)
  | "$Heap.closed", [_] => some trueE
  | "Heap.read", [h, o, f] => do
    let (r, t) ← fieldOf? en f
    match v with
    | .monolithic =>
      let row := mkCall "select" [heapData h, refOfV v o]
      some (LowerDynamic.fromDynamic t (mkCall "select" [row, mkOp (fieldCtor r)]))
    | .perField =>
      let m ← (heapRef? h).map (atOld · (LowerHeapPerField.fieldMapVar r))
      some (LowerHeapPerField.typedCall "select"
        (.arrow (LowerHeapPerField.mapTy .int t) (.arrow .int t)) [m, refOfV v o])
  | "Heap.write", [h, o, f, w] => do
    let (r, t) ← fieldOf? en f
    match v with
    | .monolithic =>
      let row := mkCall "select" [heapData h, refOfV v o]
      let row' := mkCall "update" [row, mkOp (fieldCtor r), LowerDynamic.toDynamic t w]
      some (mkCall heapCtor [mkCall "update" [heapData h, refOfV v o, row'], heapNext h])
    | .perField => none
  | _, _ => none

/-- The call `f(h)` of a function of `Env.heapFns` on the heap `h` (`$heap` or `old $heap`)
applied to the variables that the heap stands for (`Env.heapArgs`) instead, at their types, when
there are some. -/
def threadHeap? (en : Env) : Expr → Option Expr
  | .app m (.op mo n (some (.tcons "arrow" [_, rest]))) h => do
    guard (!en.heapArgs.isEmpty && en.heapFns.contains n.name)
    let old ← heapRef? h
    pure (LExpr.mkApp m (.op mo n (some (en.heapArgs.foldr (fun (_, t) r => .arrow t r) rest)))
      (en.heapArgs.map fun (x, _) => atOld old x.name))
  | _ => none

/-- The concrete form of the node `e`, whose subterms are already concrete: a tag constant
becomes its constructor of `$TypeTag`, `Composite.tag` the destructor `$Composite..typeTag!`, the
test `NullableRef..isNull` of a safety fact (`Sem.isNullT`) the tester of `Null` that the program
declares (`Env.nullTester`), a call of a function on the heap the variables of the heap
(`threadHeap?`), and an application of the heap API its concrete term
(`apiTerm`). -/
def concNode (v : Variant) (en : Env) (e : Expr) : Expr :=
  match e with
  | .op m n ty =>
    if n.name == "Composite.tag" then
      .op m ⟨tagAccessor, ()⟩
        (some (.arrow (tcon LowerComposites.compositeTy) (tcon typeTagTy)))
    else if n.name == s!"{Sem.nullableName}..isNull" then .op m ⟨en.nullTester, ()⟩ ty
    else match en.tags.get? n.name with
      | some c => .op m ⟨c, ()⟩ (some (tcon typeTagTy))
      | none => e
  | _ => match threadHeap? en e with
    | some e' => e'
    | none => match spine e with
      | some (n, args) => (apiTerm v en n args).getD e
      | none => e

/-- `e` with `f` applied to each node after its subterms, bottom-up. -/
def bottomUp (f : Expr → Expr) : Expr → Expr
  | .abs m n ty b => f (.abs m n ty (bottomUp f b))
  | .quant m k n ty tr b => f (.quant m k n ty (bottomUp f tr) (bottomUp f b))
  | .app m a b => f (.app m (bottomUp f a) (bottomUp f b))
  | .ite m c t e => f (.ite m (bottomUp f c) (bottomUp f t) (bottomUp f e))
  | .eq m a b => f (.eq m (bottomUp f a) (bottomUp f b))
  | e => f e

/-- The concrete form of `e` (`concNode` on each node). -/
def concExpr (v : Variant) (en : Env) : Expr → Expr := bottomUp (concNode v en)

/-- The condition `e` is `$Heap.closed(h)`. -/
def isClosed (e : Expr) : Bool :=
  match spine e with
  | some (n, [_]) => n == Sem.closedName
  | _ => false

/-- The commands of `x := Heap.new(h, t)` on the variant `v`, with `h` and `t` concrete: the
assumption `0 <= next(h)`, so that the new object is allocated, then
`x := $MkComposite(next(h), t)`, the assumption `$tagOfRef(next(h)) == t` (in every run the
reference is fresh, so reading `$tagOfRef` as the tag each reference was allocated with makes the
assumption true), then `next(h)` incremented, by
`$heap := $MkHeap(data($heap), next($heap) + 1)` or by `$heapNext := $heapNext + 1`. -/
def allocCmds (v : Variant) (x : Core.Expression.Ident) (h t : Expr) (md : MD) :
    Option (List IRCmd) := do
  let next ← nextOf v h
  let tagged : IRCmd := .cmd (.assume "Heap.new_tag" (.eq Core.coreLoc (tagOfRefT next) t) md)
  match v with
  | .monolithic =>
    some [.cmd (.assume "$heapNextNonneg" (mkCall "Int.Le" [intLit 0, next]) md),
      .cmd (.set (.var x) (.det (mkCall compositeCtor [next, t])) md), tagged,
      .cmd (.set (.var (ident HeapExplicit.heapVar))
        (.det (mkCall heapCtor [heapData h, mkCall "Int.Add" [next, intLit 1]])) md)]
  | .perField =>
    let int2 : LMonoTy := .arrow .int (.arrow .int .int)
    some [.cmd (.assume "$heapNextNonneg" (LowerHeapPerField.typedCall "Int.Le"
        (.arrow .int (.arrow .int .bool)) [intLit 0, next]) md),
      .cmd (.set (.var x) (.det (LowerHeapPerField.typedCall compositeCtor
        (.arrow .int (.arrow (tcon typeTagTy) (tcon LowerComposites.compositeTy))) [next, t])) md),
      tagged,
      .cmd (.set (.var (ident LowerHeapPerField.nextVar))
        (.det (LowerHeapPerField.typedCall "Int.Add" int2 [next, intLit 1])) md)]

/-- The per-field form of `$heap := e`, with `e` concrete: the update of the map of the field that
`e = Heap.write($heap, o, C.f, w)` writes, `$heap$C.f := $heap$C.f[ref(o) := w]`. -/
def fieldWrite (en : Env) (e : Expr) (md : MD) : Option IRCmd := do
  let (n, args) ← spine e
  let [h, o, f, w] := args | none
  if n != "Heap.write" || heapRef? h != some false then none
  let (r, t) ← fieldOf? en f
  let m := LowerHeapPerField.mapTy .int t
  some (.cmd (.set (.var (ident (LowerHeapPerField.fieldMapVar r)))
    (.det (LowerHeapPerField.typedCall "update" (.arrow m (.arrow .int (.arrow t m)))
      [LowerHeapPerField.fieldMap r, LowerHeapPerField.refOf o, w])) md))

/-- One command made concrete: an allocation by `Heap.new` (`allocCmds`), on the per-field
variant a write of `$heap` (`fieldWrite`), and every other command with its expressions concrete
(`concExpr`); an assumption of `$Heap.closed` goes. A command the variant does not concretize
keeps its heap terms, which `leftover?` refuses. -/
def concCmd (v : Variant) (en : Env) (c : IRCmd) : List IRCmd :=
  let g := concExpr v en
  let dflt := [mapCmdExprs g id c]
  match c with
  | .call [h, x] q [ha, t] md =>
    if q == HeapExplicit.heapNewName && h.name == HeapExplicit.heapVar then
      (allocCmds v x (g ha) (g t) md).getD dflt
    else dflt
  | .cmd (.assume _ e _) => if isClosed e then [] else dflt
  | .cmd (.set (.var h) (.det e) md) =>
    if v == .perField && h.name == HeapExplicit.heapVar then
      ((fieldWrite en (g e) md).map ([·])).getD dflt
    else dflt
  | _ => dflt

/-- The fields whose constants the expressions `es` name, in the order of the fields of `Γ`. -/
def namedFields (Γ : UnorderedProgram) (es : List Expr) : List (FieldRef × LMonoTy) :=
  let ops : Std.HashSet String := Std.HashSet.ofList (es.flatMap ProgramNames.opsOfExpr)
  (Sem.programFields Γ).filterMap fun (r, d) =>
    if ops.contains (Sem.fieldConstName r) then some (r, Sem.fieldMonoTy Γ d) else none

/-- The expressions of the bodies of `Γ`'s procedures. -/
def bodyExprs (Γ : UnorderedProgram) : List Expr :=
  Γ.procedures.flatMap fun p => (p.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) =>
    blk.cmds.flatMap ProgramNames.cmdExprs).getD []

/-- The names of the heap API that the output must not name: the types `Heap`, `Field`,
`FieldId`, `Locs` and `Tag`, the functions and the procedure of the heap API, and the field
constants and the tag constants of `Γ`. -/
def apiNames (Γ : UnorderedProgram) : List String :=
  ["Heap", "Field", "FieldId", "Locs", "Tag"] ++ Sem.heapApiFuncNames ++
    (Sem.programFields Γ).map (Sem.fieldConstName ·.1) ++
    Γ.composites.map fun c => s!"{c.name}$Tag"

/-- A name of the heap API that the output `q` of the pass on `Γ` still uses (`apiNames`), a call
of `Heap.new`, or, on the per-field variant, a use of `$heap` or `old $heap`. -/
def leftover? (v : Variant) (Γ q : UnorderedProgram) : Option String :=
  let names : Std.HashSet String := Std.HashSet.ofList (apiNames Γ)
  let heaps := [HeapExplicit.heapVar, (Core.CoreIdent.mkOld HeapExplicit.heapVar).name]
  let calls := q.procedures.flatMap fun p => (p.body.map fun b => b.cfg.blocks.flatMap
    fun (_, blk) => blk.cmds.filterMap fun
      | .call _ n _ _ => some n
      | _ => none).getD []
  let exprs := q.globalInit.flatMap (ProgramNames.cmdExprs ∘ .cmd) ++ bodyExprs q ++
    q.contractExprs
  let assigned := q.globalInit.filterMap (fun
      | .init x .. | .set (.var x) .. => some x.name
      | _ => none) ++
    q.procedures.flatMap fun p => (p.body.map (·.assignedNames)).getD []
  ((ProgramNames.used q).find? names.contains).orElse fun _ =>
  (calls.find? (· == HeapExplicit.heapNewName)).orElse fun _ =>
  if v == .perField then (exprs.flatMap LowerGlobals.fvarsOf ++ assigned).find? heaps.contains
  else none

/-- The global initialization made concrete: on the per-field variant, the arbitrary `$heap`
becomes an arbitrary `$heapNext` and an arbitrary map per field of `fs`. -/
def concInit (v : Variant) (en : Env) (fs : List (FieldRef × LMonoTy)) :
    Cmd CortexExpression → List (Cmd CortexExpression)
  | c@(.init x _ .nondet md) =>
    if v == .perField && x.name == HeapExplicit.heapVar then
      .init (ident LowerHeapPerField.nextVar) (mono .int) .nondet md ::
        fs.map fun (r, t) => .init (ident (LowerHeapPerField.fieldMapVar r))
          (mono (LowerHeapPerField.mapTy .int t)) .nondet md
    else [c]
  | c => [mapBaseCmd (concExpr v en) id c]

/-- The globals that hold the heap on the variant `v`, for the fields `fs`: `$heap : $Heap`, or
`$heapNext : int` and one map `$heap$C.f : Map int T` per field. -/
def heapGlobals (v : Variant) (fs : List (FieldRef × LMonoTy)) :
    List (Core.Expression.Ident × LTy) :=
  match v with
  | .monolithic => [(ident HeapExplicit.heapVar, mono (tcon LowerHeap.heapTy))]
  | .perField => (ident LowerHeapPerField.nextVar, mono .int) :: fs.map fun (r, t) =>
      (ident (LowerHeapPerField.fieldMapVar r), mono (LowerHeapPerField.mapTy .int t))

/-- The variables of the heap on the variant `v`, as inputs of a function (`Env.heapArgs`): none
on the monolithic variant, the next reference and the map of each field of `fs` on the per-field
one. -/
def heapArgsOf (v : Variant) (fs : List (FieldRef × LMonoTy)) :
    List (Core.Expression.Ident × LMonoTy) :=
  match v with
  | .monolithic => []
  | .perField => (ident LowerHeapPerField.nextVar, .int) :: fs.map fun (r, t) =>
      (ident (LowerHeapPerField.fieldMapVar r), LowerHeapPerField.mapTy .int t)

/-- `l` with each element that `isHeap` holds of replaced by `new`. -/
def replaceHeap {α : Type} (isHeap : α → Bool) (new : List α) (l : List α) : List α :=
  l.flatMap fun a => if isHeap a then new else [a]

/-- The datatypes of the monolithic heap: `$Field`, with one constructor `$field$C.f` per field
of `Γ`, and `$Heap`, as `LowerHeap` declares them. -/
def monoDatatypes (Γ : UnorderedProgram) : List (LDatatype Unit) :=
  let mapTy := fun (k v : LMonoTy) => LMonoTy.tcons "Map" [k, v]
  let fieldDt := LowerDynamic.mkDatatype LowerHeap.fieldTy ((Sem.programFields Γ).map fun (r, _) =>
    { name := ⟨fieldCtor r, ()⟩, args := [] }) "$NoField"
  let dataTy := mapTy .int (mapTy (tcon LowerHeap.fieldTy) (tcon LowerDynamic.dynamicTy))
  let heapC : LConstr Unit :=
    { name := ⟨heapCtor, ()⟩, args := [(⟨"data", ()⟩, dataTy), (⟨"nextReference", ()⟩, .int)] }
  [fieldDt, LowerDynamic.mkDatatype LowerHeap.heapTy [heapC] heapCtor]

/-- The opaque types the pass removes: those of the heap API and `$Composite`, which becomes a
datatype. -/
def apiTypeNames : List String := ["Heap", "Field", "FieldId", "Locs", "Tag", "$Composite"]

/-- The procedures of `Γ` that may write the heap: an abstract one (`Procedure.isAbstract`), whose
call havocs it, one whose body assigns `$heap`, and one that calls such a procedure, directly or
not (`LowerHeap.closure`). -/
def heapWriters (Γ : UnorderedProgram) : Std.HashSet String :=
  LowerHeap.closure Γ fun p =>
    p.isAbstract || p.body.any (·.assignedNames.contains HeapExplicit.heapVar)

/-- The postcondition `e` of `p` is one the pass drops: `$Heap.closed(h)`, or `Heap.grows(h0, h1)`
of a procedure that does not write the heap (not in `writers`), where `h0` and `h1` are one heap.
Both hold of the concrete heaps, and a dropped free postcondition is an assumption less, so the
output keeps every run. A procedure that neither writes the heap nor has a result whose values
have a safety fact then reads no heap in its contract, and `LowerGlobals` passes it none. -/
def dropsPost (writers : Std.HashSet String) (p : Procedure) (e : Expr) : Bool :=
  isClosed e || (!writers.contains p.name && match spine e with
    | some (n, [_, _]) => n == "Heap.grows"
    | _ => false)

/-- `assume [heapNext]: 0 <= next($heap)`: the next reference of `$heap` is not negative. A heap
whose next reference is negative allocates no object, as one whose next reference is `0` does, and
an allocation, a write and a call, after which `next` does not decrease (`Heap.grows`), keep the
bound. With it, the object an allocation gives is allocated, and `Heap.grows` is the inclusion of
the allocated objects. -/
def nextNonNeg (v : Variant) : Option IRCmd :=
  (nextOf v (mkFvar HeapExplicit.heapVar)).map fun next =>
    .cmd (.assume "heapNext" (binOp v "Int.Le" .int (intLit 0) next) .empty)

/-- The variable that holds the next reference on the variant `v`: `$heap` on the monolithic
variant, `$heapNext` on the per-field one. -/
def nextName : Variant → String
  | .monolithic => HeapExplicit.heapVar
  | .perField => LowerHeapPerField.nextVar

/-- The body `b` with `c` first in its entry block. -/
def atEntry (c : IRCmd) (b : Body) : Body :=
  { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
    (l, if l == b.cfg.entry then { blk with cmds := c :: blk.cmds } else blk) } }

/-- The procedure `p` made concrete: its contract and body (`concExpr`, `concCmd`), without the
postconditions `dropsPost` drops, and `$heap` in its `modifies` clause replaced by the globals `gs`
of the heap. A body of a procedure that reads the next reference (`nextName`) starts with the
assumption that it is not negative (`nextNonNeg`). -/
def concProc (v : Variant) (en : Env) (writers : Std.HashSet String)
    (gs : List Core.Expression.Ident) (p : Procedure) : Procedure :=
  let g := concExpr v en
  let q := { p with
    requires := p.requires.map fun r => { r with cond := g r.cond }
    ensures := (p.ensures.filter (!dropsPost writers p ·.cond)).map fun e =>
      { e with cond := g e.cond }
    modifies := p.modifies.map (replaceHeap (·.name == HeapExplicit.heapVar) gs)
    body := p.body.map (mapBody (concCmd v en) g) }
  let one : UnorderedProgram := { composites := [], procedures := [q] }
  let readsNext := ((bodyExprs one ++ one.contractExprs).flatMap LowerGlobals.fvarsOf).contains
    (nextName v)
  match nextNonNeg v, readsNext with
  | some c, true => { q with body := q.body.map (atEntry c) }
  | _, _ => q

/-- The heap API of the output of `HeapExplicit` made concrete on the variant `v`. -/
def run (v : Variant) (Γ : UnorderedProgram) : Except String UnorderedProgram := do
  if Γ.functions.any (·.name.name == Sem.lengthName) then throw LowerHeap.arrayTypeError
  let fs := namedFields Γ (bodyExprs Γ ++ Γ.contractExprs ++ Γ.funcExprs ++
    Γ.constrained.map (·.constraint))
  let hgs := heapGlobals v fs
  let isHeapFn (f : LFunc Core.CoreLParams) : Bool :=
    f.inputs.head?.map (·.1.name == HeapExplicit.heapVar) == some true
  let heapFns := Std.HashSet.ofList ((Γ.functions.filter isHeapFn).map (·.name.name))
  let en := { env Γ with heapFns, heapArgs := heapArgsOf v fs }
  let g := concExpr v en
  let names : Std.HashSet String := Std.HashSet.ofList (apiNames Γ)
  let q : UnorderedProgram := { Γ with
    constrained := Γ.constrained.map fun c =>
      { c with constraint := g c.constraint, witness := c.witness.map g }
    globals := replaceHeap (·.1.name == HeapExplicit.heapVar) hgs Γ.globals
    globalInit := Γ.globalInit.flatMap (concInit v en fs)
    opaqueTypes := Γ.opaqueTypes.filter (!apiTypeNames.contains ·.name)
    functions := (Γ.functions.filter (!names.contains ·.name.name)).map fun f =>
      let f := mapFunctionExprs (viaLoc g) f
      if isHeapFn f && !en.heapArgs.isEmpty then { f with inputs := en.heapArgs ++ f.inputs.tail }
      else f
    procedures := (Γ.procedures.filter (·.name != HeapExplicit.heapNewName)).map
      (concProc v en (heapWriters Γ) (hgs.map (·.1))) }
  let q := q.mapTys fun n =>
    if n == "Tag" then some (tcon typeTagTy)
    else if n == "Heap" && v == .monolithic then some (tcon LowerHeap.heapTy) else none
  if let some n := leftover? v Γ q then
    throw s!"the heap API's '{n}' has no concrete form on this heap"
  let extra := match v with
    | .monolithic => monoDatatypes Γ
    | .perField => []
  pure { q with datatypes := [typeTagDt Γ [], compositeDt] ++ q.datatypes ++ extra
                functions := tagOfRefFunc :: q.functions }

/-- The pass on the monolithic heap. -/
def monoPass : Pass := Pass.onUnordered "ConcretizeHeapApi" (run .monolithic)

/-- The pass on the per-field heap. -/
def perFieldPass : Pass := Pass.onUnordered "ConcretizeHeapApi" (run .perField)

end

end Cortex.ConcretizeHeapApi
