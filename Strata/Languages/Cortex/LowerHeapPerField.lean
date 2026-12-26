/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerHeap

/-!
# The per-field heap

An alternative to `LowerHeap` for the route to Core, selected by `HeapRoute.perField`.
Where `LowerHeap` keeps the whole heap in one global `$heap` whose nested map holds the
boxed values of every field, this pass keeps one global per field that some body accesses,
`$heap$C.f : Map int T`, keyed by the object's reference and holding values of the field's own
type, plus one global `$heapNext : int`, the next reference to allocate.

The pass changes nothing else in the pipeline, and it applies to the route to Core only: the
Cortex interpreter and any other backend never see it.
- `LowerGlobals` threads each field map only through the procedures that read or write it, so
  a caller keeps, with no contract, every field map that a callee never writes: Core's call
  elimination havocs a callee's outputs and nothing else. This frame is derived from the
  procedure bodies of the whole program, so it holds under the interpreter's semantics, and it
  can promise a caller more than a source-level contract such as Laurel's
  `opaque … modifies *` does. A procedure without a body or with an opaque one counts as writing
  every field map, and so does every procedure that calls one, directly or not.
- Values are stored at the field's type, so there is no `$Field` datatype, no `$Dynamic` and no
  `$Box`: `LowerDynamic` has nothing to do and is not run.
- Allocation (`new`) bumps `$heapNext` and writes no field map, as in `LowerHeap`, so an
  allocating procedure keeps the frame on the fields of the class it allocates; a fresh object's
  fields read as the arbitrary initial map's values. The `allocated` assumptions
  (`ref(x) < $heapNext`) on reads of reference fields, on reference inputs and on reference
  outputs, and the snapshot of `$heapNext` around a call to an allocating procedure, are those of
  `LowerHeap`.
- Array types and commands are refused, as in `LowerHeap`. Splitting elements by the element
  type a command states would be unsound under covariant arrays.
- A program that already uses a name with one of the prefixes of the names the lowering
  generates (`LowerHeap.reservedPrefixes`) is refused, and so are two fields whose maps would
  get the same name.
-/

namespace Cortex.LowerHeapPerField

open Imperative Lambda
open Cortex.LowerComposites (compositeCtor compositeTy refAccessor tagCtor typeTagTy)
open Cortex.LowerHeap (ident closure HeapOps)

public section

/-- The global holding the next reference to allocate. -/
def nextVar : String := "$heapNext"
/-- The next reference to allocate, `$heapNext`. -/
def next : Expr := mkFvar nextVar

/-- The global holding field `f`: a map from an object's reference to the field's value. -/
def fieldMapVar (f : FieldRef) : String := s!"$heap${f.owner}.{f.field}"
/-- The map of field `f`, `$heap$C.f`. -/
def fieldMap (f : FieldRef) : Expr := mkFvar (fieldMapVar f)

def mapTy (k v : LMonoTy) : LMonoTy := .tcons "Map" [k, v]

/-- A typed operator introduced by the per-field encoding. -/
def typedOp (name : String) (ty : LMonoTy) : Expr :=
  .op Core.coreLoc ⟨name, ()⟩ (some ty)

/-- A typed application of an operator introduced by the per-field encoding. -/
def typedCall (name : String) (ty : LMonoTy) (args : List Expr) : Expr :=
  mkApp (typedOp name ty) args

/-- The integer identifier of the concrete reference `e`. -/
def refOf (e : Expr) : Expr :=
  typedCall refAccessor (.arrow (tcon compositeTy) .int) [e]

/-- The concrete tag constructor of class `c`. -/
def tagOf (c : TypeName) : Expr := typedOp (tagCtor c) (tcon typeTagTy)

/-- Whether `pr` allocates by itself. An abstract procedure, without a body or with an opaque
one, may: a call of it takes its contract, not its body. -/
def directAllocator (pr : Procedure) : Bool :=
  match pr.body with
  | none => true
  | some b => b.isOpaque || b.cfg.blocks.any fun (_, blk) => blk.cmds.any fun
    | .new .. | .newArray .. => true
    | _ => false

/-- The procedures that allocate, by themselves or through a callee. -/
def allocators (p : UnorderedProgram) : Std.HashSet String := closure p directAllocator

/-- The fields that some body reads, writes or initializes in a `new`, in declaration order. -/
def accessedFields (p : UnorderedProgram) : List FieldRef :=
  let inBodies : Std.HashSet FieldRef := p.procedures.foldl (init := {}) fun s pr =>
    match pr.body with
    | some b => b.cfg.blocks.foldl (init := s) fun s (_, blk) =>
      blk.cmds.foldl (init := s) fun s c =>
        let s := (ProgramNames.cmdExprs c).foldl (init := s) fun s e =>
          e.fieldRefs.foldl (init := s) fun s f => s.insert f
        match c with
        | .writeField _ f _ _ => s.insert f
        | .new _ _ inits _ => inits.foldl (fun s fi => s.insert fi.1) s
        | _ => s
    | none => s
  p.composites.flatMap fun c => c.fields.filterMap fun f =>
    let r : FieldRef := { owner := c.name, field := f.name }
    if inBodies.contains r then some r else none

/-- The per-field encoding's operations. -/
def perFieldOps (p : UnorderedProgram) : HeapOps where
  name := "LowerHeapPerField"
  next := next
  alloc := fun x c md =>
    [.cmd (.set (.var x) (.det (typedCall compositeCtor
      (.arrow .int (.arrow (tcon typeTagTy) (tcon compositeTy))) [next, tagOf c])) md),
     .cmd (.set (.var (ident nextVar)) (.det (typedCall "Int.Add"
       (.arrow .int (.arrow .int .int)) [next, intLit 1])) md)]
  readField := fun f o => do
    let t ← fieldMono p f
    pure (typedCall "select" (.arrow (mapTy .int t) (.arrow .int t)) [fieldMap f, refOf o])
  writeField := fun f o tmp md => do
    let t ← fieldMono p f
    let m := mapTy .int t
    pure [.cmd (.set (.var (ident (fieldMapVar f)))
      (.det (typedCall "update" (.arrow m (.arrow .int (.arrow t m)))
        [fieldMap f, refOf o, tmp])) md)]
  allocated := fun e =>
    typedCall "Int.Lt" (.arrow .int (.arrow .int .bool)) [refOf e, next]
  monotone := fun before after =>
    typedCall "Int.Le" (.arrow .int (.arrow .int .bool)) [before, after]
  effectful := allocators p

def run (p : UnorderedProgram) : Except String UnorderedProgram := do
  LowerHeap.refuseArrayTypes p
  LowerHeap.refuseReservedNames p
  let fields := accessedFields p
  let fieldTys ← fields.mapM fun f => do return (f, ← fieldMono p f)
  -- Two fields may not share a map: the map's name joins the owner and the field with `.`.
  let mut byName : Std.HashMap String FieldRef := {}
  for (f, _) in fieldTys do
    if let some g := byName.get? (fieldMapVar f) then
      throw s!"field {f.field} of {f.owner} and field {g.field} of {g.owner} would share the map \
        {fieldMapVar f}"
    byName := byName.insert (fieldMapVar f) f
  let procs ← LowerHeap.lowerProcedures p (perFieldOps p)
  let fieldGlobals : List (Core.Expression.Ident × LTy) :=
    fieldTys.map fun (f, t) => (ident (fieldMapVar f), mono (mapTy .int t))
  let fieldInit : List (Cmd CortexExpression) :=
    fieldTys.map fun (f, t) => .init (ident (fieldMapVar f)) (mono (mapTy .int t)) .nondet .empty
  -- Every procedure may write the heap: the globals that hold it join each `modifies` clause, as
  -- `LowerHeap` adds `$heap`. A procedure with a clause but no body then still passes the heap in
  -- and out, and a caller keeps nothing of it across the call.
  let heapGlobals := ident nextVar :: fieldGlobals.map (·.1)
  return { p with procedures := procs.map (·.addModifies heapGlobals),
                  globals := p.globals ++ [(ident nextVar, mono .int)] ++ fieldGlobals,
                  globalInit := p.globalInit ++
                    [.init (ident nextVar) (mono .int) (.det (intLit 0)) .empty] ++ fieldInit }

def pass : Pass := Pass.onUnordered "LowerHeapPerField" run

end

end Cortex.LowerHeapPerField
