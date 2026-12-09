/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ConcreteHeapSupport
import Strata.DL.Lambda.LExprTraversalBottomUp
import Strata.Languages.Core.DDMTransform.Translate

/-! ## The monolithic source heap

`Heap` contains allocation state and one Core `Map` from references to rows. Each row
has a typed slot for every declared field and a `Map` for the remaining field
identities. The product makes even an unconstrained heap at procedure entry a
well-typed table. Reading selects one row and projects one slot. Writing updates the
map with one replaced row at one reference. Registering ordinary datatype and function
declarations makes their
meaning available in the Core factory at procedure entry.
-/

namespace Core.Heap.Concrete
public section

open Lambda

private abbrev rowName := "$__heapRow"
private abbrev mkRow := "$__heap.MkRow"
private abbrev mkHeap := "$__heap.MkHeap"
private abbrev restName := restTyName
private abbrev residualSlot := "other"

/-- These functions are monomorphic even when two fields have the same payload type. -/
def readName (field : FieldInfo) : String := genDeclName ["read", field.name]
def writeName (field : FieldInfo) : String := genDeclName ["write", field.name]

-- A client field may end in `!`, the suffix Core reserves for an unsafe selector.
private def slotName (index : Nat) : String := s!"at{index}"

private def record (name ctor : String) (slots : List (String × LMonoTy)) : Decl :=
  let c : LConstr Unit := (Strata.buildLConstrs name
    #[{ name := ⟨ctor, ()⟩, fields := slots.toArray.map fun (n, t) => (⟨n, ()⟩, t) }]).head!
  .type (.data [{ name, typeArgs := [], constrs := [c], constrs_ne := rfl }]) .empty

/-- The storage declarations: a `Row` record with one typed slot per declared field
    (plus the residual slot), stored in one table `rows : Map Ref Row` whose shape is
    independent of the schema. -/
private def storageTypes (fields : List FieldInfo) : List Decl :=
  let residualTy := LMonoTy.tcons "Map" [residualFieldIdTy, .tcons restName []]
  let slots := fields.mapIdx fun i f => (slotName i, f.ty)
  [.type (.con {name := restName, params := []}) .empty,
   record rowName mkRow (slots ++ [(residualSlot, residualTy)]),
   record "Heap" mkHeap [("alloc", allocTy),
                         ("rows", .tcons "Map" [refTy, .tcons rowName []])]]

private def varE (n : String) : Expr := .fvar heapLoc ⟨n, ()⟩ none

private def rows (h : Expr) : Expr := mkCall "Heap..rows!" [h]
private def rowAt (h o : Expr) : Expr := mkCall "select" [rows h, o]
private def slot (n : String) (r : Expr) : Expr :=
  mkCall (rowName ++ destructorSeparator ++ n ++ unsafeDestructorSuffix) [r]

private def defined (name : String) (params : List (String × LMonoTy)) (output : LMonoTy)
    (body : Expr) : Decl :=
  .func { name := ⟨name, ()⟩, inputs := params.map fun (n, t) => (⟨n, ()⟩, t),
          output, body := some body, attr := #[.inline] } .empty

private def fieldAccessors (fields : List FieldInfo) (index : Nat) (f : FieldInfo) : List Decl :=
  let h := varE "h"
  let o := varE "o"
  let r := rowAt h o
  let args := [("h", heapTy), ("o", refTy)]
  let slots := fields.mapIdx fun i _ =>
    if i == index then varE "v" else slot (slotName i) r
  let newRow := mkCall mkRow (slots ++ [slot residualSlot r])
  let newRows := mkCall "update" [rows h, o, newRow]
  [defined (readName f) args f.ty (slot (slotName index) r),
   defined (writeName f) (args ++ [("v", f.ty)]) heapTy
     (mkCall mkHeap [mkCall "Heap..alloc!" [h], newRows])]

/-- A footprint permits changes to the rows' named slots and to their residual
    slots at exactly its member locations. Allocation has its own observations. -/
private def onlyModifies (fields : List FieldInfo) : Decl :=
  let before := varE "before"
  let after := varE "after"
  let mask := varE "mask"
  let permitted (o k oldCell newCell : Expr) :=
    anyOf [mkCall "Locs.mem" [mask, o, k], .eq heapLoc oldCell newCell]
  let named := fields.mapIdx fun i f =>
    let o := LExpr.bvar heapLoc 0
    let post := slot (slotName i) (rowAt after o)
    LExpr.allTr heapLoc "o" (some refTy) (mkTriggerExpr [[post]])
      (permitted o (fieldKey f) (slot (slotName i) (rowAt before o)) post)
  let o := LExpr.bvar heapLoc 1
  let k := LExpr.bvar heapLoc 0
  let other (h : Expr) : Expr := mkCall "select" [slot residualSlot (rowAt h o), k]
  let residual := LExpr.all heapLoc "o" (some refTy) <|
    LExpr.allTr heapLoc "k" (some residualFieldIdTy) (mkTriggerExpr [[other after]])
      (permitted o (residualFieldId k) (other before) (other after))
  defined Op.onlyModifies.name [("before", heapTy), ("after", heapTy), ("mask", locsTy)] .bool
    (anyOf [.eq heapLoc (rows before) (rows after), allOf (named ++ [residual])])

/-- The operations depend only on the allocation and footprint vocabulary and the
    two record declarations. No instantiated read/write or framing laws are needed. -/
private def storageOps (fields : List FieldInfo) : List Decl :=
  (fields.mapIdx (fieldAccessors fields)).flatten ++ [onlyModifies fields]

def storageDecls (fields : List FieldInfo) : List Decl := storageTypes fields ++ storageOps fields

private def callAt (e : Expr) (name : String) (out : LMonoTy) (inputs : List LMonoTy)
    (args : List Expr) : Expr :=
  LExpr.mkApp e.metadata (.op e.metadata ⟨name, ()⟩ (some (LMonoTy.mkArrow' out inputs))) args

/-- Resolve overloaded field operations at the literal field selected by the caller.
    The source checker verifies that the argument names a declared field. -/
def resolveFieldAccess (fields : List FieldInfo) (e : Expr) : Expr := Id.run <|
  LExpr.Traversal.mapBottomUpM (fun node => pure <| Id.run do
    match opApp? node with
    | some (.read, [h, o, .op _ n _]) =>
      if let some f := fields.find? (·.name == n.name) then
        return callAt node (readName f) f.ty [heapTy, refTy] [h, o]
    | some (.write, [h, o, .op _ n _, v]) =>
      if let some f := fields.find? (·.name == n.name) then
        return callAt node (writeName f) heapTy [heapTy, refTy, f.ty] [h, o, v]
    | some (.fieldId, [.op _ n _]) =>
      if let some f := fields.find? (·.name == n.name) then
        return (fieldKey f).replaceMetadata1 node.metadata
    | _ => pure ()
    return node) e

/-- Recover the surface operation selected by a concrete source access. The optional
    per-field transformation consumes these operations and their declared field names. -/
def restoreFieldAccess (fields : List FieldInfo) (e : Expr) : Expr := Id.run <|
  LExpr.Traversal.mapBottomUpM (fun node => pure <| Id.run do
    let (.op _ n _, args) := getLFuncCall node | return node
    let fieldTy (f : FieldInfo) := Core.Heap.fieldTy f.ty
    let fieldArg (f : FieldInfo) := callAt node f.name (fieldTy f) [] []
    match args with
    | [h, o] =>
      if let some f := fields.find? (fun f => readName f == n.name) then
        return callAt node Op.read.name f.ty [heapTy, refTy, fieldTy f] [h, o, fieldArg f]
    | [h, o, v] =>
      if let some f := fields.find? (fun f => writeName f == n.name) then
        return callAt node Op.write.name heapTy [heapTy, refTy, fieldTy f, f.ty]
          [h, o, fieldArg f, v]
    | [] =>
      if let some f := fields.find? (fun f => match fieldKey f with
          | .op _ k _ => k == n | _ => false) then
        return callAt node Op.fieldId.name fieldIdTy [fieldTy f] [fieldArg f]
    | _ => pure ()
    return node) e

end
end Core.Heap.Concrete
