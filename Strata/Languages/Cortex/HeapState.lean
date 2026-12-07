/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Heap
public import Strata.Languages.Cortex.LowerCompositesRef

namespace Cortex

public section

open Imperative

/-! # The heap of the Cortex interpreter

The interpreter (`Cortex.Interp`) keeps a heap and its allocation counter in its monad state,
and runs each heap command as one of the functions below applied to that state. A reference is
a value `$MkComposite(ref, typeTag)` of the datatype `$Composite` (`ConcretizeRef`), with the
address `ref` of an object and the tag of the class or array type it was allocated at, or
`noObject`, whose address is negative. `HState.WF` says that the heap has an object at exactly
the addresses below its allocation counter. -/

/-- The heap of the interpreter: the objects by address, and the address the next allocation
takes. In a well-formed state (`HState.WF`) the objects are exactly at the addresses below
`next`. -/
structure HState where
  heap : Heap := fun _ => none
  next : Nat := 0

/-- The heap of `s` is well formed: it has an object at every address below `next`, and at no
other address. So `alloc`, which writes at `next`, never replaces an object. -/
@[expose] def HState.WF (s : HState) : Prop := ∀ a, (s.heap a).isSome ↔ a < s.next

/-- The object at the address `a`, if `a` has been allocated. -/
@[expose] def HState.lookup (s : HState) (a : Nat) : Option Obj := s.heap a

/-- The state with the object at `a` replaced by `o`. -/
@[expose] def HState.store (s : HState) (a : Nat) (o : Obj) : HState :=
  { s with heap := s.heap.update a o }

/-- Allocate `o` at the next address: the new state and the address. -/
@[expose] def HState.alloc (s : HState) (o : Obj) : HState × Nat :=
  ({ heap := s.heap.update s.next o, next := s.next + 1 }, s.next)

/-- The value of the field `f` of `o`, if `o` has that field. -/
@[expose] def Obj.readField? (o : Obj) (f : FieldRef) : Option Expr := o.fields f

/-- The number of elements of `o`, if `o` is an array. -/
@[expose] def Obj.length? (o : Obj) : Option Nat := o.elems.map (·.size)

/-- The element at the index `i` of the array `o`, if `i` is in bounds. -/
@[expose] def Obj.readElem? (o : Obj) (i : Int) : Option Expr :=
  match o.elems with
  | some es => if 0 ≤ i then getElem? es i.toNat else none
  | none => none

/-- The array `o` with its element at the index `i` set to `v`, if `i` is in bounds. -/
@[expose] def Obj.writeElem? (o : Obj) (i : Int) (v : Expr) : Option Obj :=
  o.elems.bind fun es =>
    if 0 ≤ i && i < es.size then some { o with elems := some (es.setIfInBounds i.toNat v) }
    else none

/-- The value of the field `f` of the object at `a`. -/
@[expose] def HState.readField? (s : HState) (a : Nat) (f : FieldRef) : Option Expr :=
  (s.lookup a).bind (·.readField? f)

/-- The state with the field `f` of the object at `a` set to `v`, whether or not the field held
a value: which fields an object has is the program's, which the interpreter checks. -/
@[expose] def HState.writeField? (s : HState) (a : Nat) (f : FieldRef) (v : Expr) : Option HState :=
  (s.lookup a).map fun o => s.store a (o.setField f v)

/-- The element at the index `i` of the array at `a`. -/
@[expose] def HState.readElem? (s : HState) (a : Nat) (i : Int) : Option Expr :=
  (s.lookup a).bind (·.readElem? i)

/-- The state with the element at the index `i` of the array at `a` set to `v`. -/
@[expose] def HState.writeElem? (s : HState) (a : Nat) (i : Int) (v : Expr) : Option HState :=
  (s.lookup a).bind fun o => (o.writeElem? i v).map (s.store a)

/-- The number of elements of the array at `a`. -/
@[expose] def HState.length? (s : HState) (a : Nat) : Option Nat :=
  (s.lookup a).bind (·.length?)

/-! ### References -/

/-- The reference `$MkComposite(a, tag$TypeTag)` at the integer address `a`, with the tag of the
class or array type named `tag` (`LowerComposites.tagCtor`). -/
@[expose] def compositeRefAt (a : Int) (tag : TypeName) : Expr :=
  let tagTy := tcon LowerComposites.typeTagTy
  LowerCompositesRef.typedCall LowerComposites.compositeCtor
      (.arrow .int (.arrow tagTy (tcon LowerComposites.compositeTy)))
    [intLit a, LowerCompositesRef.typedOp (LowerComposites.tagCtor tag) tagTy]

/-- The reference to the object at the address `a`, allocated at the class or array type whose
tag is named `tag`. -/
@[expose] def compositeRef (a : Nat) (tag : TypeName) : Expr := compositeRefAt a tag

/-- The tag of `noObject`, which no class or array type has. -/
@[expose] def noObjectTag : TypeName := "$NoObject"

/-- What a reference holds until something is assigned to it: a field of a new object, an
element of a new array, or a local declared without a value. Its address is negative, so it
refers to no object, and its tag is `noObjectTag`. It plays the role of the `Null` of Cortex's
semantics (`Semantics.lean`): one value of every reference type, so that two such references are
equal. That correspondence is not proved. -/
@[expose] def noObject : Expr := compositeRefAt (-1) noObjectTag

/-- The arguments of a reference `$MkComposite(ref, typeTag)`. -/
@[expose] def refArgs? : Expr → Option (Expr × Expr)
  | .app _ (.app _ (.op _ c _) r) t => if c.name == LowerComposites.compositeCtor then some (r, t) else none
  | _ => none

/-- The address of a reference `$MkComposite(ref, typeTag)` whose `ref` is an integer literal,
negative or not. -/
@[expose] def refAddrInt? (e : Expr) : Option Int :=
  (refArgs? e).bind fun (r, _) =>
    match r with
    | .const _ (.intConst n) => some n
    | _ => none

/-- The address of a reference `$MkComposite(ref, typeTag)` whose `ref` is a non-negative
integer literal. -/
@[expose] def refAddr? (e : Expr) : Option Nat :=
  (refArgs? e).bind fun (r, _) => getRef? r

/-- The class or array type named by the type tag of a reference `$MkComposite(ref, typeTag)`:
`C` for the tag `C$TypeTag` (`LowerComposites.tagCtor`). -/
@[expose] def refTag? (e : Expr) : Option TypeName :=
  (refArgs? e).bind fun (_, t) =>
    match t with
    | .op _ c _ =>
      let n := c.name
      let suffix := LowerComposites.typeTagTy
      if n.endsWith suffix then some (String.ofList (n.toList.take (n.length - suffix.length)))
      else none
    | _ => none

end

end Cortex
