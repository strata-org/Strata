/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Known gaps in how the verifier relates an object's reference to its type tag.

These tests pin the current verdicts, including ones believed to be wrong. Each block says what
the verdict should be and why.

How objects are encoded. `LowerComposite` lowers every object to `MkComposite(ref, typeTag)`.
`==` and `!=` on composites compare `ref` only (reference identity, as the user guide defines
`==`). `x is T` tests the tag. `HeapParameterization` stores fields by `ref`. The function
`$tagOf : int -> TypeTag`, which has no body, gives the tag each reference was allocated with:
`new T` assumes `$tagOf(r) == T` for the reference `r` it allocates, and each composite parameter
and output of a procedure that uses the heap is assumed allocated, `0 <= ref`,
`ref < nextReference` and `$tagOf(ref) == typeTag`. Where none of these facts applies, the
verifier may take `x = MkComposite(5, Node)` and `y = MkComposite(5, Other)`: one object for `==`
and for the heap, with two runtime types. No run can produce such a pair: an object gets its type
when it is allocated, and neither casts nor assignments change it.

The tag of a witness of an uncalled generic procedure is exempt from these facts (last section).
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## A shared field written through objects of sibling classes

`Node` and `Other` both extend `Base`, which declares `v`, and no composite extends both. So `x`
and `y` are never one object and the assertion always holds. It verifies: the procedure uses the
heap, so `$tagOf` of the reference of `x` is `Node` and that of `y` is `Other`, and equal
references would force equal tags.

Only a field declared in a common superclass could be shared. When each class declares its own `v`
(next block), the two writes go to different fields whatever the references. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }

procedure siblings(x: Node, y: Other)
  opaque
  modifies *
{
  x#v := 1;
  y#v := 2;
  check x#v == 1
};
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Node  { var v: int }
composite Other { var v: int }

procedure ownFields(x: Node, y: Other)
  opaque
  modifies *
{
  x#v := 1;
  y#v := 2;
  check x#v == 1
};
#end

/-! ## Equal objects with two runtime types

`assume a == b` says `a` and `b` are one object, which has one runtime type, so both `is` tests
agree. Should verify. The verifier takes `a = (5, Node)`, `b = (5, Other)`: `==` compares only the
references, so the assumption holds while the tags differ.

This needs no heap, so the `$tagOf` facts of the allocation preconditions do not reach it: these
procedures read and write no field, so they get no allocation preconditions. Stating the fact on
every composite parameter would settle them, and so would making `==` compare the tag as well as
the reference. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }

procedure oneObjectTwoTypes(x: Node, y: Other)
  opaque
{
  var a: Base := x;
  var b: Base := y;
  assume a == b;
  check (a is Other) == (b is Other)
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure siblingsDiffer(x: Node, y: Other)
  opaque
{
  var a: Base := x;
  var b: Base := y;
  check a != b
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L12 error: assertion does not hold
// current cortex-verify: missing L21 error: assertion does not hold
#end

/-! The simplest form: one class hierarchy, no siblings, no generics, no heap. `x == y` makes them
one object, so they agree on `is Leaf`. Should verify. -/
#eval testLaurelVerification <|
#strata
program Laurel;
composite Node { var v: int }
composite Leaf extends Node { }

procedure sameDeclaredType(x: Node, y: Node)
  opaque
{
  assume x == y;
  check (x is Leaf) == (y is Leaf)
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L9 error: assertion does not hold
#end

/-! ## A new object and a call result of a sibling class

`x` is freshly allocated as a `Node`; `y` is an `Other` returned by a call. They are different
objects, so the assertion holds. It verifies: `new Node` assumes that `$tagOf` of the reference it
allocates is `Node`, and the allocation postcondition of `makeOther` makes `$tagOf` of the
reference of `y` its tag, `Other`, so the two references differ.

The assumption at `new` is an `assume` the concrete interpreter cannot evaluate, since `$tagOf`
has no body; the interpreter treats `assume` as a no-op, as Laurel's semantics specifies. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }

procedure makeOther() returns (r: Other) opaque modifies *;

procedure newThenCall()
  opaque
  modifies *
{
  var x: Node := new Node;
  var y: Other := makeOther();
  x#v := 1;
  y#v := 2;
  check x#v == 1
};
#end

/-! ## Controls: objects that really may be one object

These fail correctly, and must keep failing under any fix: two inputs of one class may be one
object, and so may a `Node` and an `Other` when a composite extends both. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Base { var v: int }
composite Node extends Base { var value: int }
composite Other extends Base { var w: int }
composite Both extends Node, Other { }

procedure sameClass(x: Node, y: Node)
  opaque
  modifies *
{
  x#v := 1;
  y#v := 2;
  check x#v == 1
//^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure commonSubclass(x: Node, y: Other)
  opaque
  modifies *
{
  x#v := 1;
  y#v := 2;
  check x#v == 1
//^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ## Uncalled generic procedures: the witness tags are exempt

`MonomorphizeComposites` verifies a generic procedure that nothing calls once, binding each type
variable to its own fresh witness composite. Two type variables get two witnesses with two
different tags. The procedure below can fail: `sameBox(b, b)` with `b: Box<int>` passes one object
twice, so `a != b` is false. It fails, as it should, because the allocation preconditions do not
assume `$tagOf(ref) == typeTag` for a value at a witness, so the two values may share a reference
while their witness tags differ.

Without that exemption, this procedure would verify although a call can fail, and so would one
with a `==` that compares tags. The same holds for `twoTypeVariables`, `typeVariableField`,
`framedAcrossInstantiations` and `inheritedField` in `GenericInstantiationAliasing.lean`. Lifting
the exemption needs the witnesses to be able to coincide: with each other (`A = B`), with a
concrete type (`A = int`), and with instantiations a composite extends together.

A call is verified separately, at its own types, and is unaffected (the block after next).

`sameBox` both writes a field and compares through `Top`. The
next block is the field-only form, `twoTypeVariables` from `GenericInstantiationAliasing.lean`:
`twoTypeVariables(b, b)` makes the second write overwrite `x#n`. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Top { }
composite Box<T> extends Top { var n: int }

procedure sameBox<A, B>(x: Box<A>, y: Box<B>)
  opaque
  modifies *
{
  x#n := 1;
  var a: Top := x;
  var b: Top := y;
  check a != b
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var n: int }

procedure twoTypeVariables<A, B>(x: Box<A>, y: Box<B>)
  opaque
  modifies *
{
  x#n := 1;
  y#n := 2;
  check x#n == 1
//^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Top { }
composite Box<T> extends Top { var n: int }

procedure sameBox<A, B>(x: Box<A>, y: Box<B>)
  opaque
  modifies *
{
  x#n := 1;
  var a: Top := x;
  var b: Top := y;
  check a != b
//^^^^^^^^^^^^ error: assertion does not hold
};

procedure caller()
  opaque
  modifies *
{
  var b: Box<int> := new Box<int>;
  sameBox(b, b)
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## Two concrete instantiations that cannot be one object

The same program as `twoInstantiations` in `GenericInstantiationAliasing.lean`. No composite
extends both `Box<Item>` and `Box<int>`, and resolution rejects every way to make one object both
(a call passing one value for both, `==`, `is`), so the assertion holds. It verifies: the
allocation preconditions make `$tagOf` of the two references the tags of `Box<Item>` and
`Box<int>`, which differ, so the references differ. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Item { }
composite Box<T> { var n: int }

procedure twoInstantiations(x: Box<Item>, y: Box<int>)
  opaque
  modifies *
{
  x#n := 1;
  y#n := 2;
  check x#n == 1
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end
