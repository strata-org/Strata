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
`==`). `HeapParameterization` stores fields by `ref`, and states for each composite parameter and
output of a procedure that uses the heap only that it is allocated, `ref < nextReference`. `x is T`
tests the tag. Nothing states that one reference has one tag. So the verifier may take
`x = MkComposite(5, Node)` and `y = MkComposite(5, Other)`: one object for `==` and for the heap,
with two runtime types. No run can produce such a pair: an object gets its type when it is
allocated, and neither casts nor assignments change it.

A natural fix is an uninterpreted function `tagOfRef : int -> TypeTag` with
`typeTag(o) == tagOfRef(ref(o))` for every composite value, and `tagOfRef(r) == T` assumed where
`new T` allocates `r`. The blocks below say which ones that fix would settle. It also interacts
with how uncalled generic procedures are verified (last section).
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## A shared field written through objects of sibling classes

`Node` and `Other` both extend `Base`, which declares `v`, and no composite extends both. So `x`
and `y` are never one object and the assertion always holds. The verifier picks
`x = (5, Node)`, `y = (5, Other)`: both writes go to the cell of `v` at reference 5, and the read
gives 2. Should verify. The `tagOfRef` fix settles it: equal references then force equal tags,
which `Node` and `Other` are not.

Only a field declared in a common superclass is affected. When each class declares its own `v`
(next block), the two writes go to different fields and the program verifies today. -/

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
  assert x#v == 1
//^^^^^^^^^^^^^^^ error: assertion does not hold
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
  assert x#v == 1
};
#end

/-! ## Equal objects with two runtime types

`assume a == b` says `a` and `b` are one object, which has one runtime type, so both `is` tests
agree. Should verify. The verifier takes `a = (5, Node)`, `b = (5, Other)`: `==` compares only the
references, so the assumption holds while the tags differ.

This needs no heap, so a `tagOfRef` fact placed only in the allocation preconditions does not
reach it: these procedures read and write no field, so they get no allocation preconditions.
Stating the fact on every composite parameter settles them, and so does making `==` compare the
tag as well as the reference. -/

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
  assert (a is Other) == (b is Other)
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure siblingsDiffer(x: Node, y: Other)
  opaque
{
  var a: Base := x;
  var b: Base := y;
  assert a != b
//^^^^^^^^^^^^^ error: assertion does not hold
};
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
  assert (x is Leaf) == (y is Leaf)
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ## A new object and a call result of a sibling class

`x` is freshly allocated as a `Node`; `y` is an `Other` returned by a call. They are different
objects, so the assertion holds. Should verify. Allocation gives `x` the reference
`nextReference`, but nothing ties that reference to the tag `Node`, and `y` is only known to be
allocated, so the verifier lets `y` share `x`'s reference.

A `tagOfRef` fact on parameters and outputs alone does not settle this: the fact must also be
assumed at `new`. That assumption is an `assume` the concrete interpreter cannot evaluate, since
`tagOfRef` has no body; the interpreter treats `assume` as a no-op, as Laurel's semantics
specifies. -/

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
  assert x#v == 1
//^^^^^^^^^^^^^^^ error: assertion does not hold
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
  assert x#v == 1
//^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure commonSubclass(x: Node, y: Other)
  opaque
  modifies *
{
  x#v := 1;
  y#v := 2;
  assert x#v == 1
//^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ## Uncalled generic procedures: right verdicts by accident

`MonomorphizeComposites` verifies a generic procedure that nothing calls once, binding each type
variable to its own fresh witness composite. Two type variables get two witnesses with two
different tags. The procedure below can fail: `sameBox(b, b)` with `b: Box<int>` passes one object
twice, so `a != b` is false. Today it fails, as it should, but only because the encoding lets the
two values share a reference while their witness tags differ.

Any fix that ties a reference to one tag removes that, and this procedure then verifies although
a call can fail: the `tagOfRef` fact (it touches the heap, so even the allocation-preconditions
placement reaches it), and equally a `==` that compares tags. The same happens to
`twoTypeVariables`, `typeVariableField`, `framedAcrossInstantiations` and `inheritedField` in
`GenericInstantiationAliasing.lean`. So such a fix also needs the witnesses to be able to
coincide: with each other (`A = B`), with a concrete type (`A = int`), and with instantiations a
composite extends together.

A call is verified separately, at its own types, and is unaffected (the block after next).

`sameBox` both writes a field and compares through `Top`, so every fix above reaches it. The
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
  assert a != b
//^^^^^^^^^^^^^ error: assertion does not hold
};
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
  assert x#n == 1
//^^^^^^^^^^^^^^^ error: assertion does not hold
};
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
  assert a != b
//^^^^^^^^^^^^^ error: assertion does not hold
};

procedure caller()
  opaque
  modifies *
{
  var b: Box<int> := new Box<int>;
  sameBox(b, b)
};
#end

/-! ## Two concrete instantiations that cannot be one object

The same program as `twoInstantiations` in `GenericInstantiationAliasing.lean`. No composite
extends both `Box<Item>` and `Box<int>`, and resolution rejects every way to make one object both
(a call passing one value for both, `==`, `is`), so the assertion appears to hold and the failure
to be a false alarm. The user guide lists it under "Accepted today, but limited". With a
`tagOfRef` fix it verifies. -/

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
  assert x#n == 1
//^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end
