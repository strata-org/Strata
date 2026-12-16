/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # A polymorphic procedure that touches a GENERIC COMPOSITE is monomorphized, not freshened

Laurel handles polymorphic procedures two different ways, and which one applies is decided by
what the procedure touches rather than by how it is declared:

* a procedure whose `T` is only ever a VALUE rides per-call-site type-variable freshening in
  `CallElim` — that path is covered in `Execution/Procedures/PolyProcedure.lean`;
* a procedure that materializes a GENERIC COMPOSITE at `T` is CLONED per call-site
  instantiation, because Core has no representation for a generic composite. Freshening it
  would leave `Box<T>` un-lowered and the clone's field write would reach Core as a
  `strata-bug`.

The partition is the thing that can go wrong, in both directions. Over-capturing sends
value-`T` procedures down the cloning path unnecessarily (the counter-case is in the
freshening file); under-capturing misses a procedure and produces an internal error. And the
trigger is not just the signature — a procedure with a value-`T` signature that allocates a
`Box<T>` in its BODY has to be captured too, which is what the body-scan case below pins.

Cloning brings its own obligations, each with a case here: the clone's fields must be
re-resolved independently (or the bodies of two instantiations cross-link), the clone's
contract must be substituted and still checked, and the discovery has to be a FIXPOINT —
cloning `outer$int` reveals a now-concrete `inner(b: Box<int>)` call that needs cloning
in turn.

Verification-only throughout: every case is heap-allocating.
-/

/-! ## Reading the boxed field off the clone

Passing a `Box<int>` is not enough on its own — it can succeed for reasons unrelated to
monomorphization. Reading `b#val` through the clone is what requires the clone's field to
exist and be typed at the instantiation. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure unbox<T>(b: Box<T>) returns (r: T) opaque ensures r == b#val { r := b#val };

procedure readsClonedField()
  opaque
  modifies *
{
  var bx: Box<int> := new Box<int>;
  bx#val := 7;
  var got: int := unbox(bx);
  check got == 7
};

// Two instantiations: each clone reads ITS OWN monomorph's field. Clearing the clone's field
// ids is what keeps them apart; without it the two bodies cross-link.
procedure readsClonedFieldTwoInstantiations()
  opaque
  modifies *
{
  var bi: Box<int> := new Box<int>;
  bi#val := 7;
  var gi: int := unbox(bi);
  var bb: Box<bool> := new Box<bool>;
  bb#val := true;
  var gb: bool := unbox(bb);
  check gi == 7 && gb == true
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure unbox<T>(b: Box<T>) returns (r: T) opaque ensures r == b#val { r := b#val };

procedure readsClonedFieldFalse()
  opaque
  modifies *
{
  var bx: Box<int> := new Box<int>;
  bx#val := 7;
  var got: int := unbox(bx);
  check got == 8
//^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- The BOOL half of the two-instantiation case falsified: the `int` instantiation passing must
-- not mask the `bool` one.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure unbox<T>(b: Box<T>) returns (r: T) opaque ensures r == b#val { r := b#val };

procedure readsClonedFieldTwoInstantiationsFalse()
  opaque
  modifies *
{
  var bi: Box<int> := new Box<int>;
  bi#val := 7;
  var gi: int := unbox(bi);
  var bb: Box<bool> := new Box<bool>;
  bb#val := true;
  var gb: bool := unbox(bb);
  check gi == 7 && gb == false
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## The clone's CONTRACT is substituted and still checked

Both halves of the contract, since they fail at different places: a false `ensures` fails in
the clone's own body VC, and a violated `requires` fails at the call site. The precondition
case produces two failures — the gating one, and the caller's own assertion, which is no
longer provable once the bad call leaves `got` unconstrained. Both are pinned so a change that
collapsed them into one would be visible. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure pk<T>(b: Box<T>) returns (r: int)
  opaque
  ensures r == 0
//        ^^^^^^ error: postcondition does not hold
{ r := 1 };

procedure falsePostconditionOnClone()
  opaque
  modifies *
{
  var bx: Box<int> := new Box<int>;
  var g: int := pk(bx);
  check 1 == 1
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure getIf<T>(b: Box<T>, w: T) returns (r: T) requires b#val == w opaque ensures r == b#val { r := b#val };

procedure violatedPreconditionOnClone()
  opaque
  modifies *
{
  var bx: Box<int> := new Box<int>;
  bx#val := 5;
  var got: int := getIf(bx, 7);
//                ^^^^^^^^^^^^ error: precondition does not hold
  check got == 7
//^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## A CONCRETE generic-composite parameter

`take(b: Box<int>)` is not polymorphic at all, but its parameter type is a monomorph — so the
argument has to be passed to a clone that was emitted for a type the caller named. The
`ensures r == b#val` makes the passing observable rather than merely well typed. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure take(b: Box<int>) returns (r: int) opaque ensures r == b#val { r := b#val };

procedure concreteMonomorphParameter()
  opaque
  modifies *
{
  var x: Box<int> := new Box;
  x#val := 7;
  var got: int := take(x);
  check got == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure take(b: Box<int>) returns (r: int) opaque ensures r == b#val { r := b#val };

procedure concreteMonomorphParameterFalse()
  opaque
  modifies *
{
  var x: Box<int> := new Box;
  x#val := 7;
  var got: int := take(x);
  check got == 8
//^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## A bare declaration inside the clone

`var t: Box<T>;` with no initializer parses to `.Var (.Declare …)`, a different node from the
`.Assign [.Declare …] e` the initialized form takes. Substitution has to reach both arms — a
missing one leaves `Box<T>` in the clone and crashes at Core. Nothing about the program's
meaning depends on `t`; the point is that it translates at all. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure mk<T>(x: T) returns (r: int) opaque ensures r == 0 { var t: Box<T>; r := 0 };

procedure bareGenericDeclarationInClone()
  opaque
{
  var z: int := mk(7);
  check 1 == 1
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types]
#end

/-! ## The BODY-SCAN trigger

`mkl<T>(x: T) returns (r: T)` has a purely value-`T` signature, so the signature alone says
"freshen". But its body allocates a `Box<T>`, which freshening cannot lower — so the decision
has to be made after scanning the body. Without that scan the case fails as an internal error
rather than a wrong answer. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure mkl<T>(x: T) returns (r: T) opaque ensures r == x { var t: Box<T> := new Box<T>; t#val := x; r := t#val };

procedure bodyLocalGenericComposite()
  opaque
{
  var got: int := mkl(7);
  check got == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure mkl<T>(x: T) returns (r: T) opaque ensures r == x { var t: Box<T> := new Box<T>; t#val := x; r := t#val };

procedure bodyLocalGenericCompositeFalse()
  opaque
{
  var got: int := mkl(7);
  check got == 8
//^^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## Discovery is a FIXPOINT, and it reaches CONTRACT positions

`outer<T>` calls `inner<T>` passing its generic-composite parameter. Cloning `outer$int` is
what makes the `inner(b: Box<int>)` call concrete, so `inner$int` can only be discovered on a
second pass — a single collection pass renames the call without ever emitting its target and
leaves a dangling reference.

The `invokeOn` case is the same requirement in a different position: the only call to `g` is
in a CONTRACT, so a collector that walked bodies alone would rename `g` to `g$a1$int` while
never cloning it. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure inner<T>(b: Box<T>) returns (r: T) opaque ensures r == b#val { r := b#val };
procedure outer<T>(b: Box<T>) returns (r: T) opaque ensures r == b#val { r := inner(b) };

procedure twoHopChain()
  opaque
  modifies *
{
  var bx: Box<int> := new Box<int>;
  bx#val := 7;
  var got: int := outer(bx);
  check got == 7
};

// Both hops at two instantiations, discovered independently.
procedure twoHopChainTwoInstantiations()
  opaque
  modifies *
{
  var bi: Box<int> := new Box<int>;
  bi#val := 7;
  var gi: int := outer(bi);
  var bb: Box<bool> := new Box<bool>;
  bb#val := true;
  var gb: bool := outer(bb);
  check gi == 7 && gb == true
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- SOUNDNESS twin: the inner clone's contract is threaded through both hops, so a wrong value
-- end-to-end must fail. This also covers the indirect-only callee: `inner` is never called
-- directly, so it gets no separate witness clone (see `PolyProcedureWitness.lean`) and its
-- correctness here comes entirely from the chain.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure inner<T>(b: Box<T>) returns (r: T) opaque ensures r == b#val { r := b#val };
procedure outer<T>(b: Box<T>) returns (r: T) opaque ensures r == b#val { r := inner(b) };

procedure twoHopChainFalse()
  opaque
  modifies *
{
  var bx: Box<int> := new Box<int>;
  bx#val := 7;
  var got: int := outer(bx);
  check got == 99
//^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- The only call to `g` is in an `invokeOn` clause.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure g<T>(b: Box<T>) opaque { check 1 == 1 };
procedure h(x: Box<int>)
  invokeOn g(x)
  opaque
{ check 1 == 1 };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types]
#end

/-! ## A call is cloned at the instantiation Resolution recorded on it

Here only the expected type fixes `T`, past a hole argument too. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure fresh<T>() returns (r: Box<T>) opaque { r := new Box<T> };
procedure fresh2<T>(y: int) returns (r: Box<T>) opaque { r := new Box<T> };

procedure expectedTypeOnly(a: int) opaque modifies * {
  var c: Box<int> := fresh();
  c#v := a;
  check c#v == a
};

procedure expectedTypeOnlyPastHole(a: int) opaque modifies * {
  var c: Box<int> := fresh2(<?>);
  c#v := a;
  check c#v == a
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- Resolution's instantiation can say more than the arguments' raw types: a constrained actual
-- binds its base (`mk(a)` with `a: int8` is `mk<int>`), as does one of a constrained composite
-- type; a subtype and its supertype bind the supertype; a field of a generic composite is typed at
-- its holder's instantiation; and an argument that is itself a generic call, also inside a
-- conditional or a block, is typed at that call's instantiation.
#eval testLaurelVerification <|
#strata
program Laurel;
constrained int8 = x: int where x >= -128 && x <= 127 witness 0
composite Animal { }
composite Dog extends Animal { }
composite Box<T> { var v: T }
composite Pair<T> { var fst: Box<T> }
constrained CB = b: Box<int> where true witness <??>
procedure mk<T>(x: T) returns (r: Box<T>) opaque ensures r#v == x { r := new Box<T>; r#v := x };
procedure pair<T>(a: T, b: T) returns (r: Box<T>)
  opaque ensures r#v == a { r := new Box<T>; r#v := a };
procedure get<T>(b: Box<T>) returns (r: T) opaque ensures r == b#v { r := b#v };

procedure constrainedActual(a: int8) opaque { var c := mk(a); check c#v == a };

procedure constrainedCompositeActual(c: CB) opaque { var k: int := get(c); check k == c#v };

procedure subtypeAndSupertype(d: Dog, an: Animal) opaque { var c := pair(d, an); check c#v == d };

procedure genericField(p: Pair<int>) opaque { var k: int := get(p#fst); check k == p#fst#v };

procedure nestedInConditional(c: bool, a: int) opaque {
  var k: int := get(if c then mk(a) else mk(a));
  check k == a
};

procedure nestedInBlock(a: int) opaque { var k: int := get({ mk(a) }); check k == a };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- A call short of an argument is cloned at its record too, so it draws the arity error a
-- monomorphic callee draws.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure get2<T>(b: Box<T>, y: int) returns (r: T) opaque { r := b#v };

procedure tooFewArguments(b: Box<int>) opaque {
  var k: int := get2(b)
//^^^^^^^^^^^^^^^^^^^^^ error: Ill-formed call
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- A catch binding is typed at its thrower's call: in the clones at `Box<int>`, whose own `S` is
-- spelled like `thrS`'s, `get(e)` keeps the `bool` and `mk(e)` the `int` they are recorded at.
-- Beside a hole the call records nothing, so the thrown value has no type and the binding none.
#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure get<T>(b: Box<T>) returns (r: T) opaque ensures r == b#v;
procedure mk<T>(x: T) returns (r: Box<T>) opaque ensures r#v == x;
procedure thrS<S>(x: S) throws (e: S) opaque throwsOn true { ensures e == x };

procedure recordedThrower<S>(y: S, bb: Box<bool>) opaque modifies * {
  var k: Box<S>;
  try { thrS(bb) } catch e { var r: bool := get(e); check r == bb#v };
  try { thrS(3) } catch e { var b: Box<int> := mk(e); check b#v == 3 }
};

procedure unrecordedThrower<S>(y: S) opaque modifies * {
  var k: Box<S>;
  try { thrS(<?>) } catch e { var r: bool := get(e) }
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: the `catch` binding of this `try` cannot be typed: the body throws a value of unknown type
};

procedure callsThem(c: Box<int>, bb: Box<bool>) opaque modifies * {
  recordedThrower(c, bb);
  unrecordedThrower(c)
};
// current cortex-verify: fails Laurel resolution failed: [the `catch` binding of this `try` cannot be typed: the body throws a value of unknown type]
#end

/-! ## A caller at its own type variable is monomorphized too

Neither `g<S>` nor `f<S>` touches a generic composite, but `g`'s `f(x)` and `f`'s `id2(x)` can
only be renamed in a clone of their caller, where `S` is concrete. An uncalled such caller is
checked at a witness, like any monomorphized procedure. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure id2<T>(x: T) returns (r: T)
  opaque ensures r == x { var b: Box<T> := new Box<T>; b#v := x; r := b#v };
procedure f<S>(x: S) returns (r: S) opaque ensures r == x { r := id2(x) };
procedure g<S>(x: S) returns (r: S) opaque ensures r == x { r := f(x) };

procedure openCallerTransitive(a: int) opaque { var k: int := g(a); check k == a };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelVerification <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure id2<T>(x: T) returns (r: T)
  opaque ensures r == x { var b: Box<T> := new Box<T>; b#v := x; r := b#v };
procedure f<S>(x: S) returns (r: S)
  opaque
  ensures r != x
//        ^^^^^^ error: postcondition could not be proved
{ r := id2(x) };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end
