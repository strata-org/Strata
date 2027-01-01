/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

-- No interpreters: the annotated failure is "could not be proved", which a concrete run cannot produce.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Base {
  var xValue: int
}

composite Base2 {
  var yValue: int
}

composite Extender extends Base, Base2 {
  var zValue: int
}

procedure inheritedFields(a: Extender)
  opaque
  modifies a
{
  a#xValue := 1;
  a#yValue := 2;
  a#zValue := 3;

  check a#xValue == 1;
  check a#yValue == 2;
  check a#zValue == 3
};

procedure typeCheckingAndCasting()
  opaque
{
  var a: Base := new Base;
  check a is Base;
  check !(a is Extender);
  var b: Extender := new Extender;
  check b is Base;
  check b is Base2;
  check b is Extender;

  var c: Base := b;
  var d: Extender := c as Extender;
  var e: Extender := a as Extender
//                   ^^^^^^^^^^^^^ error: precondition does not hold
};

composite Top {
  var tValue: int
}

composite Left extends Top {
  var lValue: int
}
composite Right extends Top {
  var rValue: int
}
composite Bottom extends Left, Right {
  var bValue: int
}

procedure diamondInheritance()
  opaque
{
  var b: Bottom := new Bottom;
  b#lValue := 1;
  b#rValue := 2;
  b#bValue := 3;
  // tValue can not be used

  check b#lValue == 1;
  check b#rValue == 2;
  check b#bValue == 3;

  check b is Left;
  check b is Right;
  check b is Top;
  check b is Bottom
};

// A `Left` may be a `Bottom`, so testing it against, and casting it to, `Right` is allowed.
procedure crossCast()
  opaque
{
  var l: Left := new Bottom;
  check l is Right;
  var r: Right := l as Right;
  check r is Bottom;
  var m: Left := new Left;
  check !(m is Right);
  var s: Right := m as Right
//                ^^^^^^^^^^ error: precondition does not hold
};

// Currently does not pass. Implementation needs b type invariant mechanism that we have yet to add.
//procedure typedParameter(b: Bottom) opaque {
//  var b: Bottom := b;
//  assert b is Left;
//  assert b is Right;
//  assert b is Top;
//  assert b is Bottom;
//}
// current cortex-verify: missing L40 error: precondition does not hold
// current cortex-verify: missing L87 error: precondition does not hold
// current cortex-verify: extra L40 error: assertion does not hold
// current cortex-verify: extra L87 error: assertion does not hold
#end

-- A front-end-defined hierarchy with two tiers under one root, which is the shape a
-- front end needs for its exception classes: the root carries shared fields, a user
-- type inherits them from two levels up, and a sibling tier is provably outside the
-- catchable one. Only `extends` and `is` are exercised — no `throw`/`try` — so this
-- belongs with inheritance rather than with the exception tests, which rely on it.
#eval testLaurelExecution {} <|
#strata
program Laurel;

// Front-end-defined root and its two tiers: a catchable tier and a "fatal" tier
// as separate children of the root.
composite Exception {
  var message: string
}
composite AppException extends Exception {}
composite FatalError extends Exception {}

// A user-defined exception under the catchable tier.
composite MyError extends AppException {
  var code: int
}

procedure rootIsUsable()
  opaque
{
  // The front-end root carries `message` and is usable directly.
  var b: Exception := new Exception;
  b#message := "root";
  check b#message == "root";
  check b is Exception
};

procedure userExceptionIsRooted()
  opaque
{
  var e: MyError := new MyError;
  // `message` is inherited from `Exception` two levels up the chain.
  e#message := "boom";
  e#code := 42;
  check e#message == "boom";
  check e#code == 42;
  // A user exception is a subtype of its parent tier and of the root.
  check e is MyError;
  check e is AppException;
  check e is Exception
};

procedure fatalTierEscapesCatchAll()
  opaque
{
  // A fatal-tier value, bound at the root `Exception` (as a catch-all
  // binding would be), is provably not in the catchable tier — so a catch-all
  // predicated on `AppException` would not catch it. The escape falls out of
  // the subtype check, needing nothing beyond how the front-end wires `extends`.
  var f: Exception := new FatalError;
  check f is Exception;
  check !(f is AppException)
};

procedure runAll() entry
  opaque
  modifies *
{
  rootIsUsable();
  userExceptionIsRooted();
  fatalTierEscapesCatchAll()
};
#end

/-! ## Inheritance where the child, the parent, or both are GENERIC

Re-resolution builds the child's inherited-field scope from the parent's clone, so
monomorphization has to clone the parent at the arguments the child gives it. Three shapes, by
how the parent's type arguments relate to the child's:

* a CONCRETE parent (`Box<T> extends Base`) — nothing to substitute;
* a generic parent at the child's own argument (`Box<T> extends Base<T>`) — the ordinary
  Java shape, where `Box<int>` needs `Base$int` to exist;
* a REMAP (`P2<A, B> extends Pair<B, A>`) and a CONCRETIZATION
  (`Box<T> extends Base<int>`) — where the parent's arguments are not the child's.

The remap and concretization cases are the ones that catch an unsound upcast: subtyping is
checked through `substitutedAncestors`, so it has to apply the `extends` remap. A check that
compared arguments positionally without substituting would accept the WRONG supertype. Each
case reads a value back THROUGH the parent-typed variable, so the remap has to preserve
values and not merely type-check; the false twins pin that those reads are real.

Every block from here on marks an `entry`, so the substituted ancestor is also EXERCISED: the
read back through the parent-typed variable really happens, and the false twins' assertion
failures are reproduced at runtime as well as proved. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseC { var tag: int }
composite BoxC<T> extends BaseC { var val: T }

procedure genericChildConcreteParent()
  entry
  opaque
  modifies *
{
  var b: BoxC<int> := new BoxC<int>;
  b#tag := 1;
  b#val := 7;
  check b#tag == 1 && b#val == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseC { var tag: int }
composite BoxC<T> extends BaseC { var val: T }

procedure genericChildConcreteParentFalse()
  entry
  opaque
  modifies *
{
  var b: BoxC<int> := new BoxC<int>;
  b#tag := 1;
  check b#tag == 2
//^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- Generic parent at the child's own type argument: `BoxG<int>` needs `BaseG$int` emitted
-- first, and the inherited `tag: T` has to become `int` at the clone.
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseG<T> { var tag: T }
composite BoxG<T> extends BaseG<T> { var val: T }

procedure genericChildGenericParent()
  entry
  opaque
  modifies *
{
  var b: BoxG<int> := new BoxG<int>;
  b#tag := 1;
  b#val := 7;
  check b#tag == 1 && b#val == 7
};

// Two instantiations get two distinct parent clones, so the inherited field is typed per
// instantiation.
procedure genericChildGenericParentTwoInstantiations()
  entry
  opaque
  modifies *
{
  var bi: BoxG<int> := new BoxG<int>;
  bi#tag := 9;
  var bb: BoxG<bool> := new BoxG<bool>;
  bb#tag := true;
  check bi#tag == 9 && bb#tag == true
};

// Same-instantiation upcast: reading the inherited field through the parent-typed variable.
procedure upcastSameInstantiation()
  entry
  opaque
  modifies *
{
  var b: BoxG<int> := new BoxG<int>;
  b#tag := 5;
  var p: BaseG<int> := b;
  check p#tag == 5
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseG<T> { var tag: T }
composite BoxG<T> extends BaseG<T> { var val: T }

procedure genericChildGenericParentFalse()
  entry
  opaque
  modifies *
{
  var b: BoxG<int> := new BoxG<int>;
  b#tag := 1;
  check b#tag == 2
//^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseG<T> { var tag: T }
composite BoxG<T> extends BaseG<T> { var val: T }

procedure upcastSameInstantiationFalse()
  entry
  opaque
  modifies *
{
  var b: BoxG<int> := new BoxG<int>;
  b#tag := 1;
  var base: BaseG<int> := b;
  check base#tag == 2
//^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ### The REMAP: `P2<A, B> extends Pair<B, A>`

`P2<int, bool>`'s parent is `Pair<bool, int>` — so the inherited `fst` is a `bool` and `snd`
an `int`, the opposite of what a positional comparison would give. Both are read back
through the parent-typed variable, which is what makes the substitution observable rather
than merely accepted. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite PairR<A, B> { var fst: A
 var snd: B }
composite P2<A, B> extends PairR<B, A> { var extra: int }

procedure upcastThroughRemap()
  entry
  opaque
  modifies *
{
  var x: P2<int, bool> := new P2<int, bool>;
  x#fst := true;
  x#snd := 9;
  var p: PairR<bool, int> := x;
  check p#fst == true && p#snd == 9
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite PairR<A, B> { var fst: A
 var snd: B }
composite P2<A, B> extends PairR<B, A> { var extra: int }

procedure upcastThroughRemapFalse()
  entry
  opaque
  modifies *
{
  var x: P2<int, bool> := new P2<int, bool>;
  x#snd := 9;
  var p: PairR<bool, int> := x;
  check p#snd == 8
//^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ### The CONCRETIZATION: `BoxK<T> extends BaseK<int>`

The parent's argument does not depend on the child's at all, so `BoxK<bool>`'s parent is
`BaseK<int>` — the inherited field is an `int` regardless of how the child is instantiated. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseK<S> { var b: S }
composite BoxK<T> extends BaseK<int> { var v: T }

procedure upcastThroughConcretization()
  entry
  opaque
  modifies *
{
  var x: BoxK<bool> := new BoxK<bool>;
  x#b := 7;
  var p: BaseK<int> := x;
  check p#b == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseK<S> { var b: S }
composite BoxK<T> extends BaseK<int> { var v: T }

procedure upcastThroughConcretizationFalse()
  entry
  opaque
  modifies *
{
  var x: BoxK<bool> := new BoxK<bool>;
  x#b := 7;
  var p: BaseK<int> := x;
  check p#b == 6
//^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- Writing to an inherited field whose type came through the remap. `GHolder<int, bool>`
-- extends `Base<bool, int>`, so the inherited `h: U` is a `bool` — the child's SECOND
-- argument, not its first. A write of `false` is therefore the correct one, and accepting it
-- is what shows the remap is applied to field TYPES and not only to the ancestor list.
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BaseH<U, V> { var h: U }
composite GHolder<A, B> extends BaseH<B, A> { var k: int }

procedure remappedInheritedFieldWrite(g: GHolder<int, bool>)
  opaque
  modifies g
{
  g#h := false
};

// The write above takes a `GHolder<int, bool>` argument, so it needs a driver to be reached
// from an entry point. Allocating and passing one is enough: the remapped field write then
// really executes rather than only being verified.
procedure driveRemappedInheritedFieldWrite()
  entry
  opaque
  modifies *
{
  var g: GHolder<int, bool> := new GHolder<int, bool>;
  remappedInheritedFieldWrite(g)
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## A CONCRETE composite extending a generic INSTANTIATION

`IntBox extends BoxI<int>` inverts the earlier shapes: the child is not generic, but its
parent is a monomorph, so a user-written composite inherits from a GENERATED one. The
transitive case puts the monomorph two levels up (`Super extends IntBox extends BoxI<int>`).

Each case reads the inherited field back, once on the child directly, which re-resolution
rejects if the child did not inherit it, and once through the upcast, which the subtyping check
covers. The wrong-target rejections are in `Resolution/Types/Composites/Inheritance.lean`. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BoxI<T> { var val: T }
composite IntBox extends BoxI<int> { var w: int }
composite Super extends IntBox { var z: int }

// No upcast here, which is what isolates the inherited field from the subtyping check: the
// field is only in scope on `IntBox` if it inherits it from the monomorph parent, so a lost
// field fails at re-resolution rather than at the assertion.
procedure concreteChildInheritedFieldDirect()
  entry
  opaque
  modifies *
{
  var ib: IntBox := new IntBox;
  ib#val := 5;
  check ib#val == 5
};

// Upcast to the monomorph parent and read through it.
procedure concreteChildUpcastToMonomorph()
  entry
  opaque
  modifies *
{
  var ib: IntBox := new IntBox;
  ib#val := 5;
  var b: BoxI<int> := ib;
  var got: int := b#val;
  check got == 5
};

// Three levels, with the monomorph at the top of the chain.
procedure concreteChildUpcastTransitive()
  entry
  opaque
  modifies *
{
  var s: Super := new Super;
  s#val := 9;
  var b: BoxI<int> := s;
  check b#val == 9
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- SOUNDNESS twin: the value read through the upcast is the one written, so a false claim must
-- fail rather than passing on an inherited field left unconstrained by the clone.
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BoxI<T> { var val: T }
composite IntBox extends BoxI<int> { var w: int }

procedure concreteChildUpcastFalse()
  entry
  opaque
  modifies *
{
  var ib: IntBox := new IntBox;
  ib#val := 5;
  var b: BoxI<int> := ib;
  var got: int := b#val;
  check got == 6
//^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- A `BoxI<int>` may be a `TaggedBox`, which is a `Tag`, so the two can be tested against and cast
-- to each other.
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite BoxI<T> { var val: T }
composite Tag {}
composite TaggedBox extends BoxI<int>, Tag {}

procedure crossCastWithMonomorph()
  entry
  opaque
  modifies *
{
  var b: BoxI<int> := new TaggedBox;
  check b is Tag;
  var t: Tag := b as Tag;
  var u: Tag := new TaggedBox;
  var c: BoxI<int> := u as BoxI<int>;
  var v: Tag := new Tag;
  check !(v is BoxI<int>)
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a type test against a non-composite type, Cortex does not support generic composite types, Cortex does not support a cast to a non-composite type, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support a type test against a non-composite type, Cortex does not support generic composite types, Cortex does not support a cast to a non-composite type, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end
