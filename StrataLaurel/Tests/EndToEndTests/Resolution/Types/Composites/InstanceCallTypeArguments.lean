/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # An instance call's type arguments

`obj#m(…)` takes the declaring composite's type parameters from the receiver and infers the
method's own from the arguments and the expected type. Each block pins calls this rejects at
resolution, most beside a call it accepts. Calls like these run through the whole pipeline in
`Execution/Types/Composites/InstanceProcedures.lean`. -/

/-! ## The receiver fixes the composite's parameters, through an `extends` remap

`Flip<X, Y> extends Base<Y, X>`, so `Flip<int, bool>` reaches `Base`'s methods at `X := bool`,
not at the `int` its own first type argument would suggest, in parameters and results alike. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Base<X, Y> {
  var a: X
  var b: Y
  procedure fst(self: Base<X, Y>)
    returns (r: X)
    opaque
    ensures r == self#a
  { r := self#a };
  procedure same(self: Base<X, Y>, x: X)
    returns (r: X)
    opaque
    ensures r == x
  { r := x };
}
composite Flip<X, Y> extends Base<Y, X> { var z: int }

procedure remappedOwnerParameter()
  opaque
{
  var f: Flip<int, bool> := new Flip<int, bool>;
  var h: bool := f#fst();
  var g: int := f#fst();
//              ^^^^^^^ error: expected 'int', got 'bool'
  var k: bool := f#same(true);
  var j: bool := f#same(1);
//                      ^ error: cannot pass 'int' as the 'bool' parameter of 'same'
  check 1 == 1
};
// current cortex-resolve: missing L23 error: expected 'int', got 'bool'
// current cortex-resolve: missing L26 error: cannot pass 'int' as the 'bool' parameter of 'same'
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L21 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L21 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L16 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L21 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L21 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L21 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L21 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L5 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L5 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## A method's own type parameter is inferred from the argument -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  var val: T
  procedure idu<U>(self: Box<T>, x: U)
    returns (r: U)
    opaque
    ensures r == x
  { r := x };
}

procedure ownParameter()
  opaque
{
  var b: Box<int> := new Box<int>;
  var y: int := b#idu(5);
  var z: bool := b#idu(5);
//               ^^^^^^^^ error: expected 'bool', got 'int'
  check 1 == 1
};
// current cortex-resolve: missing L16 error: expected 'bool', got 'int'
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L14 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## A repeated type parameter couples its arguments -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  var val: T
  procedure two<U>(self: Box<T>, x: U, y: U)
    returns (r: U)
    opaque
    ensures r == x
  { r := x };
}

procedure coupledOwnParameter()
  opaque
{
  var b: Box<int> := new Box<int>;
  var w: int := b#two(1, 2);
  var z: int := b#two(1, true);
//              ^^^^^^^^^^^^^^ error: cannot infer type argument 'U' of 'two': 'int' and 'bool' disagree
  check 1 == 1
};
// current cortex-resolve: missing L16 error: cannot infer type argument 'U' of 'two': 'int' and 'bool' disagree
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L14 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## Several outputs, and an `inout` parameter, are instantiated too -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  var val: T
  procedure both<U>(self: Box<T>, x: U)
    returns (a: U, b: T)
    opaque
    ensures a == x
  { a := x; b := self#val };
  procedure keep<U>(self: Box<T>, x: U)
    returns (x: U)
    opaque
    ensures true
  { };
}

procedure instantiatedOutputs()
  opaque
{
  var b: Box<int> := new Box<int>;
  var y: int := 0;
  var z: int := 0;
  var w: bool := true;
  assign y, z := b#both(5);
  assign y, w := b#both(5);
//               ^^^^^^^^^ error: expected '(int, bool)', got '(int, int)'
  assign z := b#keep(z);
  assign w := b#keep(7);
//            ^^^^^^^^^ error: expected 'bool', got 'int'
  check 1 == 1
};
// current cortex-resolve: missing L24 error: expected '(int, bool)', got '(int, int)'
// current cortex-resolve: missing L27 error: expected 'bool', got 'int'
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L19 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L19 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L19 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L19 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L19 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L19 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L4 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## In a generic method, the receiver still fixes the composite's parameters

On a `Box<int>`, `mix`'s `a: T` is an `int` slot and its result an `int`, whatever the arguments
say: `true` is the wrong argument, rather than a binding of `T`, even where two arguments meet
in `T` as in `pair`. A wrong variable is reported where it is passed, not where it is declared,
and alone: not with `fill`'s `V`, which it would have bound, as undetermined too. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  var v: T
  procedure mix<U>(self: Box<T>, a: T, b: U)
    returns (r: T)
    opaque
    ensures r == a
  { r := a };
  procedure pair<U>(self: Box<T>, a: T, c: T, b: U)
    returns (r: T)
    opaque
    ensures r == a
  { r := a };
  procedure fill<V>(self: Box<T>, s: Set<V>)
    opaque
    ensures true;
}

procedure ownerParameterInGenericMethod(flag: bool)
  opaque
{
  var bi: Box<int> := new Box<int>;
  var g: int := bi#mix(2, 5);
  var h: int := bi#mix(true, 5);
//                     ^^^^ error: cannot pass 'bool' as the 'int' parameter of 'mix'
  var k: int := bi#mix(flag, 5);
//                     ^^^^ error: cannot pass 'bool' as the 'int' parameter of 'mix'
  var w: bool := bi#mix(2, 5);
//               ^^^^^^^^^^^^ error: expected 'bool', got 'int'
  var p: int := bi#pair(1, 2, 5);
  var q: int := bi#pair(true, 2, 5);
//                      ^^^^ error: cannot pass 'bool' as the 'int' parameter of 'pair'
  bi#fill(5);
//        ^ error: cannot pass 'int' as the 'Set<V>' parameter of 'fill'
  check 1 == 1
};
// current cortex-resolve: missing L24 error: cannot pass 'bool' as the 'int' parameter of 'mix'
// current cortex-resolve: missing L26 error: cannot pass 'bool' as the 'int' parameter of 'mix'
// current cortex-resolve: missing L28 error: expected 'bool', got 'int'
// current cortex-resolve: missing L31 error: cannot pass 'bool' as the 'int' parameter of 'pair'
// current cortex-resolve: missing L33 error: cannot pass 'int' as the 'Set<V>' parameter of 'fill'
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L22 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L22 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L22 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L22 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L22 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L22 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L22 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L22 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L22 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## An argument wider than the receiver's binding

`a` is an `Animal`, which `b`'s `T := Dog` does not admit. The lifted call would bind `T := Animal`
and reject `b`; here `a` is the one blamed. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
composite Box<T> {
  var v: T
  procedure put(self: Box<T>, x: T)
    opaque
    ensures true;
}

procedure widerArgument(b: Box<Dog>, d: Dog, a: Animal)
  opaque
{
  b#put(d);
  b#put(a);
//      ^ error: cannot pass 'Animal' as the 'Dog' parameter of 'put'
  check 1 == 1
};
// current cortex-resolve: missing L15 error: cannot pass 'Animal' as the 'Dog' parameter of 'put'
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L11 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L11 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L11 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## A type parameter only the binding can fix

`mk<V>` mentions `V` in its result alone: an annotated binding determines it, an unannotated one
leaves it undetermined. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  var v: T
  procedure mk<V>(self: Box<T>)
    returns (r: V)
    opaque
    ensures true;
}

procedure determinedByTheBinding()
  opaque
{
  var bi: Box<int> := new Box<int>;
  var g: int := bi#mk();
  var x := bi#mk();
//         ^^^^^^^ error: cannot infer type argument 'V' of 'mk': annotate the variable or output it is assigned to with a concrete type
  check 1 == 1
};
// current cortex-resolve: missing L15 error: cannot infer type argument 'V' of 'mk': annotate the variable or output it is assigned to with a concrete type
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L13 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L13 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L13 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L13 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## A receiver in the caller's type variables

`b`'s `T := U` in `outer<U>` is what the arguments are passed at, as in the static call the lift
makes, and `U` is one fixed type there, which neither a `Dog`, a `Cat` nor `5` is; `b#put(5)` is a
`U`, which no `show` takes. With no argument at `T`, `b#get()` is a `U` too, which `idf` can infer
its `V` from. In `inMap<U>`, `m`'s `T := Map<int, U>` outranks `5`, which contradicts it. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
composite Cat extends Animal { }
composite Box<T> {
  var v: T
  procedure put(self: Box<T>, a: T)
    returns (r: T)
    opaque
    ensures r == a
  { r := a };
  procedure pick(self: Box<T>, a: T, c: T)
    returns (r: T)
    opaque
    ensures r == a
  { r := a };
  procedure get(self: Box<T>)
    returns (r: T)
    opaque
    ensures r == self#v
  { r := self#v };
}
procedure idf<V>(a: V)
  returns (r: V)
  opaque
  ensures r == a
{ r := a };
procedure show(x: int) opaque;
procedure show(x: bool) opaque;

procedure outer<U>(b: Box<U>, u: U, d: Dog, c: Cat)
  opaque
{
  var g := b#get();
  var h := idf(g);
  var w: U := b#put(u);
  var p: U := b#pick(d, c);
//                   ^ error: cannot pass 'Dog' as the 'U' parameter of 'pick'
//                      ^ error: cannot pass 'Cat' as the 'U' parameter of 'pick'
  show(b#put(5));
//           ^ error: cannot pass 'int' as the 'U' parameter of 'put'
//^^^^^^^^^^^^^^ error: no overload of 'show' matches the argument types
  check 1 == 1
};

procedure inMap<U>(m: Box<Map<int, U>>)
  opaque
{
  var y: Map<int, U> := m#put(5);
//                            ^ error: cannot pass 'int' as the 'Map<int, U>' parameter of 'put'
  check 1 == 1
};
// current cortex-resolve: missing L37 error: cannot pass 'Dog' as the 'U' parameter of 'pick'
// current cortex-resolve: missing L37 error: cannot pass 'Cat' as the 'U' parameter of 'pick'
// current cortex-resolve: missing L40 error: cannot pass 'int' as the 'U' parameter of 'put'
// current cortex-resolve: missing L40 error: no overload of 'show' matches the argument types
// current cortex-resolve: missing L49 error: cannot pass 'int' as the 'Map<int, U>' parameter of 'put'
// current cortex-resolve: extra L17 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L12 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L46 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L31 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L31 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L31 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L31 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L31 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L46 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L17 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L17 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## In a static call, an instance call's inferred type reaches the arguments around it

`bs#put(s)` is a `Set<int>`, so `same2`'s `U` is determined and `setEmpty()` typed, after it or
before it: solving the call solves `setEmpty`'s type argument, whichever is resolved first.
Likewise through methods `SubBox` inherits: `getSet`'s `Set<int>` types `setEmpty()`, and
`getMap`'s `Map<int, T>` the `int` of `mkThing()`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  var v: T
  procedure put(self: Box<T>, a: T)
    returns (r: T)
    opaque
    ensures r == a
  { r := a };
  procedure getSet(self: Box<T>)
    returns (r: Set<int>)
    opaque
    ensures true;
  procedure getMap(self: Box<T>)
    returns (r: Map<int, T>)
    opaque
    ensures true;
}
composite SubBox<T> extends Box<T> { var w: int }
procedure same2<U>(x: U, y: U)
  opaque
  ensures true;
procedure pick<U>(x: U, y: U)
  returns (r: U)
  opaque
  ensures r == x
{ r := x };
procedure mkThing<A>()
  returns (r: A)
  opaque
  ensures true;
procedure keyOf<K>(k: K, m: Map<K, bool>)
  returns (r: K)
  opaque
  ensures r == k
{ r := k };

procedure instanceCallsInAStaticCall(s: Set<int>)
  opaque
{
  var bs: Box<Set<int>> := new Box<Set<int>>;
  same2(bs#put(s), setEmpty());
  same2(setEmpty(), bs#put(s));
  var sb: SubBox<bool> := new SubBox<bool>;
  var n := pick(setEmpty(), sb#getSet());
  var k := keyOf(mkThing(), sb#getMap());
  check 1 == 1
};
// current cortex-resolve: extra L13 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L43 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L43 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L40 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L40 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L18 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L40 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L40 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L43 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L43 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## An unresolved receiver is the only error

With no composite to look the method up in, the call binds nothing, not the generic procedure of
that name, so nothing is inferred for it. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure mk<V>()
  returns (r: V)
  opaque
  ensures true;

procedure unresolvedReceiver()
  opaque
{
  var x := nope#mk();
//         ^^^^ error: Resolution failed: 'nope' is not defined
  check 1 == 1
};
// current cortex-resolve: missing L10 error: Resolution failed: 'nope' is not defined
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support an instance call that does not resolve to an instance procedure
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support the frame of procedure 'unresolvedReceiver'
// current cortex-resolve: extra L1 strata-bug: cannot translate Unknown type to Core
#end

/-! ## A receiver of a subclass that fixes `T`

A subclass keeps what its `extends` clause fixes: `T` is `int` on an `IntBox`, and on a raw
`Mixed` too, though that determines none of `Mixed`'s own type parameters. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  var v: T
  procedure get(self: Box<T>) returns (r: T) opaque;
}
composite IntBox extends Box<int> { }
composite Mixed<U> extends Box<int> { }

procedure fromSubclass(ib: IntBox)
  opaque
{
  var n: int := ib#get();
  var b: bool := ib#get()
//               ^^^^^^^^ error: expected 'bool', got 'int'
};

procedure fromRawSubclass(m: Mixed)
  opaque
{
  var n: int := m#get();
  var b: bool := m#get()
//               ^^^^^^^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L13 error: expected 'bool', got 'int'
// current cortex-resolve: missing L21 error: expected 'bool', got 'int'
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

/-! ## A gradual expected type settles nothing

A raw `Box` is consistent with every `Box`, so an expected `Cell<Box>` does not let an instance
call take a `Box<bool>` into a `Holder<Box<int>>`, through an alias, in a map, or as the `Unknown`
of a raw holder's field. It takes a `Box<int>`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var v: T }
composite Cell<X> { var v: X }
composite Pair<A, B> { var a: A var b: B }
composite Wrap<T> { var f: Cell<Box<T>> }
type W = Pair<int, Box>
composite Holder<T> {
  procedure put(self: Holder<T>, x: T) returns (r: Cell<T>) opaque { r := new Cell<T> };
  procedure mk(self: Holder<T>, x: T) returns (r: TotalMap int T) opaque { r := r };
}
procedure main() opaque modifies * {
  var h: Holder<Box<int>> := new Holder<Box<int>>; var bi: Box<int> := new Box<int>;
  var c: Cell<Box> := h#put(bi);
  var bb: Box<bool> := new Box<bool>; var d: Cell<Box> := h#put(bb)
//                                                              ^^ error: cannot pass 'Box<bool>' as the 'Box<int>' parameter of 'put'
};
procedure inAlias(h: Holder<Pair<int, Box<int>>>, pb: Pair<int, Box<bool>>) opaque {
  var e: Cell<W> := h#put(pb)
//                        ^^ error: cannot pass 'Pair<int, Box<bool>>' as the 'Pair<int, Box<int>>' parameter of 'put'
};
procedure inRawField(h: Holder<Box<int>>, bb: Box<bool>) opaque modifies * {
  var w: Wrap := new Wrap<int>; w#f := h#put(bb)
//                                           ^^ error: cannot pass 'Box<bool>' as the 'Box<int>' parameter of 'put'
};
procedure inMap(h: Holder<Box<int>>, bb: Box<bool>) opaque {
  var m: TotalMap int Box := h#mk(bb)
//                                ^^ error: cannot pass 'Box<bool>' as the 'Box<int>' parameter of 'mk'
};
// current cortex-resolve: missing L14 error: cannot pass 'Box<bool>' as the 'Box<int>' parameter of 'put'
// current cortex-resolve: missing L18 error: cannot pass 'Pair<int, Box<bool>>' as the 'Pair<int, Box<int>>' parameter of 'put'
// current cortex-resolve: missing L22 error: cannot pass 'Box<bool>' as the 'Box<int>' parameter of 'put'
// current cortex-resolve: missing L26 error: cannot pass 'Box<bool>' as the 'Box<int>' parameter of 'mk'
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L25 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L25 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L22 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L21 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L21 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L18 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L17 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L17 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L14 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L13 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L12 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L12 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L12 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L12 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L12 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L12 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L12 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L14 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L17 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L17 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L21 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L21 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L25 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L25 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## Too many arguments are reported as such where the expected type settles the receiver -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Obj { var k: int }
composite Dog extends Obj { var bark: int }
composite Cell<X> { var v: X }
composite Sub extends Obj { procedure m<V>(self: V, x: V) returns (r: Cell<V>) opaque { r := new Cell<V> }; }
procedure main(s: Sub, d: Dog) opaque { var c: Cell<Obj> := s#m(d, d) };
//                                                          ^^^^^^^^^ error: call to 'm' expects 1 argument(s) but 2 were provided
// current cortex-resolve: missing L6 error: call to 'm' expects 1 argument(s) but 2 were provided
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
#end

/-! ## A receiver that is not of the method's `self` type is a type error. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Other { var k: int }
composite Sub { procedure m(self: Other, x: int) returns (r: int) opaque { r := 1 }; }
procedure main() opaque { var s: Sub := new Sub; var r: int := s#m(1) };
//                                                             ^ error: cannot pass 'Sub' as the 'Other' receiver of 'm'
// current cortex-resolve: missing L4 error: cannot pass 'Sub' as the 'Other' receiver of 'm'
#end
