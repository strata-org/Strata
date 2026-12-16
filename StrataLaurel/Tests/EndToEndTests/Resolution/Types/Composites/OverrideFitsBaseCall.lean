/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # An override fits a call of the method it overrides

A call of a base method runs an override in its place, passing the base's parameter types and
expecting its output types. Resolution types that call as one written in the overrider, through
every ancestor declaring the method and every view of it, and rejects an override where it does not
type-check, whether or not the program makes such a call. Each block pins the diagnostic and where
it is reported. -/

-- In the overrider's scope `T` matches only `T`: `Sub.get` returns a `T` where a call of `Box.get`
-- expects a `nat31`.
#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat31 = x: int where x >= 0 & x <= 2147483647 witness 0
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: nat31) opaque { r := 0 };
}
composite Sub<T> extends Box<T> {
  procedure get(self: Sub<T>, d: T) returns (r: T) opaque { r := d };
//          ^^^ error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'nat31', got 'T'. An override must accept the arguments of the method it overrides and return values of its output types.
}
procedure u() opaque { var b: Box<int> := new Sub<int>; var r: nat31 := b#get(1) };
// current cortex-resolve: missing L7 error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'nat31', got 'T'. An override must accept the arguments of the method it overrides and return values of its output types.
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

-- So for a parameter: a call of `Box.get` passes a `T` as `Sub.get`'s `d: int`.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  procedure get(self: Box<T>, d: T, e: T) returns (r: int) opaque { r := 0 };
}
composite Sub<T> extends Box<T> {
  procedure get(self: Sub<T>, d: int, e: T) returns (r: int) opaque { r := d };
//          ^^^ error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'int', got 'T'
}
procedure u() opaque { var b: Box<int> := new Sub<int>; var r: int := b#get(1, 1) };
// current cortex-resolve: missing L6 error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'int', got 'T'
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

-- And for an array parameter, in a program that calls no `get`: a call of `Box.get` passes an
-- `Array<T>` as `Sub.get`'s `d: Array<int>`.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  procedure get(self: Box<T>, d: Array<T>) returns (r: int) opaque { r := 0 };
}
composite Sub<T> extends Box<T> {
  procedure get(self: Sub<T>, d: Array<int>) returns (r: int) opaque { r := 1 };
//          ^^^ error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'Array<int>', got 'Array<T>'
}
// current cortex-resolve: missing L6 error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'Array<int>', got 'Array<T>'
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

-- An override is reported once, though the call through each ancestor declaring the method
-- mistypes it.
#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat31 = x: int where x >= 0 & x <= 2147483647 witness 0
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: nat31) opaque { r := 0 };
}
composite Mid<T> extends Box<T> {
  procedure get(self: Mid<T>, d: T) returns (r: nat31) opaque { r := 0 };
}
composite Sub<T> extends Mid<T> {
  procedure get(self: Sub<T>, d: T) returns (r: T) opaque { r := d };
//          ^^^ error: override 'Sub.get' is incompatible with the method it overrides on 'Mid': where a call of 'Mid.get' runs it, expected 'nat31', got 'T'. An override must accept the arguments of the method it overrides and return values of its output types.
}
// current cortex-resolve: missing L10 error: override 'Sub.get' is incompatible with the method it overrides on 'Mid': where a call of 'Mid.get' runs it, expected 'nat31', got 'T'. An override must accept the arguments of the method it overrides and return values of its output types.
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
#end

-- An override is typed against every ancestor declaring the method, not only its parents: here
-- `Box.get`, two levels up.
#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat31 = x: int where x >= 0 & x <= 2147483647 witness 0
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: nat31) opaque { r := 0 };
}
composite Mid<T> extends Box<T> { }
composite Sub<T> extends Mid<T> {
  procedure get(self: Sub<T>, d: T) returns (r: T) opaque { r := d };
//          ^^^ error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'nat31', got 'T'
}
// current cortex-resolve: missing L8 error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, expected 'nat31', got 'T'
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
#end

-- Typed once per distinct parameter and output types: `A.get`'s `Animal` takes `Sub.get`'s `Dog`;
-- `B.get`'s `Cat`, with the same parameter types, does not.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { var age: int }
composite Dog extends Animal { var bark: int }
composite Cat extends Animal { var purr: int }
composite A {
  procedure get<V>(self: A, d: int, e: V) returns (r: Animal) opaque { r := new Animal };
}
composite B {
  procedure get<V>(self: B, d: int, e: V) returns (r: Cat) opaque { r := new Cat };
}
composite Sub extends A, B {
  procedure get<V>(self: Sub, d: int, e: V) returns (r: Dog) opaque { r := new Dog };
//          ^^^ error: override 'Sub.get' is incompatible with the method it overrides on 'B': where a call of 'B.get' runs it, expected 'Cat', got 'Dog'
}
// current cortex-resolve: missing L12 error: override 'Sub.get' is incompatible with the method it overrides on 'B': where a call of 'B.get' runs it, expected 'Cat', got 'Dog'
#end

-- A view whose parameter types differ from another's, at equal output types, is typed too: through
-- `M2`, a `Sub<T>` is a `Box<int>`, whose `get` passes an `int` as `Sub.get`'s `d: T`.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  procedure get<V>(self: Box<T>, d: T, e: V) returns (r: int) opaque { r := 0 };
}
composite M2 extends Box<int> { }
composite Sub<T> extends Box<T>, M2 {
  procedure get<V>(self: Sub<T>, d: T, e: V) returns (r: int) opaque { r := 1 };
//          ^^^ error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, cannot pass 'int' as the 'T' parameter of 'get'
}
// current cortex-resolve: missing L7 error: override 'Sub.get' is incompatible with the method it overrides on 'Box': where a call of 'Box.get' runs it, cannot pass 'int' as the 'T' parameter of 'get'
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

-- The receiver is checked like any argument: a call of `Base.m` passes a `Sub` as `Sub.m`'s
-- `self: Other`.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Other { var k: int }
composite Base {
  procedure m(self: Base, x: int) returns (r: int) opaque { r := 0 };
}
composite Sub extends Base {
  procedure m(self: Other, x: int) returns (r: int) opaque { r := 1 };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot pass 'Sub' as the 'Other' receiver of 'm'
}
// current cortex-resolve: missing L7 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot pass 'Sub' as the 'Other' receiver of 'm'
#end

-- An override's own type parameters are inferred from the base's parameter types: `Pair<V, V>`
-- cannot take a `Pair<int, bool>`.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Pair<A, B> {
  var a: A
  var b: B
}
composite Base {
  procedure m(self: Base, x: Pair<int, bool>) returns (r: int) opaque { r := 0 };
}
composite Sub extends Base {
  procedure m<V>(self: Sub, x: Pair<V, V>) returns (r: int) opaque { r := 1 };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot pass 'Pair<int, bool>' as the 'Pair<int, int>' parameter of 'm'
}
// current cortex-resolve: missing L10 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot pass 'Pair<int, bool>' as the 'Pair<int, int>' parameter of 'm'
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

-- A bare `V` output is inferred from the arguments, here as `Dog`, where `Base.m` returns a `Cat`.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { var age: int }
composite Dog extends Animal { var bark: int }
composite Cat extends Animal { var purr: int }
composite Base {
  procedure m(self: Base, x: Dog) returns (r: Cat) opaque { r := new Cat };
}
composite Sub extends Base {
  procedure m<V>(self: Sub, x: V) returns (r: V) opaque { r := x };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, expected 'Cat', got 'Dog'
}
// current cortex-resolve: missing L9 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, expected 'Cat', got 'Dog'
#end

-- A bare `V` output leaves `V` to the arguments, which disagree.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { var age: int }
composite Dog extends Animal { var bark: int }
composite Cat extends Animal { var purr: int }
composite Base {
  procedure m(self: Base, x: Dog, y: Cat) returns (r: Animal) opaque { r := x };
}
composite Sub extends Base {
  procedure m<V>(self: Sub, x: V, y: V) returns (r: V) opaque { r := x };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot infer type argument 'V' of 'm': 'Dog' and 'Cat' disagree
}
// current cortex-resolve: missing L9 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot infer type argument 'V' of 'm': 'Dog' and 'Cat' disagree
#end

-- The base method's type parameters and the overrider's are fixed, so they disagree as `Dog` and
-- `Cat` do.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> {
  procedure m<V>(self: Box<T>, x: V, y: T) returns (r: int) opaque { r := 0 };
}
composite Sub<T> extends Box<T> {
  procedure m<U>(self: Sub<T>, x: U, y: U) returns (r: int) opaque { r := 1 };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Box': where a call of 'Box.m' runs it, cannot infer type argument 'U' of 'm': 'V' and 'T' disagree
}
// current cortex-resolve: missing L6 error: override 'Sub.m' is incompatible with the method it overrides on 'Box': where a call of 'Box.m' runs it, cannot infer type argument 'U' of 'm': 'V' and 'T' disagree
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

-- The base method's `T` is not the overrider's, though they share a name.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Base {
  procedure m<T>(self: Base, x: T) returns (r: int) opaque { r := 0 };
}
composite Sub<T> extends Base {
  procedure m(self: Sub<T>, x: T) returns (r: int) opaque { r := 1 };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot pass 'Base.m.T' as the 'T' parameter of 'm'
}
// current cortex-resolve: missing L6 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot pass 'Base.m.T' as the 'T' parameter of 'm'
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
#end

-- A type parameter of the override that a call of the base leaves open is reported, without
-- advice to annotate the call.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Base {
  procedure m(self: Base, x: int) returns (r: int) opaque { r := 0 };
}
composite Sub extends Base {
  procedure m<V>(self: Sub, x: int) returns (r: int) opaque { r := 1 };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot infer type argument 'V' of 'm'. An override must accept
}
// current cortex-resolve: missing L6 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, cannot infer type argument 'V' of 'm'. An override must accept
#end

-- An output narrower in the base than in the override is a type error: a call of `Base.m` would
-- read a `Dog`'s `bark` from an `Animal`.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { var age: int }
composite Dog extends Animal { var bark: int }
composite Base {
  procedure m(self: Base) returns (r: Dog) opaque { r := new Dog };
}
composite Sub extends Base {
  procedure m(self: Sub) returns (r: Animal) opaque { r := new Animal };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, expected 'Dog', got 'Animal'
}
procedure main() opaque modifies * { var b: Base := new Sub; var r: Dog := b#m(); var k: int := r#bark };
// current cortex-resolve: missing L8 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, expected 'Dog', got 'Animal'
#end

-- So is an override with fewer outputs than its base.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Base {
  procedure m(self: Base) returns (a: int, b: int) opaque { a := 0; b := 0 };
}
composite Sub extends Base {
  procedure m(self: Sub) returns (a: int) opaque { a := 1 };
//          ^ error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, expected '(int, int)', got 'int'
}
procedure main() opaque modifies * { var x: Base := new Sub; assign var a: int, var b: int := x#m() };
// current cortex-resolve: missing L6 error: override 'Sub.m' is incompatible with the method it overrides on 'Base': where a call of 'Base.m' runs it, expected '(int, int)', got 'int'
#end

-- An inheritance cycle is reported, and nothing about its overrides.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Cell<X> { var v: X }
composite A<T> extends B<Cell<T>> { procedure m(self: A<T>, x: T) returns (r: int) opaque { r := 0 }; }
composite B<T> extends A<Cell<T>> { procedure m(self: B<T>, x: T) returns (r: int) opaque { r := 0 }; }
//                     ^^^^^^^^^^ error: a composite type can not inherit from itself
// current cortex-resolve: missing L4 error: a composite type can not inherit from itself
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end
