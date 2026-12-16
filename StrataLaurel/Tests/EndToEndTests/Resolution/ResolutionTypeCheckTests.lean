/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
/-
Tests that the resolution pass detects type checking errors — e.g. using an int
where a bool is expected, or passing the wrong type to a procedure.
-/

meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Non-boolean conditions -/

#eval testLaurelResolution <|
#strata
program Laurel;

procedure voidReturn(x: int)
  returns (r: int)
{
  r := 1;
  return
};
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(x: int): int {
  if x then 1 else 0
//   ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L3 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure foo: expression x has type int, expected bool: Impossible to unify int with bool.
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure baz() opaque {
  var x: int := 42;
  check x
//      ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L4 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure baz: expression x has type int, expected bool: Impossible to unify int with bool.
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure qux() opaque {
  var x: int := 42;
  assume x
//       ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L4 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure qux: expression x has type int, expected bool: Impossible to unify int with bool.
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure wh() opaque {
  var x: int := 1;
  while (x) { }
//       ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L4 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure wh: expression x has type int, expected bool: Impossible to unify int with bool.
#end

/-! ## Logical operator type checks -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(x: int, y: bool): bool {
  x && y
//^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L3 error: expected 'bool', got 'int'
#end

/-! ## Numeric operator type checks -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure cmp(x: string, y: int): bool {
  x < y
//^^^^^ error: no overload of '$lt' matches the argument types
};
// current cortex-resolve: missing L3 error: no overload of '$lt' matches the argument types
#end

/-! ## Assignment type checks -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure invalidAssignment() opaque {
  var x: int := true
//              ^^^^ error: expected 'int', got 'bool'
};
// current cortex-resolve: missing L3 error: expected 'int', got 'bool'
// current cortex-resolve: extra L1 error: procedure invalidAssignment: expression true has type bool, expected int: Impossible to unify bool with int.
#end

/-! ## Procedure return type checks -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(): int {
  return true
//       ^^^^ error: expected 'int', got 'bool'
};
// current cortex-resolve: missing L3 error: expected 'int', got 'bool'
// current cortex-resolve: extra L1 error: function foo$asFunction: expression true has type bool, expected int: Impossible to unify bool with int.
#end

/-! ## Call argument type checks -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure bar(x: int): int { x };
procedure foo(): int {
  bar(true)
//    ^^^^ error: expected 'int', got 'bool'
};
// current cortex-resolve: missing L4 error: expected 'int', got 'bool'
// current cortex-resolve: extra L1 error: procedure foo: expression true has type bool, expected int: Impossible to unify int with bool.
#end

/-! ## Equality operator type checks -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure cmp(x: int, y: string): bool {
  x == y
//^^^^^^ error: cannot compare 'int' with 'string' using '=='
};
// current cortex-resolve: missing L3 error: cannot compare 'int' with 'string' using '=='
#end

/-! ### The operand types come from call-site type-argument inference

`select<K,V>(map: TotalMap K V, key: K) : V` only reports `bool` here because the call's type
arguments are inferred from the actual argument types (`callSiteTypeSubst`). Without that the
declared `V` reaches the comparison as a bare `.TVar`, which `isConsistent` treats as a gradual
wildcard, and NO resolution diagnostic is emitted — the program is then rejected much later by
Core's own type checking, so a coarse "is it rejected?" corpus case cannot tell the two apart.
This annotated form can: it pins the diagnostic AND its source range at resolution time. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure mapRead(m: TotalMap int bool): bool {
  select(m, 1) == 9
//^^^^^^^^^^^^^^^^^ error: cannot compare 'bool' with 'int' using '=='
};
// current cortex-resolve: missing L3 error: cannot compare 'bool' with 'int' using '=='
#end

/-! ### A generic datatype destructor reports its field type at the receiver's instantiation

`Opt..value!` is declared to return `T`. Unlike a procedure the instantiation is not in a
parameter — a destructor's only argument IS the datatype value — so `Synth.staticCall` pairs the
datatype's declared parameters with the RECEIVER's type arguments (`Opt<int>` ⊢ `T ↦ int`).
`getCallInfo` cannot do this, seeing only the callee, so without that pairing the slot is the
gradual `Unknown` and comparisons against it are accepted unchecked. This case pins the
substituted result: `int`, so comparing it with a `bool` is reported. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Opt<T> { Som(value: T), Non() }
procedure readOpt(o: Opt<int>): bool {
  Opt..value!(o) == true
//^^^^^^^^^^^^^^^^^^^^^^ error: cannot compare 'int' with 'bool' using '=='
};
// current cortex-resolve: missing L4 error: cannot compare 'int' with 'bool' using '=='
#end

/-! The pairing needs the receiver's type to CARRY an instantiation, and a constructor call used
directly as the receiver does: a generic constructor reports its own instantiation
(`Som(5) : Opt<int>`, inferred from the argument) rather than the bare `.UserDefined Opt`. So this
is rejected with the SAME wording as the comparison through a declared `Opt<int>` binding above —
the two read alike, which is the point. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Opt<T> { Som(value: T), Non() }
procedure readCtorDirect(): bool {
  Opt..value!(Som(5)) == true
//^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: cannot compare 'int' with 'bool' using '=='
};
// current cortex-resolve: missing L4 error: cannot compare 'int' with 'bool' using '=='
#end

/-! A NON-generic datatype's destructor was already precise via `getCallInfo`, and a concrete
field of a generic one likewise — neither goes through the receiver pairing, so both keep the
ordinary call path. Pinned so the destructor branch's guard does not silently widen. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Pair<T> { MkPair(tag: int, item: T) }
procedure readTag(p: Pair<bool>): bool {
  Pair..tag!(p) == true
//^^^^^^^^^^^^^^^^^^^^^ error: cannot compare 'int' with 'bool' using '=='
};
// current cortex-resolve: missing L4 error: cannot compare 'int' with 'bool' using '=='
#end

/-! ### A type variable shared across parameters accepts a subtype argument

`update<K,V>(map: TotalMap K V, key: K, value: V)` binds `V` from both the map and the value.
`callSiteTypeSubst` reconciles the two bindings by keeping the more general one when they are
related by `isSubtype`, so storing a `Dog` in a `TotalMap int Animal` binds `V` to `Animal` and
resolves. `isConsistent` alone would relate the two only if they were the same type. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
procedure storeSubtypeValue() opaque {
  var m: TotalMap int Animal := mapConst(new Animal);
  var d: Dog := new Dog;
  m := update(m, 1, d);
  check 1 == 1
};
#end

/-! The same holds for a subtype KEY, where `K` is shared between the map and the key. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
procedure readSubtypeKey() opaque {
  var m: TotalMap Animal int := mapConst(1);
  var d: Dog := new Dog;
  var x: int := select(m, d);
  check x == x
};
#end

/-! Not specific to the map primitives: any signature repeating a type variable across
parameters accepts a subtype pairing the same way. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
procedure both<T>(a: T, b: T) opaque;
procedure passSubtypePair() opaque {
  var an: Animal := new Animal;
  var d: Dog := new Dog;
  both(an, d);
  check 1 == 1
};
#end

/-! The reconciliation is DIRECTIONAL: two SIBLING types are not joined to their common
ancestor, so this remains a conflict. Passing a `Dog` where a `Cat` is also expected is far
more often a mistake than an intent, and `isSubtype` holds in neither direction. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
composite Cat extends Animal { }
procedure both<T>(a: T, b: T) opaque;
procedure passSiblingPair() opaque {
  var d: Dog := new Dog;
  var c: Cat := new Cat;
  both(d, c)
//^^^^^^^^^^ error: cannot infer type argument 'T' of 'both': 'Dog' and 'Cat' disagree
};
// current cortex-resolve: missing L9 error: cannot infer type argument 'T' of 'both': 'Dog' and 'Cat' disagree
#end

/-! Reconciliation is ORDER-INDEPENDENT: binding the subtype first and meeting the supertype
second keeps the supertype just as the reverse order does. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
procedure both<T>(a: T, b: T) opaque;
procedure passSubtypeFirst() opaque {
  var an: Animal := new Animal;
  var d: Dog := new Dog;
  both(d, an);
  check 1 == 1
};
#end

/-! Which side wins is observable through the return type: `T` comes back as the SUPERTYPE, so a
`Dog`-typed binding is rejected. Pinned in both argument orders, since accepting the call says
only that the two were reconciled, not which binding survived. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
procedure pick<T>(a: T, b: T) returns (r: T) opaque;
procedure resultIsSupertypeSubtypeFirst() opaque {
  var an: Animal := new Animal;
  var d: Dog := new Dog;
  var bad: Dog := pick(d, an)
//                ^^^^^^^^^^^ error: expected 'Dog', got 'Animal'
};
// current cortex-resolve: missing L8 error: expected 'Dog', got 'Animal'
#end

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
procedure pick<T>(a: T, b: T) returns (r: T) opaque;
procedure resultIsSupertypeSupertypeFirst() opaque {
  var an: Animal := new Animal;
  var d: Dog := new Dog;
  var bad: Dog := pick(an, d)
//                ^^^^^^^^^^^ error: expected 'Dog', got 'Animal'
};
// current cortex-resolve: missing L8 error: expected 'Dog', got 'Animal'
#end

/-! ### Argument order does not decide the inferred type argument

`mk(<?>)` has type `Box<?>`, which cannot be written directly. So each call offers `Box<?>` and
`Box<int>`, and both orders must report the same inferred `Box<int>`.

The slot is a third instantiation on purpose: a `Box<int>` slot accepts either inferred type, so the
test would pass whichever one was chosen. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure mk<T>(v: T) returns (r: Box<T>) opaque;
procedure pick<T>(a: T, b: T) returns (r: T) opaque;
procedure gradualCandidateEitherOrder() opaque {
  var bi: Box<int> := new Box<int>;
  var y: Box<bool> := pick(mk(<?>), bi);
//                    ^^^^^^^^^^^^^^^^^ error: expected 'Box<bool>', got 'Box<int>'
  var z: Box<bool> := pick(bi, mk(<?>))
//                    ^^^^^^^^^^^^^^^^^ error: expected 'Box<bool>', got 'Box<int>'
};
// current cortex-resolve: missing L7 error: expected 'Box<bool>', got 'Box<int>'
// current cortex-resolve: missing L9 error: expected 'Box<bool>', got 'Box<int>'
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L7 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L6 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L6 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L9 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L9 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L6 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L3 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ### The same again, with no hole in sight

`new Box` supplies no type argument, so each call offers a bare `Box` and a `Box<int>`, and the
inferred type is `Box<int>` from either position. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure pick<T>(a: T, b: T) returns (r: T) opaque;
procedure bareNameLosesToInstantiation() opaque {
  var bi: Box<int> := new Box<int>;
  var w: Box<bool> := pick(new Box, bi);
//                    ^^^^^^^^^^^^^^^^^ error: expected 'Box<bool>', got 'Box<int>'
  var x: Box<bool> := pick(bi, new Box)
//                    ^^^^^^^^^^^^^^^^^ error: expected 'Box<bool>', got 'Box<int>'
};
// current cortex-resolve: missing L6 error: expected 'Box<bool>', got 'Box<int>'
// current cortex-resolve: missing L8 error: expected 'Box<bool>', got 'Box<int>'
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L5 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L5 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! A self-referential alias is rejected, but inference still has to cope with one. That the call
gets a diagnostic at all is the assertion here; its wording is incidental. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var v: T }
type A = Box<A>
//   ^ error: type 'A' is defined in terms of itself
procedure pick<T>(a: T, b: T) returns (r: T) opaque;
procedure selfReferentialAlias(a: A, b: A) opaque {
  var w: bool := pick(a, b)
//               ^^^^^^^^^^ error: expected 'bool', got 'Box<A>'
};
// current cortex-resolve: missing L3 error: type 'A' is defined in terms of itself
// current cortex-resolve: missing L7 error: expected 'bool', got 'Box<A>'
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 strata-bug: UserDefined type A could not be resolved to a composite or datatype
// current cortex-resolve: extra L6 strata-bug: UserDefined type A could not be resolved to a composite or datatype
#end

/-! ### A procedure-output tuple behaves the same way

`mk2(<?>)` comes back as `(int, ?)` and `two()` as `(int, int)`, so the concrete tuple is the
inferred type whichever argument supplies it. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure mk2<T>(v: T) returns (a: int, b: T) opaque;
procedure two() returns (a: int, b: int) opaque;
procedure pick<T>(a: T, b: T) returns (r: T) opaque;
procedure tupleArgument() opaque {
  var y: bool := pick(mk2(<?>), two())
//               ^^^^^^^^^^^^^^^^^^^^^ error: expected 'bool', got '(int, int)'
};
// current cortex-resolve: missing L6 error: expected 'bool', got '(int, int)'
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
// current cortex-resolve: extra L6 error: holes should have been eliminated before translation
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
// current cortex-resolve: extra L6 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L6 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L6 strata-bug: MultiValuedExpr type encountered during Core translation
// current cortex-resolve: extra L6 strata-bug: MultiValuedExpr type encountered during Core translation
#end

/-! ### An alias counts as the type it names, and keeps its own spelling

`BI` and `Box<Box<?>>` are compared through the alias, so `BI` is the more precise of the two; the
inferred type is reported as `BI` rather than expanded. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var v: T }
type BI = Box<int>
procedure mk<T>(v: T) returns (r: Box<T>) opaque;
procedure pickB<T>(a: Box<T>, b: Box<T>) returns (r: T) opaque;
procedure aliasKeepsItsSpelling() opaque {
  var bbi: Box<BI> := new Box<BI>;
  var z: bool := pickB(bbi, mk(mk(<?>)))
//               ^^^^^^^^^^^^^^^^^^^^^^^ error: expected 'bool', got 'BI'
};
// current cortex-resolve: missing L8 error: expected 'bool', got 'BI'
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L7 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L8 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L8 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L4 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L7 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L4 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ### Equally precise arguments complete each other

`TotalMap int ?` and `TotalMap ? int` are each more precise in one component. The second argument
is handed the first's instantiation as its slot, which a map's type arguments must equal, so its
hole takes the missing component: `TotalMap int int`, in either order. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure mkMap<K,V>(k: K, v: V) returns (m: TotalMap K V) opaque;
procedure pick<T>(a: T, b: T) returns (r: T) opaque;
procedure equallyPrecise() opaque {
  var y: bool := pick(mkMap(1, <?>), mkMap(<?>, 1));
//               ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: expected 'bool', got 'TotalMap int int'
  var z: bool := pick(mkMap(<?>, 1), mkMap(1, <?>))
//               ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: expected 'bool', got 'TotalMap int int'
};
// current cortex-resolve: missing L5 error: expected 'bool', got 'TotalMap int int'
// current cortex-resolve: missing L7 error: expected 'bool', got 'TotalMap int int'
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L7 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L7 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L7 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L7 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L2 strata-bug: cannot translate Unknown type to Core
#end

/-! ### The caller's own type variable is one fixed type

Inside `w<U>`, `U` is not a wildcard: it disagrees with `int`, and with a different type variable
of the same caller. A callee's parameter spelled `U` is still the callee's to instantiate. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure both3<T>(a: T, b: T, c: T) opaque;
procedure idp<U>(x: U) returns (r: U) opaque;
procedure againstAConcreteType<U>(u: U) opaque {
  both3(u, 1, true)
//^^^^^^^^^^^^^^^^^ error: cannot infer type argument 'T' of 'both3': 'U' and 'int' disagree
};
procedure againstAnotherTypeVariable<U, V>(u: U, v: V) opaque {
  both3(u, u, v)
//^^^^^^^^^^^^^^ error: cannot infer type argument 'T' of 'both3': 'U' and 'V' disagree
};
procedure againstItself<U>(u: U, w: U) opaque {
  both3(u, w, u);
  var i: int := idp(1);
  var j: U := idp(u)
};
// current cortex-resolve: missing L5 error: cannot infer type argument 'T' of 'both3': 'U' and 'int' disagree
// current cortex-resolve: missing L9 error: cannot infer type argument 'T' of 'both3': 'U' and 'V' disagree
#end

/-! A consequence for `==`, whose operands share one `T` via `$eq<T>(x: T, y: T)`: comparing
values of related composite types resolves. Reference equality between a subtype and its
supertype is meaningful, so this is the intended reading; unrelated types (`1 == true`,
`int` vs `string` above) still conflict because neither is a subtype of the other. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
procedure compareRelated() opaque {
  var an: Animal := new Animal;
  var d: Dog := new Dog;
  check an == d
};
#end

/-! ### Over-arity is reported for a generic callee too

The generic-callee branch pairs arguments with parameters by `zip`, which ignores a surplus
argument, so the arity check runs explicitly — with the same wording and at the same call
source as the non-generic path. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure idp<T>(x: T) returns (y: T) opaque;
procedure callOverArity() opaque {
  var a: int := idp(1, 2);
//              ^^^^^^^^^ error: call to 'idp' expects 1 argument(s) but 2 were provided
  check a == a
};
// current cortex-resolve: missing L4 error: call to 'idp' expects 1 argument(s) but 2 were provided
#end

/-! ### A generic callee's mismatched argument is reported where it is passed, and alone

Not where its type is declared, which for `flag` is the parameter list, and not together with
`wrap`'s `T`, which the argument would have bound, as undetermined. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var v: T }
procedure keep<T>(x: T, xs: Set<T>) opaque;
procedure wrap<T>(x: Box<T>) opaque;
procedure mismatchedGenericArguments(flag: bool) opaque {
  keep(1, flag);
//        ^^^^ error: cannot pass 'bool' as the 'Set<int>' parameter of 'keep'
  wrap(5);
//     ^ error: cannot pass 'int' as the 'Box<T>' parameter of 'wrap'
  check 1 == 1
};
// current cortex-resolve: missing L6 error: cannot pass 'bool' as the 'Set<int>' parameter of 'keep'
// current cortex-resolve: missing L8 error: cannot pass 'int' as the 'Box<T>' parameter of 'wrap'
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

/-! ### A generic callee's parameter without type variables checks its argument

As a non-generic callee's does: the `if` joins its branches at the `Animal` the parameter
declares, and `2` is reported in the same words. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { }
composite Cat extends Animal { }
procedure tagged<T>(x: T, a: Animal) opaque;
procedure checkedGenericArguments(c: bool, d: Dog, k: Cat) opaque {
  tagged(1, if c then d else k);
  tagged(1, 2);
//          ^ error: expected 'Animal', got 'int'
  check 1 == 1
};
// current cortex-resolve: missing L8 error: expected 'Animal', got 'int'
// current cortex-resolve: extra L1 error: procedure checkedGenericArguments: expression 2 has type int, expected $AnyComposite: Impossible to unify $AnyComposite with int.
#end

/-! ### A nested call is solved by a later argument too

From the result of a later call, `getS()`, and, inside an `if` or a block, from a later argument,
`s`, when the call is solved. A declared result in the callee's type parameters says nothing, also
where they are the caller's own: `rec(true)` is a `Set<bool>`, so `setEmpty()` beside it is one
too, not a `Set<T>` of the caller's. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure same2<U>(x: U, y: U) opaque;
procedure getS() returns (r: Set<int>) opaque;
procedure laterArguments(c: bool, s: Set<int>) opaque {
  same2(setEmpty(), getS());
  same2(if c then setEmpty() else s, s);
  same2({ var n: int := 1; setEmpty() }, s);
  check 1 == 1
};
procedure rec<T>(x: T) returns (r: Set<T>) opaque {
  same2(setEmpty(), rec(true));
  r := setEmpty()
};
#end

/-! ## Multi-output procedures -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi(x: int) returns (a: int, b: int) opaque;
procedure test() opaque {
  check multi(1) == 1
//      ^^^^^^^^ error: multi-output call cannot be used as a value here
};
// current cortex-resolve: missing L4 error: multi-output call cannot be used as a value here
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
#end

/-! A multi-output call in operator-operand (value) position is rejected with a
position-oriented diagnostic, even when both operands have the *same*
`MultiValuedExpr` shape (so `isConsistent` would otherwise accept them). Without
this guard `multi(1) == multi(2)` passes resolution and crashes a later pass as
a `StrataBug`, since `MultiValuedExpr` has no Core lowering. The guard fires per
offending operand (here both), short-circuiting the per-family equality check. -/
#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi(x: int) returns (a: int, b: int) opaque;
procedure test() opaque {
  check multi(1) == multi(2)
//      ^^^^^^^^ error: multi-output call cannot be used as a value here
//                  ^^^^^^^^ error: multi-output call cannot be used as a value here
};
// current cortex-resolve: missing L4 error: multi-output call cannot be used as a value here
// current cortex-resolve: missing L4 error: multi-output call cannot be used as a value here
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
// current cortex-resolve: extra L4 strata-bug: MultiValuedExpr type encountered during Core translation
// current cortex-resolve: extra L4 strata-bug: MultiValuedExpr type encountered during Core translation
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi() returns (a: int, b: int) opaque;
procedure test() opaque {
  var x: int := multi()
//              ^^^^^^^ error: expected 'int', got '(int, int)'
};
// current cortex-resolve: missing L4 error: expected 'int', got '(int, int)'
#end

/-! ## UserDefined cross-type assignment

Assignments between unrelated composites are rejected: `isSubtype` walks
`extending` chains, so two composites with no common ancestor are not
subtypes of each other. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Dog { }
composite Cat { }
procedure test() opaque {
  var x: Dog := new Cat
//              ^^^^^^^ error: expected 'Dog', got 'Cat'
};
// current cortex-resolve: missing L5 error: expected 'Dog', got 'Cat'
#end

/-! ## Field type is read from the field, not a shadowing local

A field reference (`c#flag`) carries the field's `uniqueId`, but its bare
name can collide with a same-named local. `getVarType` must read the field's
declared type (`bool`) — not the shadowing local's type (`int`) — so the
assignment of an `int` to a `bool` field is still rejected. (Regression guard
for the scope-first lookup that previously returned the local's type and
silently dropped the mismatch.) -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var flag: bool
}
procedure test() opaque {
  var c: C := new C;
  var flag: int := 0;
  c#flag := flag
//          ^^^^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L8 error: expected 'bool', got 'int'
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'test'
#end

/-! ## `if`/`block` in synth-only operand position

An `if`/`then`/`else` (or non-empty block) used where operands are
synthesized — e.g. as an operand of `==`/`<`/`++` — now has a synth rule
(`Synth.ifThenElse` / `Synth.block`). Previously it hit the synth wildcard
and emitted a spurious "type cannot be synthesized" error. With both
branches consistent, the `if` synthesizes the branch type and resolves
cleanly (no diagnostics). -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(c: bool): bool {
  (if c then 1 else 2) == 3
};
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(): bool {
  { 1 } == 1
};
#end

/-! ## `if` with incompatible branch types (synth position)

When an `if` is synthesized and its two branches have mutually
inconsistent types, `Synth.ifThenElse` reports the mismatch at the `if`
and synthesizes `Unknown` to suppress cascading errors. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(c: bool): bool {
  (if c then 1 else true) == 3
// ^^^^^^^^^^^^^^^^^^^^^ error: 'if' branches have incompatible types 'int' and 'bool'
};
// current cortex-resolve: missing L3 error: 'if' branches have incompatible types 'int' and 'bool'
#end

/-! ## `if` in operand position synthesizes a *symmetric* branch join

`Synth.ifThenElse` returns the symmetric join of the two consistent branch
types as the representative type (`(join ctx thenTy elseTy).getD thenTy`),
not just the then-branch type. So a hole branch (`<?>`, type `Unknown`)
promotes to the other branch's concrete type regardless of branch order:
both `(if c then <?> else "x")` and `(if c then "x" else <?>)` synthesize
`string`. As the operand of a numeric `<`, both orders therefore report the
*same* "expected a numeric type, got 'string'" diagnostic at the *same*
span — locking in symmetry. (Before the join, the then-first order returned
`Unknown` and was silently accepted, while only the else-first order
errored.) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(c: bool): bool {
  (if c then <?> else "x") < 1
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: no overload of '$lt' matches the argument types
};
// current cortex-resolve: missing L3 error: no overload of '$lt' matches the argument types
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(c: bool): bool {
  (if c then "x" else <?>) < 1
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: no overload of '$lt' matches the argument types
};
// current cortex-resolve: missing L3 error: no overload of '$lt' matches the argument types
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ## `if` branch join recovers precision from a hole

When one branch is a hole (`Unknown`) and the other is a concrete numeric
type, the join recovers the concrete type (`Unknown ⊔ int = int`) rather
than collapsing to `Unknown`. So `if c then <?> else 5` synthesizes a usable
`int` and resolves cleanly where an `int` is expected — no diagnostics. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure bar(c: bool): int {
  if c then <?> else 5
};
#end

/-! ## Void procedure call in value position

A call to a `void` procedure (no `returns` clause) used where a value is
expected now synthesizes `TVoid` rather than the internal-only empty
`MultiValuedExpr []`. The diagnostic therefore reports the type as `'void'`
instead of the placeholder `'()'` that an empty tuple rendered as. (Regression
guard for `getCallInfo` mapping an empty output list to `TVoid`.) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure act() opaque;
procedure test() opaque {
  check act() == 1
//      ^^^^^^^^^^ error: cannot compare 'void' with 'int' using '=='
};
// current cortex-resolve: missing L4 error: cannot compare 'void' with 'int' using '=='
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
#end

/-! ## Bitvectors are numeric

Bitvector operands (`bv n`) participate in arithmetic and comparison
operators just like the other numeric primitives. `isNumeric` therefore
accepts `TBv`, so a comparison of two bitvector parameters resolves
cleanly with no diagnostics. (Regression guard for `isNumeric` previously
rejecting `TBv` and emitting a spurious "expected a numeric type" error.) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure cmp(x: bv 32, y: bv 32): bool {
  x < y
};
#end

/-! ## Over-arity calls are rejected

A call that supplies more arguments than the callee declares is rejected with
an arity diagnostic. The check fires only when the callee genuinely resolves to
a procedure with a known parameter count (`procArity`). Under-arity (too few
arguments) is deliberately not flagged. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(x: int): int { x };
procedure bar(): int {
  foo(1, 2)
//^^^^^^^^^ error: call to 'foo' expects 1 argument(s) but 2 were provided
};
// current cortex-resolve: missing L4 error: call to 'foo' expects 1 argument(s) but 2 were provided
#end

/-! ## A too-many-args call to an *unresolved* name does not double-report

Calling a name that does not resolve to any definition with surplus arguments
reports only the name-resolution error — not a spurious arity error on top.
`procArity` returns `none` for an unresolved name (its empty `paramTypes` is an
artifact of the name not being found, not a zero-arity procedure), so the
over-arity check is skipped. (Regression guard for the no-duplicate-diagnostic
behavior.) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure bar(): int {
  nope(1, 2)
//^^^^^^^^^^ error: 'nope' is not defined
};
// current cortex-resolve: missing L3 error: 'nope' is not defined
#end

/-! ## An unresolved declared type collapses to `Unknown` (no cascade)

A variable declared with an undefined type name reports only the single
"is not defined" name-resolution error. `resolveHighType` collapses the
dangling `UserDefined` to `Unknown` once its name fails to resolve, so the
variable's later uses are not type-checked against a phantom type and no
cascade of follow-on mismatches (`0` vs the bad type, `x` vs `int`) is emitted.
(Regression guard: before the collapse-to-`Unknown` fix this program produced
three diagnostics — the name-resolution error plus the `0`-vs-`UndefinedType`
initializer mismatch and the `x`-vs-`int` use mismatch; it must now produce
exactly one.) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure useUndef() opaque {
  var x: UndefinedType := 0;
//       ^^^^^^^^^^^^^ error: 'UndefinedType' is not defined
  var y: int := x + 2
};
// current cortex-resolve: missing L3 error: 'UndefinedType' is not defined
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ## Compound assignment on an unresolved-type target does not cascade

A `+=` (or any compound op) on a target whose type collapsed to `Unknown` reports
only the single "is not defined" error — `compoundAssignAccepts` treats `Unknown`
as acceptable, so no spurious "operator only supported on ..." message stacks on
top (matching how `x++` behaves via `checkIncrDecrTargetType`). -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure compoundOnUndef() opaque {
  var x: UndefinedType := 0;
//       ^^^^^^^^^^^^^ error: 'UndefinedType' is not defined
  x += 1
};
// current cortex-resolve: missing L3 error: 'UndefinedType' is not defined
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ## TVoid is consistent with any type (TVoid is a supertype)

A nested `if` without an `else` synthesizes `TVoid`. When such an `if` appears
as one branch of an outer `if-else` whose other branch synthesizes a concrete
type (e.g. `int`), the two branches must be consistent. Since `TVoid` means
"I don't care about the value", any type can fill a void position — `TVoid` is
a supertype of everything in the consistency relation.

Regression test for the JVerify switch desugaring bug: a non-exhaustive
statement-form switch desugars to nested `IfThenElse` where the innermost has
no else branch (none → TVoid). The outer cascade's else sees `TVoid` from the
inner if and `int` from other branches, which must be consistent. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure switchStmtNonExhaustive(i: int) opaque {
  var num: int := -1;
  // Desugared non-exhaustive switch: innermost if has no else
  if i == 0 then
    num := 10
  else
    if i == 1 then
      num := 20
    else
      if i == 3 then
        num := 30;
  check num == 10 || num == 20 || num == 30 || num == -1
};
#end

/-! ## Multi-output procedure calls in transparent bodies and contracts

A Core *function* has exactly one output, so a multi-output procedure — one
declaring ≥ 2 outputs — is lowered to an `$asFunction` twin
yielding a datatype that packages all of its outputs. A call that binds one target
per output is rewritten to project them back out, so it is supported; any *other*
multi-output call is rejected at resolution. -/

-- A procedure declaring two outputs, called from a transparent procedure body while
-- binding one target per output: the supported shape.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi() returns (a: int, b: int) opaque;
procedure callsMultiFromTransparent(): int {
  assign var x: int, var y: int := multi();
  x
};
#end

-- The same call in a `requires` contract expression: accepted, on the same terms.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi() returns (a: int, b: int) opaque;
procedure callsMultiFromContract()
  requires { assign var x: int, var y: int := multi(); x == y }
  opaque
{
};
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support assignments to multiple targets are not YET supported in transparent bodies or contracts
#end

-- Same procedure called from an `ensures` (postcondition) contract expression.
-- Postconditions are a distinct branch of `contractExprs` (collected from the opaque
-- body's `posts`), separate from the precondition path above.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi() returns (a: int, b: int) opaque;
procedure callsMultiFromPostcondition()
  opaque
  ensures { assign var x: int, var y: int := multi(); x == y }
{
};
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support assignments to multiple targets are not YET supported in transparent bodies or contracts
#end

-- A heap writer is a global writer, since the heap is a global, so calling one from a
-- contract is rejected like any other global writer.
#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var value: int
}
procedure bumpAndGet(c: C) returns (r: int)
  opaque
  modifies c
{
  c#value := c#value + 1;
  c#value
};
procedure callsHeapWriterFromContract(c: C)
  requires { var r: int := bumpAndGet(c); r > 0 }
//                         ^^^^^^^^^^ error: calls to global-writing procedure 'bumpAndGet' are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions
  opaque
{
};
// current cortex-resolve: missing L13 error: calls to global-writing procedure 'bumpAndGet' are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions
// current cortex-resolve: extra L13 not-yet-implemented: Cortex does not support a call of procedure 'bumpAndGet' in a contract has no pure form: its body is not a single returned expression
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'bumpAndGet'
#end

-- Negative: a single-output procedure called from a transparent body is fine.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure single(x: int) returns (r: int) opaque;
procedure callsSingleFromTransparent(): int {
  var r: int := single(1);
  r
};
#end

-- Negative: a multi-output call from an ordinary opaque implementation is
-- allowed (opaque bodies are verified as procedures, not lowered to functions).
#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi() returns (a: int, b: int) opaque;
procedure callsMultiFromOpaque() opaque {
  assign var x: int, var y: int := multi();
  check x == x
};
#end

-- A *void* heap writer is a global writer too, so it is rejected from a contract like
-- one with an output.
#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var value: int
}
procedure bump(c: C)
  opaque
  modifies c
{
  c#value := c#value + 1
};
procedure callsVoidHeapWriterFromContract(c: C)
  requires { bump(c); true }
//           ^^^^ error: calls to global-writing procedure 'bump' are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions
  opaque
{
};
// current cortex-resolve: missing L12 error: calls to global-writing procedure 'bump' are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'bump'
#end

-- The same rule covers every position where a global writer is rejected, a loop
-- condition among them.
#eval testLaurelResolution <|
#strata
program Laurel;
composite C {
  var value: int
}
procedure bump(c: C) returns (r: int)
  opaque
  modifies c
{
  c#value := c#value + 1;
  r := c#value
};
procedure heapWriterInLoopCondition(c: C)
  opaque
  modifies c
{
  while (bump(c) < 5) invariant true { }
//       ^^^^ error: calls to global-writing procedure 'bump' are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions
};
// current cortex-resolve: missing L16 error: calls to global-writing procedure 'bump' are not yet supported in contracts, loop conditions, loop annotations, quantifiers, or old expressions
// current cortex-resolve: extra L12 not-yet-implemented: Cortex does not support the frame of procedure 'heapWriterInLoopCondition'
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support the frame of procedure 'bump'
#end

-- A multi-output *instance* method called via `self#...` from a transparent
-- instance body, binding one target per output: supported, and exercising the
-- instance `.Call` arm of `destructuredCallSources` and the container-scoped
-- `refToDef` lookup — a static-call test can't reach either.
#eval testLaurelResolution <|
#strata
program Laurel;
composite D {
  var value: int
  procedure pair(self: D) returns (a: int, b: int) {
    a := 1;
    b := 2
  };
  procedure callsPair(self: D): int {
    assign var x: int, var y: int := self#pair();
    x
  };
}
#end

-- Cross-composite collision — false positive guard. `A.foo` is multi-output and
-- `B.foo` is single-output; the transparent call `self#foo()` in `B` must
-- resolve to *B's* `foo` (single-output) and NOT be flagged. A name-text keying
-- would resolve to whichever `foo` won the insertion race and could reject this
-- legitimate call. Declaration order A-before-B is the arrangement most likely
-- to trigger a false positive under a name-text keying scheme.
#eval testLaurelResolution <|
#strata
program Laurel;
composite A {
  var w: int
  procedure foo(self: A) returns (a: int, b: int) opaque;
}
composite B {
  var v: int
  procedure foo(self: B) returns (r: int) opaque;
  procedure callerB(self: B): int {
    var r: int := self#foo();
    r
  };
}
#end

-- Cross-composite collision — false negative guard. Mirror of the above with
-- the roles swapped: `A.foo` is multi-output and is genuinely called from A's
-- own transparent body, so the diagnostic MUST fire. `B.foo` (single-output,
-- declared after) must not mask it. A name-text keying with B winning the race
-- would silently accept this call. The call binds a single target, which is the
-- shape that stays rejected (see `callsPair` for the rewritten one).
#eval testLaurelResolution <|
#strata
program Laurel;
composite A {
  var w: int
  procedure foo(self: A) returns (a: int, b: int) opaque;
  procedure callerA(self: A): int {
    var x: int := self#foo();
//                ^^^^^^^^^^ error: expected 'int', got '(int, int)'
//                ^^^^^^^^^^ error: calling multi-output procedure 'foo' is not supported from a transparent procedure or contract: such a call must assign one target per output
    x
  };
}
composite B {
  var v: int
  procedure foo(self: B) returns (r: int) opaque;
}
// current cortex-resolve: missing L6 error: expected 'int', got '(int, int)'
// current cortex-resolve: missing L6 error: calling multi-output procedure 'foo' is not supported from a transparent procedure or contract: such a call must assign one target per output
#end

-- Cross-composite collision on the *heap-writer* set. `A.foo` is a heap writer;
-- `B.foo` is pure with one output. The transparent call `self#foo()` in `B` resolves to
-- B's pure `foo` and must not be flagged: keying the heap-writer set by
-- `uniqueId` keeps A's write effect from contaminating B's same-named method.
#eval testLaurelResolution <|
#strata
program Laurel;
composite A {
  var w: int
  procedure foo(self: A) returns (r: int)
    opaque
    modifies self
  {
    self#w := self#w + 1;
    self#w
  };
}
composite B {
  var v: int
  procedure foo(self: B) returns (r: int) opaque;
  procedure callerB(self: B): int {
    var r: int := self#foo();
    r
  };
}
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support the frame of procedure 'foo'
#end

/-! ## Datatype constructor argument type checks

A datatype constructor call is type-checked against its declared field types at
resolution time (rather than deferred to Core): an argument whose type is
inconsistent with a *concrete* declared field type is rejected here. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Box {
  Wrap(value: int)
}
procedure foo() opaque {
  var b: Box := Wrap(true)
//                   ^^^^ error: expected 'int', got 'bool'
};
// current cortex-resolve: missing L6 error: expected 'int', got 'bool'
// current cortex-resolve: extra L1 error: procedure foo: Impossible to unify (arrow int Box) with (arrow bool $__ty#). First mismatch: int with bool.
#end

/-! The success side of the same dispatch: a concrete declared field type accepts
an argument of that type. Pinned separately from the error case because the two
share one code path — the polymorphic-slot test — and a change that widened that
test too far would silently stop checking concrete slots without failing the
negative above. -/
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Box {
  Wrap(value: int)
}
procedure fooOk() opaque {
  var b: Box := Wrap(5)
};
#end

/-! A field whose declared type is one of the datatype's own type parameters is a
polymorphic (erased) slot: it accepts an argument of any type, so a generic
constructor call resolves cleanly regardless of the argument's concrete type —
there is nothing to check against the type variable at the call site. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
procedure foo() opaque {
  var a: Option<int> := Some(42);
  var b: Option<bool> := Some(true)
};
#end

/-! A constructor may mix polymorphic and concrete slots, and the two are decided
per *field*, not per datatype: `value: T` is erased (any argument is accepted)
while `count: int` is still checked. So the same call can pass on one argument and
be rejected on the next. -/

-- The concrete slot rejects a bad argument even though the constructor also has a
-- polymorphic one.
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Box2<T> {
  Wrap(value: T, count: int)
}
procedure mixedSlotsBad() opaque {
  var b: Box2<int> := Wrap(42, "oops")
//                             ^^^^^^ error: expected 'int', got 'string'
};
// current cortex-resolve: missing L6 error: expected 'int', got 'string'
// current cortex-resolve: extra L1 error: procedure mixedSlotsBad: Impossible to unify (arrow int (Box2 int)) with (arrow string $__ty#). First mismatch: int with string.
#end

-- The polymorphic slot is not checked against the DECLARED field type (an erased `T` accepts any
-- argument), but the argument DETERMINES the instantiation: `Wrap(true, 7)` is a `Box2<bool>`,
-- which the `Box2<int>` binding rejects. The concrete `count` slot is checked directly.
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Box2<T> {
  Wrap(value: T, count: int)
}
procedure mixedSlotsOk() opaque {
  var b: Box2<int> := Wrap(true, 7)
//                    ^^^^^^^^^^^^^ error: expected 'Box2<int>', got 'Box2<bool>'
};
// current cortex-resolve: missing L6 error: expected 'Box2<int>', got 'Box2<bool>'
// current cortex-resolve: extra L1 error: procedure mixedSlotsOk: expression Wrap(true, 7) has type (Box2 bool), expected (Box2 int): Impossible to unify (Box2 bool) with (Box2 int). First mismatch: bool with int.
#end

/-! ## Optional type annotations (type hints)

The binding annotation is optional. `var x := e` (no annotation) recovers the
type by *synthesizing* the initializer and adopting its type for the binding
(rule **Decl-Synth**); `var x` (neither annotation nor initializer) has no type
to read off, so it binds `x : Unknown` and reports a diagnostic. -/

/-! ### Decl-Synth: `var x := e` infers `x`'s type from the initializer.

`x` is inferred `int` from `42`; using it where `bool` is expected reports a
mismatch with `got 'int'` — proving the recovered type is the precise `int`,
not the gradual `Unknown` (which would silently absorb the `assert`). -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferFromInit() opaque {
  var x := 42;
  check x
//      ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L4 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure inferFromInit: expression x has type int, expected bool: Impossible to unify int with bool.
#end

/-! ### Decl-Synth: a consistent later use produces no diagnostics.

`x` is inferred `int` and returned where `int` is expected, so the program is
accepted with no errors. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferConsistent(): int {
  var x := 42;
  return x
};
#end

/-! ### Decl-Synth: the inferred type flows through a checked position.

`x` is inferred `bool`; returning it where the procedure's declared output
`int` is expected fails — the inferred type participates in subsumption like
any annotated one. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferThenReturn(): int {
  var x := true;
  return x
//       ^ error: expected 'int', got 'bool'
};
// current cortex-resolve: missing L4 error: expected 'int', got 'bool'
// current cortex-resolve: extra L1 error: function inferThenReturn$asFunction: expression true has type bool, expected int: Impossible to unify bool with int.
#end

/-! ### `var x` with neither annotation nor initializer binds `Unknown` + diagnoses.

There is nothing to read a type from, so the declaration is diagnosed and `x`
is bound at the gradual `Unknown`. The single diagnostic is the inference
failure; the later `assert x` is *not* re-reported (Unknown is consistent with
`bool`), confirming the binding suppresses cascades. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure noAnnotationNoInit() opaque {
  var x;
//^^^^^ error: cannot infer a type for 'x'
  check x
};
// current cortex-resolve: missing L3 error: cannot infer a type for 'x'
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ### Decl-Synth works with a synthesizing `if` initializer.

`if c then 1 else 2` synthesizes `int` (its branches are mutually consistent),
so `var x := if …` infers `x : int`; the later `assert x` then reports the
int/bool mismatch. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferFromIf(c: bool) opaque {
  var x := if c then 1 else 2;
  check x
//      ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L4 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure inferFromIf: expression x has type int, expected bool: Impossible to unify int with bool.
#end

/-! ### A `var x := e` with an unresolved initializer does not cascade.

The initializer fails name resolution (one diagnostic); `x` is inferred
`Unknown` from the failed synthesis, so the later `assert x` is not
re-reported. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferFromUndef() opaque {
  var x := nope;
//         ^^^^ error: 'nope' is not defined
  check x
};
// current cortex-resolve: missing L3 error: 'nope' is not defined
// current cortex-resolve: extra L1 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ### The inferred type is enforced on later reassignment.

`x` is inferred `int` from `1`; a later `x := "hello"` is rejected exactly as
if `x` had been annotated `int` — inference fixes the binding's type once and
for all, it does not leave the variable gradually retypable. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferThenReassign() opaque {
  var x := 1;
  x := "hello";
//     ^^^^^^^ error: expected 'int', got 'string'
  check x
//      ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L4 error: expected 'int', got 'string'
// current cortex-resolve: missing L6 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure inferThenReassign: expression "hello" has type string, expected int: Impossible to unify string with int.
#end

/-! ### A void initializer is rejected: there is no value to bind.

A call to a procedure with no outputs synthesizes `TVoid` (the n = 0 case of
Static-Call). Decl-Synth requires the initializer to synthesize a *value*
type (`declInferValueType`), so `var x := doNothing()` is diagnosed at the
initializer rather than silently binding `x : void`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure doNothing() opaque { };
procedure inferFromVoidCall() opaque {
  var x := doNothing()
//         ^^^^^^^^^^^ error: cannot infer a type for 'x': the initializer yields no value (type 'void')
};
// current cortex-resolve: missing L4 error: cannot infer a type for 'x': the initializer yields no value (type 'void')
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
#end

/-! ### …and the rejected binding falls back to `Unknown`, not `void`.

After the void-initializer diagnostic, `x` is bound at the gradual `Unknown`,
so the later `assert x` does not cascade a second error. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure doNothing() opaque { };
procedure voidBindingSuppressesCascade() opaque {
  var x := doNothing();
//         ^^^^^^^^^^^ error: cannot infer a type for 'x': the initializer yields no value (type 'void')
  check x
};
// current cortex-resolve: missing L4 error: cannot infer a type for 'x': the initializer yields no value (type 'void')
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
#end

/-! ### A multi-output call as initializer is rejected.

A call to a procedure with two outputs synthesizes `MultiValuedExpr [int, int]`
(Static-Call-Multi) — an internal pseudo-type a single variable cannot hold
(the surface syntax for unpacking is `assign var a, var b := twoOut()`).
Decl-Synth rejects it with the same position-oriented diagnostic operators
use for multi-output operands, and binds `x : Unknown` so the later use does
not cascade. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure twoOut() returns (a: int, b: int)
  opaque;
procedure inferFromMultiOut() opaque {
  var x := twoOut();
//         ^^^^^^^^ error: multi-output call cannot be used as a value here
  check x
};
// current cortex-resolve: missing L5 error: multi-output call cannot be used as a value here
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
#end

/-! ### A `while` initializer is rejected the same way.

Statement-shaped constructs (`while`, `if` without `else`, …) synthesize
`TVoid`, so `var x := while …` hits the same no-value guard as the void
call — rather than binding `x : void` silently. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferFromWhile(c: bool) opaque {
  var x := while (c) { };
//         ^^^^^^^^^^^^^ error: cannot infer a type for 'x': the initializer yields no value (type 'void')
  check x
};
// current cortex-resolve: missing L3 error: cannot infer a type for 'x': the initializer yields no value (type 'void')
// current cortex-resolve: extra L3 error: loops are not supported in transparent bodies or contracts
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support this construct in expression position
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ### …and so is an `if` without an `else`.

An else-less `if` is statement-shaped (there is no value on the false path),
so it synthesizes `TVoid` and `var x := if c then 1` hits the same no-value
guard as `while` and void calls. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferFromIf() opaque {
  var c: bool := true;
  var x := if c then 1;
//         ^^^^^^^^^^^ error: cannot infer a type for 'x': the initializer yields no value (type 'void')
  check x
};
// current cortex-resolve: missing L4 error: cannot infer a type for 'x': the initializer yields no value (type 'void')
// current cortex-resolve: extra L4 not-yet-implemented: if-then without else expression
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
#end

/-! ### Void expressions cannot be compared with `==` either.

`isConsistent` relates `TVoid ~ TVoid` (it is plain constructor equality), but
comparing two void expressions is meaningless — there are no values to
compare. Op-Eq now rejects a void operand even when both sides agree. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure doNothing() opaque { };
procedure compareVoid() opaque {
  check doNothing() == doNothing()
//      ^^^^^^^^^^^^^^^^^^^^^^^^^^ error: cannot compare 'void' with 'void' using '=='
};
// current cortex-resolve: missing L4 error: cannot compare 'void' with 'void' using '=='
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
#end

/-! ### `var x := x`: the initializer is resolved before the binding exists.

Decl-Synth synthesizes the initializer *before* introducing the binding, so a
self-referential `var x := x` with no outer `x` reports only "'x' is not
defined"; `x` is then bound `Unknown` from the failed synthesis, and the later
`assert x` does not cascade. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure selfRefNoOuter() opaque {
  var x := x;
//         ^ error: 'x' is not defined
  check x
};
// current cortex-resolve: missing L3 error: 'x' is not defined
// current cortex-resolve: extra L1 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ### …and with an outer `x` in scope, the initializer reads the *outer* one.

Same order-of-events, other outcome: in a nested block, the initializer of
`var x := x` resolves in the enclosing scope (the new `x` is not yet defined),
so the inner `x` is inferred `int` from the outer binding — proved by the inner
`assert x` reporting `got 'int'`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure selfRefOuterShadow() opaque {
  var x := 1;
  {
    var x := x;
    check x
//        ^ error: expected 'bool', got 'int'
  }
};
// current cortex-resolve: missing L6 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure selfRefOuterShadow: expression x$# has type int, expected bool: Impossible to unify int with bool.
#end

/-! ### The same, with an *annotated* declaration.

`Synth.assign`/`Check.assign` resolve an annotated declaration's value while the
declared name is still out of scope, exactly as `Synth.declInfer` does for the
unannotated form, so the inner `x : int := x` reads the *outer* `x` rather than its
own fresh binding. The two paths are symmetric.

That symmetry is required rather than cosmetic: it is what keeps resolution
idempotent. `declInfer` rewrites `var x := e` into the annotated form, so re-resolving
an already-resolved declaration must still bind its initializer in the enclosing
scope — as it does here — for two consecutive `needsResolves` passes to agree. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure annotatedSelfRefOuterShadow() opaque {
  var x := 1;
  {
    var x: int := x;
    check x
//        ^ error: expected 'bool', got 'int'
  }
};
// current cortex-resolve: missing L6 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure annotatedSelfRefOuterShadow: expression x$# has type int, expected bool: Impossible to unify int with bool.
#end

/-! ### Inference chains: from a parameter, and from another inferred variable.

The initializer can be any synthesizing expression, including a parameter
reference or a previously *inferred* variable: `x` is inferred `int` from the
parameter `p`, `y` is inferred `int` from `x`, and the mismatch surfaces only
at the final use. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferChained(p: int) opaque {
  var x := p;
  var y := x;
  check y
//      ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L5 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure inferChained: expression y has type int, expected bool: Impossible to unify int with bool.
#end

/-! ### Decl-Synth infers from string and decimal literals too.

Same rule, other literal shapes: `"hi"` synthesizes `string` and `1.5`
synthesizes `real`; each later `bool` use names the precise inferred type. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferOtherLiterals() opaque {
  var s := "hi";
  var d := 1.5;
  check s;
//      ^ error: expected 'bool', got 'string'
  check d
//      ^ error: expected 'bool', got 'real'
};
// current cortex-resolve: missing L5 error: expected 'bool', got 'string'
// current cortex-resolve: missing L7 error: expected 'bool', got 'real'
// current cortex-resolve: extra L1 error: procedure inferOtherLiterals: expression s has type string, expected bool: Impossible to unify string with bool.
#end

/-! ### Duplicate definition: the re-declaration is flagged, then rebinds gradually.

Inference does not change duplicate detection — re-declaring `x` reports the
usual duplicate diagnostic. The duplicate binding is recovered as *unresolved*,
whose type is `Unknown`, so after the duplicate, uses of `x` are gradually
typed: the `assert x` reports neither `int` (first binding) nor `bool`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferDuplicate() opaque {
  var x := 1;
  var x := true;
//    ^ error: Duplicate definition 'x' is already defined in this scope
  check x
};
// current cortex-resolve: missing L4 error: Duplicate definition 'x' is already defined in this scope
#end

/-! ### An unjoinable `if` initializer diagnoses once and binds `Unknown`.

The primitive cousin of `T9b_IfBranchJoinInfer` (which covers unjoinable
composite siblings and the annotated escape): synthesizing
`if c then 1 else "s"` fails to join `int` and `string`, so the `if` reports
one diagnostic and synthesizes `Unknown`; `x` adopts `Unknown` and the later
`assert x` does not cascade. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inferUnjoinableIf(c: bool) opaque {
  var x := if c then 1 else "s";
//         ^^^^^^^^^^^^^^^^^^^^ error: 'if' branches have incompatible types 'int' and 'string'
  check x
};
// current cortex-resolve: missing L3 error: 'if' branches have incompatible types 'int' and 'string'
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ### Decl-Synth in value position: the inferred binding is consumed.

A declaration is an `Assign` node and synthesizes its bound type, so an
*unannotated* declaration in value position hands its inferred `int` to the
surrounding arithmetic — accepted with no diagnostics. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure declValueConsumed() opaque {
  var y: int := (var x := 5) + 1
};
#end

/-! ### Decl-Synth nests: the inner synthesized type is the outer's initializer.

`var x := 5` synthesizes `int`, which `var y := …` adopts in turn — proved by
the later `y := "hello"` reporting `expected 'int'`, exactly as in
`inferThenReassign`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure declValueNested() opaque {
  var y := (var x := 5);
  y := "hello"
//     ^^^^^^^ error: expected 'int', got 'string'
};
// current cortex-resolve: missing L4 error: expected 'int', got 'string'
// current cortex-resolve: extra L1 error: procedure declValueNested: expression "hello" has type string, expected int: Impossible to unify string with int.
#end

/-! ### A mistyped declaration in a *checked* value position is rejected.

In checked positions `Check.declInfer` still runs the \[⇐\] Sub boundary
check after adopting the initializer's type, so a declaration argument whose
inferred `int` does not subsume into the parameter's `bool` is rejected at
resolution. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure takesBool(b: bool) opaque;
procedure declValueChecked() opaque {
  takesBool((var x := 1))
//           ^^^^^^^^^^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L4 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure declValueChecked: expression x has type int, expected bool: Impossible to unify bool with int.
#end

/-! ### …and as the last statement of a value-position block, it passes.

The block pushes its expected `int` to its last statement; `Check.declInfer`
synthesizes `int` for the unannotated declaration and the boundary check
passes — accepted with no diagnostics. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure declValueBlock() opaque {
  var y: int := { var x := 5 }
};
#end

/-! ### Multi-assign declared targets infer from the callee's outputs.

The `assign` form's declared targets may now omit the annotation, exactly like
`var x := e`: each unannotated `var` target adopts the callee's corresponding
declared output type. Here `a` infers `int` and `b` infers `bool` — proved by
the later asserts: `assert b` (a `bool`) is fine, `assert a` reports the
int/bool mismatch. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure intBool() returns (i: int, b: bool)
  opaque;
procedure multiAssignInfer() opaque {
  assign var a, var b := intBool();
  check b;
  check a
//      ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L7 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure multiAssignInfer: expression a has type int, expected bool: Impossible to unify int with bool.
#end

/-! ### Mixed annotated/unannotated/existing multi-assign targets.

Inference is per-target: `x` keeps its annotation, `y` is an existing `int`
variable, `z` infers `bool` from the third output. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure threeOut() returns (i: int, j: int, b: bool)
  opaque;
procedure multiAssignMixed() opaque {
  var y: int := 0;
  assign var x: int, y, var z := threeOut();
  check z;
  check x
//      ^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L8 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure multiAssignMixed: expression x has type int, expected bool: Impossible to unify int with bool.
#end

/-! ### Multi-assign arity mismatch still diagnoses with unannotated targets.

With two targets against three outputs there is no component to adopt: the
mismatch is reported as a dedicated arity diagnostic naming the two counts
(rather than a tuple mismatch against the `Unknown` fallback bindings), the
unannotated targets bind `Unknown`, and `assert a` stays quiet (no cascade). -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure threeOut() returns (i: int, j: int, b: bool)
  opaque;
procedure multiAssignArity() opaque {
  assign var a, var b := threeOut();
//                       ^^^^^^^^^^ error: tried to unpack 3 values into 2 variables
  check a
};
// current cortex-resolve: missing L5 error: tried to unpack 3 values into 2 variables
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
#end

/-! ### Multi-assign with a non-multi-valued RHS.

A scalar RHS has no components to distribute at all: the unannotated targets
bind `Unknown` and the tuple boundary check reports the single mismatch
against the scalar type. `assert a` then stays quiet (no cascade). -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure multiAssignScalarRhs() opaque {
  assign var a, var b := 5;
//                       ^ error: expected '(Unknown, Unknown)', got 'int'
  check a
};
// current cortex-resolve: missing L3 error: expected '(Unknown, Unknown)', got 'int'
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support a multi-target assignment of a non-call value
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! ## Coroutine channel type checks

`yield` synthesizes the enclosing coroutine's `resumes` type (the value sent
back in) and `resume(co, v)` checks `v` against the target coroutine's `resumes`
binding while synthesizing its `yields` type (the value handed back). Both are
type-checked at initial resolution, so a mismatch is a clean user error rather
than a `StrataBug` from the post-`CoroutineElaboration` re-resolution. -/

/-! ### `resume(co, v)` checks the sent value against the target's `resumes`. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
coroutine echo() yields (x: int) resumes (y: int)
{
  x := 0; y := yield; x := y
};
procedure driver() opaque {
  var co: echo := echo();
  resume(co, true)
//           ^^^^ error: expected 'int', got 'bool'
};
#end

/-! ### Sending a value to a coroutine with no `resumes` is rejected. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
coroutine prod() yields (x: int)
{
  x := 0; yield
};
procedure driver() opaque {
  var co: prod := prod();
  resume(co, 5)
//           ^ error: coroutine declares no `resumes` binding to receive a value
};
#end

/-! ### A matching `resume` value produces no diagnostics. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
coroutine echo() yields (x: int) resumes (y: int)
{
  x := 0; y := yield; x := y
};
procedure driver() opaque {
  var co: echo := echo();
  resume(co, 7)
};
#end

/-! ### `var z := resume(co)` infers `z` from the target's `yields` type,
so a later bool use of the int result is rejected. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
coroutine prod() yields (x: int)
{
  x := 0; yield
};
procedure driver() opaque {
  var co: prod := prod();
  var z := resume(co);
  check z
//      ^ error: expected 'bool', got 'int'
};
#end

/-! ### `var w := yield` infers `w` from the enclosing coroutine's `resumes`
type; a bool use of the int binding is rejected. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
coroutine echo() yields (x: int) resumes (y: int)
{
  x := 0;
  var w := yield;
  check w
//      ^ error: expected 'bool', got 'int'
};
#end

/-! ### `resume` on a non-coroutine target is rejected. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure driver() opaque {
  var n: int := 0;
  var z := resume(n)
//                ^ error: resume target must be a coroutine, got 'int'
};
// current cortex-resolve: missing L4 error: resume target must be a coroutine, got 'int'
// current cortex-resolve: extra L4 strata-bug: resume should have been eliminated by coroutine elaboration
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
#end

/-! ### `oldGuarantee` / `oldRelies` are coroutine-only: a use in a regular
procedure is a clean resolution error, not a `StrataBug` at Core translation. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure driver() opaque {
  var n: int := 0;
  check oldGuarantee(n) == n
//      ^^^^^^^^^^^^^^^ error: 'oldGuarantee' is only valid inside a coroutine body
};
// current cortex-resolve: missing L4 error: 'oldGuarantee' is only valid inside a coroutine body
// current cortex-resolve: extra L4 strata-bug: oldGuarantee(...) is only valid inside a coroutine body; reaching Core translation indicates either a usage outside `verifyCoroutine := true` or a YieldElim pass bug
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure driver() opaque {
  var n: int := 0;
  check oldRelies(n) == n
//      ^^^^^^^^^^^^ error: 'oldRelies' is only valid inside a coroutine body
};
// current cortex-resolve: missing L4 error: 'oldRelies' is only valid inside a coroutine body
// current cortex-resolve: extra L4 strata-bug: oldRelies(...) should have been rewritten to a snapshot-heap read before Core translation; reaching here indicates a coroutine-relies pass bug
#end

/-! ### Inside a coroutine body, `oldGuarantee` is accepted (no error). -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
coroutine counter() yields (x: int)
{
  x := 0;
  while (true)
    invariant oldGuarantee(x) <= x
  {
    x := x + 1; yield
  }
};
#end

/-! ## Every type argument must be determined

A type parameter that appears only in the RESULT (`setEmpty<T>() : Set<T>`) is determined by the
check direction: the declared return type is matched against the expected type. Where nothing
supplies it, the call is reported here rather than reaching Core as a free type variable. Laurel
has no syntax for type arguments at a call, so the diagnostic points at the binding. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure noAnnotation() opaque {
  var s := setEmpty();
//         ^^^^^^^^^^ error: cannot infer type argument 'T' of 'setEmpty': annotate the variable or output it is assigned to with a concrete type
  check 1 == 1
};
// current cortex-resolve: missing L3 error: cannot infer type argument 'T' of 'setEmpty': annotate the variable or output it is assigned to with a concrete type
// current cortex-resolve: extra L1 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! The positive counterpart: an annotated binding determines `T`, so the same call resolves. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure annotated() opaque {
  var s: Set<int> := setEmpty();
  check setContains(s, 1) == setContains(s, 1)
};
#end

/-! A generic CONSTRUCTOR whose parameter no argument determines is reported the same way.
`Non()` takes no arguments, so only the binding can say what `T` is. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Opt<T> { Som(value: T), Non() }
procedure bareNon() opaque {
  var o := Non();
//         ^^^^^ error: cannot infer type argument 'T' of 'Opt': annotate the variable or output it is assigned to with a concrete type
  check 1 == 1
};
// current cortex-resolve: missing L4 error: cannot infer type argument 'T' of 'Opt': annotate the variable or output it is assigned to with a concrete type
// current cortex-resolve: extra L4 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! A bare `new C` on a GENERIC composite has the same requirement, and its message names the
explicit-instantiation form as well, since `new C<τ…>` is a form the grammar does accept. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure bareNew() opaque {
  var b := new Box;
//         ^^^^^^^ error: cannot infer type argument 'T' of 'Box': write the instantiation explicitly (`new Box<…>`) or annotate the variable it is assigned to
  check 1 == 1
};
// current cortex-resolve: missing L4 error: cannot infer type argument 'T' of 'Box': write the instantiation explicitly (`new Box<…>`) or annotate the variable it is assigned to
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

/-! ### A supertype expected type does not break a generic call

The argument says `Dog` while the binding says `Animal`, so the return position and the arguments
disagree about `T`. Either binding satisfies this program, so what this pins is only that the
disagreement RESOLVES rather than being reported as a conflict — `callSiteTypeSubst` reconciles
candidates related by subtyping to the more general one.

Which side wins the merge is deliberately NOT claimed here, because it is not observable: the
expression has a single consumer, and that consumer is what supplied the expected type, so both
instantiations type-check. Swapping the precedence leaves this whole suite green. It could only
become observable through a recorded instantiation reaching Core, and recording is confined to
external callees, which this is not. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Animal { }
composite Dog extends Animal { var barks: bool }
procedure identity<T>(x: T) returns (r: T) opaque;
procedure supertypeExpectedType() opaque {
  var d: Dog := new Dog;
  var a: Animal := identity(d);
  check d#barks == d#barks
};
#end

/-! ### A SIBLING argument determines a nested generic call

`choose<T>(a: T, b: T)` has nothing in its result to bind `T` from, so the binding is unannotated
and the only evidence is `known : Set<int>`. That evidence has to reach the `setEmpty()` sibling,
which is what the two-group staging in the generic path is for. Both orders, since this is not
left-to-right propagation: the arguments that cannot use a slot go first whichever position they
sit in. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure choose<T>(a: T, b: T) returns (r: T) opaque;
procedure siblingDeterminesNested(known: Set<int>) opaque {
  var s := choose(setEmpty(), known);
  check setContains(s, 1) == setContains(s, 1)
};
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure choose<T>(a: T, b: T) returns (r: T) opaque;
procedure siblingDeterminesNestedReversed(known: Set<int>) opaque {
  var s := choose(known, setEmpty());
  check setContains(s, 1) == setContains(s, 1)
};
#end

/-! The same rule under `==`, whose wrapper `$eq<T>(x: T, y: T)` is a generic call like any other.
The first operand determines `T`, and the second is the nested call that needs it. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure equalityOperandDeterminesNested() opaque {
  var s: Set<int> := setEmpty();
  check s == setEmpty()
};
#end

/-! ### The slot survives a check-capable wrapper

`if` and block are the two expression forms with their own check rules, so the expected type
reaches a call nested in one just as it reaches a direct one. The synth rules forward the slot to
the same children the check rules push into — both branches of an `if`, the last statement of a
block — otherwise `identity(if c then setEmpty() else setEmpty())` reports `T` undetermined once
per branch while the unwrapped `var s: Set<int> := if c then …` resolves. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure identity2<T>(x: T) returns (r: T) opaque;
procedure ifWrapperKeepsSlot(c: bool) opaque {
  var s: Set<int> := identity2(if c then setEmpty() else setEmpty());
  check setContains(s, 1) == setContains(s, 1)
};
#end

/-! A generic CONSTRUCTOR slot pushes through the same wrapper. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Opt2<T> { Som2(value: T), Non2() }
procedure ctorSlotThroughIfWrapper(c: bool) opaque {
  var o: Opt2<Set<int>> := Som2(if c then setEmpty() else setEmpty());
  check true
};
#end

/-! A block wrapper, whose value is its last statement. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure identity3<T>(x: T) returns (r: T) opaque;
procedure blockWrapperKeepsSlot() opaque {
  var s: Set<int> := identity3({ setEmpty() });
  check setContains(s, 1) == setContains(s, 1)
};
#end

/-! `old`, `oldGuarantee` and `oldRelies` are wrappers of the same kind: each checks its operand
against the surrounding expectation, so each must forward the slot in synth position too. Only the
type direction changes — the snapshot each one takes is untouched.

`old` over `setEmpty()` reads no heap, so the no-op warning below is a correct separate diagnostic;
what this case pins is that the type argument is no longer reported. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure identity4<T>(x: T) returns (r: T) opaque;
procedure oldWrapperKeepsSlot() returns (r: bool)
  opaque
  ensures r == setContains(identity4(old(setEmpty())), 1);
//                                   ^^^^^^^^^^^^^^^ warning: `old(...)` has no effect
// current cortex-resolve: missing L5 warning: `old(...)` has no effect
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support a call of procedure 'identity4' in a contract has no pure form: its body is not a single returned expression
#end

/-! `oldGuarantee` and `oldRelies` are coroutine-only, so the slot arrives through a loop
invariant. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
procedure identity5<T>(x: T) returns (r: T) opaque;
coroutine guaranteeWrapperKeepsSlot() yields (x: int)
{
  x := 0;
  while (true)
    invariant setContains(identity5(oldGuarantee(setEmpty())), 1)
  {
    x := x + 1; yield
  }
};
#end

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
procedure identity6<T>(x: T) returns (r: T) opaque;
coroutine reliesWrapperKeepsSlot() yields (x: int)
{
  x := 0;
  while (true)
    invariant setContains(identity6(oldRelies(setEmpty())), 1)
  {
    x := x + 1; yield
  }
};
#end

/-! ### Spelling does not decide the outcome

`mapEmpty<K, V>()` supplies no `V`, and `mapContains` cannot recover it from a `Map<K, V>` whose
`V` is itself undetermined, so the call is reported. The pair below is the same program twice with
the ENCLOSING type parameters spelled differently: `<K, V>`, where the enclosing `V` collides by
name with `mapEmpty`'s own, and `<A, B>`, where nothing collides. Both report identically, pinning
that a type parameter is identified by its binder rather than by its text — a by-name comparison
would let the colliding spelling satisfy `V` and report only one of the two. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure collidingParamNames<K, V>(k: K, v: V) returns (r: bool) opaque ensures true {
  r := mapContains(mapEmpty(), k)
//     ^^^^^^^^^^^^^^^^^^^^^^^^^^ error: cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation
};
// current cortex-resolve: missing L3 error: cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure distinctParamNames<A, B>(k: A, v: B) returns (r: bool) opaque ensures true {
  r := mapContains(mapEmpty(), k)
//     ^^^^^^^^^^^^^^^^^^^^^^^^^^ error: cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation
};
// current cortex-resolve: missing L3 error: cannot infer type argument 'V' of 'mapContains': the expected type does not determine it either; annotate with a concrete instantiation
#end

/-! ### A DESCENDANT actual is lifted to the declared head

`liftExt<T>(x: LiftBase<T>)` applied to a `LiftIntBox` (where `LiftIntBox extends LiftBase<int>`)
binds `T := int`, because the actual is first lifted to the `LiftBase<int>` among its substituted
ancestors. A purely structural match of `LiftBase<T>` against `LiftIntBox` binds nothing, and the
result then stays a bare `T` that every consistency check waves through — while the parameter is
already counted as determined off the SAME ancestor lift, so nothing reports it either. The pair
below is the same program with a descendant receiver and with an exact-head one; both must report
the mismatched assignment here, in Laurel. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite LiftBase<T> { var v: T }
composite LiftIntBox extends LiftBase<int> { }
procedure liftExt<T>(x: LiftBase<T>) returns (r: T) opaque ensures true { r := x#v };
procedure descendantActual() opaque {
  var b: LiftIntBox := new LiftIntBox;
  var r := liftExt(b);
  var s: string := r;
//                 ^ error: expected 'string', got 'int'
  check 1 == 1
};
// current cortex-resolve: missing L8 error: expected 'string', got 'int'
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

#eval testLaurelResolution <|
#strata
program Laurel;
composite ExactBase<T> { var v: T }
procedure exactExt<T>(x: ExactBase<T>) returns (r: T) opaque ensures true { r := x#v };
procedure exactHeadActual() opaque {
  var b: ExactBase<int> := new ExactBase<int>;
  var r := exactExt(b);
  var s: string := r;
//                 ^ error: expected 'string', got 'int'
  check 1 == 1
};
// current cortex-resolve: missing L7 error: expected 'string', got 'int'
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
// current cortex-resolve: extra L5 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! Two parents reaching the ancestor at the SAME instantiation is one candidate, not an ambiguity:
distinctness is `highEq`, so the lift still applies and the mismatch is still reported. A diamond
whose parents fix the argument DIFFERENTLY binds nothing instead of picking a witness, and
`MonomorphizeComposites.settleCallNode` rejects it later naming both instantiations — see
`DynamicDispatchTest`'s `inherited_generic_diamond_*` cases. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite AgrBase<T> { var v: T }
composite AgrL extends AgrBase<int> { }
composite AgrR extends AgrBase<int> { }
composite AgrD extends AgrL, AgrR { }
procedure agrExt<T>(x: AgrBase<T>) returns (r: T) opaque ensures true { r := x#v };
procedure agreeingDiamond() opaque {
  var d: AgrD := new AgrD;
  var r := agrExt(d);
  var s: string := r;
//                 ^ error: expected 'string', got 'int'
  check 1 == 1
};
// current cortex-resolve: missing L10 error: expected 'string', got 'int'
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L6 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end
