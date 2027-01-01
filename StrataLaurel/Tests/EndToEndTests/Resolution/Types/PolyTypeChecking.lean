/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Polymorphism did not weaken the type checker

Supporting polymorphic procedures meant adding type-variable arms to the consistency relation:
a `.TVar` is consistent with anything, `.Applied` recurses into its arguments, and a bare
datatype or composite name relates to an instantiation of the same base. Each of those is a
place where the relation says "yes" more often than before, and the failure mode is silent —
a relation that is too permissive makes every accepting test pass MORE easily, so no
accept-side test can detect it.

So this file is entirely reject-side. Each program is type-incorrect and must still be
rejected; if any of them starts translating, the corresponding arm has been over-relaxed.

The cases are ordered from "nothing to do with polymorphism" outward, because the first two
are the control: if the type checker had been broken outright, those would leak first.
-/

/-! ## Controls: ordinary type errors, with no type variable anywhere -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure primitiveMismatch() opaque {
  var x: int := true;
//              ^^^^ error: expected 'int', got 'bool'
  check 1 == 1
};
// current cortex-resolve: missing L3 error: expected 'int', got 'bool'
// current cortex-resolve: extra L1 error: procedure primitiveMismatch: expression true has type bool, expected int: Impossible to unify bool with int.
#end

#eval testLaurelResolution <|
#strata
program Laurel;
composite Dog { var a: int }
composite Cat { var b: int }

procedure crossCompositeMismatch()
  opaque
  modifies *
{
  var x: Dog := new Cat;
//              ^^^^^^^ error: expected 'Dog', got 'Cat'
  check 1 == 1
};
// current cortex-resolve: missing L9 error: expected 'Dog', got 'Cat'
#end

/-! ## The recursive `.Applied` arm stays strict at concrete arguments

The arm exists so a `Box<T>` parameter can accept a `Box<int>` argument. Recursing means it
reaches the arguments — and once there, two CONCRETE arguments have to be compared, not waved
through. Assignment and argument passing are both covered, since they consult the relation from
different places. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var val: T }

procedure appliedArmAssignment()
  opaque
  modifies *
{
  var a: Box<int> := new Box<int>;
  var b: Box<bool> := a;
//                    ^ error: expected 'Box<bool>', got 'Box<int>'
  check 1 == 1
};
// current cortex-resolve: missing L9 error: expected 'Box<bool>', got 'Box<int>'
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L8 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var val: T }
procedure needsBool(b: Box<bool>) opaque { check 1 == 1 };

procedure appliedArmArgument()
  opaque
  modifies *
{
  var a: Box<int> := new Box<int>;
  needsBool(a);
//          ^ error: expected 'Box<bool>', got 'Box<int>'
  check 1 == 1
};
// current cortex-resolve: missing L10 error: expected 'Box<bool>', got 'Box<int>'
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## The bare-name arm fires only on a MATCHING base

`new Box` without arguments produces the bare name `Box`, which has to relate to `Box<int>` —
that is what makes the legacy allocation form work. The arm must key on the base name, so a
bare `Dog` does not relate to `Box<int>` just by virtue of being bare. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Box<T> { var val: T }
composite Dog { var a: int }

procedure bareNameWrongBase()
  opaque
  modifies *
{
  var b: Box<int> := new Dog;
//                   ^^^^^^^ error: expected 'Box<int>', got 'Dog'
  check 1 == 1
};
// current cortex-resolve: missing L9 error: expected 'Box<int>', got 'Dog'
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

/-! ## The `.TVar` wildcard does not disable checking inside a polymorphic body

This is the most dangerous of the arms. `T` is consistent with everything, and it is in scope
throughout the procedure — so a wildcard applied too broadly would turn the whole body into an
unchecked region. The error below has nothing to do with `T`; it just happens to be inside a
procedure that has one. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure inPolyBody<T>(x: T) returns (r: T)
  opaque
  ensures r == x
{
  var y: int := true;
//              ^^^^ error: expected 'int', got 'bool'
  r := x
};
// current cortex-resolve: missing L6 error: expected 'int', got 'bool'
// current cortex-resolve: extra L1 error: procedure inPolyBody: expression true has type bool, expected int: Impossible to unify bool with int.
#end

/-! ## An ill-typed polymorphic FUNCTION is reported by resolution

`coerce<A, B>(x: A): B` returns an `A` where a `B` is required. Inside `coerce`, `A` and `B` are
its own type parameters, so each is one fixed type and they are not interchangeable. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure coerce<A, B>(x: A): B { return x };
//                                       ^ error: expected 'B', got 'A'
// current cortex-resolve: missing L2 error: expected 'B', got 'A'
#end
