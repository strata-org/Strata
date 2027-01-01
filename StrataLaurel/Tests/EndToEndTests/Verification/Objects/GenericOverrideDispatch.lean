/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Generic overrides through a call of their base

An override whose types fit its base's only through type parameters, an alias or a constrained type
is dispatched to like any other: a call of the base method runs it, and its contract is checked
against the base's. -/

/-! ## An output that settles the override's own type parameter

An override's own type parameters are inferred as at any call, and an output that is not a bare type
variable settles the arguments' disagreement: `Sub.m<V>(x: V, y: V): Cell<V>` overriding
`Base.m(x: Dog, y: Cat): Cell<Animal>` binds `V` to `Animal`. The annotated false assertion guards
against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Animal { var age: int }
composite Dog extends Animal { var bark: int }
composite Cat extends Animal { var purr: int }
composite Cell<X> { var v: X }

composite Base {
  procedure m(self: Base, x: Dog, y: Cat) returns (r: Cell<Animal>)
    opaque
    ensures r#v == x
  {
    r := new Cell<Animal>;
    r#v := x
  };
}

composite Sub extends Base {
  procedure m<V>(self: Sub, x: V, y: V) returns (r: Cell<V>)
    opaque
    ensures r#v == x
  {
    r := new Cell<V>;
    r#v := x
  };
}

procedure main() entry opaque modifies * {
  var b: Base := new Sub;
  var d: Dog := new Dog;
  var c: Cat := new Cat;
  var r: Cell<Animal> := b#m(d, c);
  check r#v == d;
  check r#v != d
//^^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## Outputs that bind what the arguments leave open

`Sub.m<W>(x: int): (s: int, r: W)` overriding `Base.m(x: int): (s: int, r: bool)` binds `W` to
`bool`. The annotated false assertion guards against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Base {
  procedure m(self: Base, x: int) returns (s: int, r: bool)
    opaque
    ensures s == x
  {
    s := x;
    r := true
  };
}

composite Sub extends Base {
  procedure m<W>(self: Sub, x: int) returns (s: int, r: W)
    opaque
    ensures s == x
  {
    s := x
  };
}

procedure main() entry opaque modifies * {
  var b: Base := new Sub;
  assign var s: int, var r: bool := b#m(5);
  check s == 5;
  check s == 6
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Cortex lowering failed: CheckerInputs: a variable is declared at a type with a type variable
#end

/-! ## Aliases and constrained types unfold

As at any call: `Sub.m<V>(x: V): V` overriding `Base.m(x: nat31): int` binds `V` to `nat31`, which
the call assigns to the `int` output, and `Sub<T>.get` returning `Id<T>` fits `Box<T>.get` returning
`T`. The annotated false assertion guards against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

constrained nat31 = x: int where x >= 0 & x <= 2147483647 witness 0

composite Base {
  procedure m(self: Base, x: nat31) returns (r: int)
    opaque
    ensures r == x
  {
    r := x
  };
}

composite Sub extends Base {
  procedure m<V>(self: Sub, x: V) returns (r: V)
    opaque
    ensures r == x
  {
    r := x
  };
}

procedure u() opaque {
  var b: Base := new Sub;
  var r: int := b#m(3);
  check r == 3;
  check r == 4
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Cortex lowering failed: ReservedNames: the override 'Sub$m' of 'Base$m' differs from the method in the constrained types of its parameters or in its 'throws' clause
#end

#eval testLaurelVerification <|
#strata
program Laurel;

type Id<X> = X

composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: T)
    opaque
    ensures r == d
  {
    r := d
  };
}

composite Sub<T> extends Box<T> {
  procedure get(self: Sub<T>, d: T) returns (r: Id<T>)
    opaque
    ensures r == d
  {
    r := d
  };
}

procedure main() entry opaque modifies * {
  var b: Box<int> := new Sub<int>;
  var r: int := b#get(5);
  check r == 5;
  check r == 6
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## A receiver of another composite binds none of the overrider's type parameters

`Sub<T>.m(self: Tag, x: T)` overriding `Box<T>.m(x: int)`: the call infers `Sub`'s `T` from `x`, as
`int`. The annotated false assertion guards against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Tag { var t: int }

composite Box<T> {
  procedure m(self: Box<T>, x: int) returns (r: int)
    opaque
    ensures r >= 0
  {
    r := 0
  };
}

composite Sub<T> extends Box<T>, Tag {
  procedure m(self: Tag, x: T) returns (r: int)
    opaque
    ensures r == 1
  {
    r := 1
  };
}

procedure main() entry opaque modifies * {
  var b: Box<bool> := new Sub<bool>;
  var r: int := b#m(3);
  check r == 1;
  check r != 1
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## An overrider that extends its base through a middle composite

`C<T> extends B<T>` with `B<U> extends A<U>` extends `A` at its own `T`, so `C.get` is dispatched
to. The annotated false assertion guards against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite A<T> {
  procedure get(self: A<T>, d: T) returns (r: T)
    opaque
    ensures r == d
  {
    r := d
  };
}

composite B<U> extends A<U> { }

composite C<T> extends B<T> {
  procedure get(self: C<T>, d: T) returns (r: T)
    opaque
    ensures r == d
  {
    r := d
  };
}

procedure main() entry opaque modifies * {
  var a: A<int> := new C<int>;
  var r: int := a#get(5);
  check r == 5;
  check r == 6
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## One path at the overrider's own type parameters suffices

`Sub<T>` extends `Box` at its own `T` through `Mid<T>`, so it may override `get`, but not with a
`get` whose types mention `T`: a `Sub<T>` is a `Box<int>` too. The annotated false assertion guards
against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Box<T> {
  procedure get(self: Box<T>, d: int) returns (r: int)
    opaque
    ensures r == d
  {
    r := d
  };
}

composite Mid<T> extends Box<T> { }

composite Sub<T> extends Mid<T>, Box<int> {
  procedure get(self: Sub<T>, d: int) returns (r: int)
    opaque
    ensures r == d
  {
    r := d
  };
}

procedure main() entry opaque modifies * {
  var b: Box<int> := new Sub<int>;
  var r: int := b#get(5);
  check r == 5;
  check r == 6
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## A fitting override keeps its Liskov check

`Sub.m<V>(x: V)` fits `Box.m<U>(x: U)`, so its `r == 0 - 5` is checked against the base's `r >= 0`.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Box<T> {
  procedure m<U>(self: Box<T>, x: U) returns (r: int)
    opaque
    ensures r >= 0
  {
    r := 0
  };
}

composite Sub<T> extends Box<T> {
  procedure m<V>(self: Sub<T>, x: V) returns (r: int)
//          ^ error: override postcondition no weaker than 'r >= 0' from 'Box.m' does not hold
    opaque
    ensures r == 0 - 5
  {
    r := 0 - 5
  };
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types]
#end
