/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-!
# Override postconditions

An override's postcondition is available through a base-typed receiver after dynamic
dispatch. The dispatcher must interpret the receiver at the overriding type so the
postcondition can read fields declared only by that type.

Where an override's postcondition writes a type variable the dispatcher does not bind, such as the
override's own type parameter, the dispatcher states the base's postconditions in its place: a call
through the base gets those, and the Liskov check holds the override to them.
-/

/-! ## An override-only field is visible through the dispatcher

The first assertion fails if the override's postcondition is dropped. The annotated false
assertion guards against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Shape {
  procedure area(self: Shape) returns (r: int)
    opaque
    ensures true;
}

composite Square extends Shape {
  var side: int

  procedure area(self: Square) returns (r: int)
    opaque
    ensures r == self#side
  {
    r := self#side
  };
}

procedure useOverride() opaque {
  var q: Square := new Square;
  q#side := 5;
  var s: Shape := q;
  var o: int := s#area();
  check o == 5;
  check o == 6
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: missing L26 error: assertion does not hold
// current cortex-verify: extra L26 error: assertion could not be proved
#end

/-! ## Generic overriding families use the applied branch type

For a generic family the receiver cast must be the applied `SquareBox<T>`, not the bare
generic head `SquareBox`; monomorphization later instantiates `T` with `int`.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite ShapeBox<T> {
  procedure area(self: ShapeBox<T>) returns (r: int)
    opaque
    ensures true;
}

composite SquareBox<T> extends ShapeBox<T> {
  var side: int

  procedure area(self: SquareBox<T>) returns (r: int)
    opaque
    ensures r == self#side
  {
    r := self#side
  };
}

procedure useGenericOverride() opaque {
  var q: SquareBox<int> := new SquareBox<int>;
  q#side := 7;
  var s: ShapeBox<int> := q;
  var o: int := s#area();
  check o == 7
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## A quantifier binder may share the base receiver's spelling

The base receiver is named `me`, while the override uses `self` and binds an unrelated
integer named `me`. Matching receiver references by resolved identity leaves that binder
alone instead of trying to cast it to `Child`.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Parent {
  procedure value(me: Parent) returns (r: int)
    opaque
    ensures true
  {
    r := 0
  };
}

composite Child extends Parent {
  procedure value(self: Child) returns (r: int)
    opaque
    ensures r >= 0
    ensures forall(me: int) => me + 0 == me
  {
    r := 0
  };
}

procedure quantifierBinderDoesNotShadowReceiver() opaque {
  var child: Child := new Child;
  var parent: Parent := child;
  var o: int := parent#value();
  check o >= 0
};
#end

/-! ## The expected type settles what an override's receiver binds

`Sub.m<V>(self: V, x: V): Cell<V>` overrides `Base.m(x: Dog): Cell<Obj>`. A call of `Base.m` runs it
at `V := Obj`, which `Sub` and `Dog` both are, and its postcondition reaches the caller. The
annotated false assertion guards against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Obj { var k: int }
composite Dog extends Obj { var bark: int }
composite Cell<X> { var v: X }

composite Base {
  procedure m(self: Base, x: Dog) returns (r: Cell<Obj>)
    opaque
    ensures true
  {
    r := new Cell<Obj>;
    r#v := x
  };
}

composite Sub extends Base, Obj {
  procedure m<V>(self: V, x: V) returns (r: Cell<V>)
    opaque
    ensures r#v == x
  {
    r := new Cell<V>;
    r#v := x
  };
}

procedure main() opaque modifies * {
  var b: Base := new Sub;
  var d: Dog := new Dog;
  var r: Cell<Obj> := b#m(d);
  check r#v == d;
  check r#v != d
//^^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## An override's postcondition is lost where it writes the override's own type parameter

`Sub.m<V>`'s receiver binds `V` to `Sub`, and its `r == 1` reaches a call of `Base.m`; the annotated
false assertion guards against a contract that lets both values verify. Where its postcondition
also writes `V` (the second block), the call gets only `Base.m`'s `r >= 0`.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Base {
  procedure m(self: Base, x: int) returns (r: int)
    opaque
    ensures r >= 0
  {
    r := 0
  };
}

composite Sub extends Base {
  procedure m<V>(self: V, x: int) returns (r: int)
    opaque
    ensures r == 1
  {
    r := 1
  };
}

procedure main() entry opaque modifies * {
  var b: Base := new Sub;
  var r: int := b#m(1);
  check r == 1;
  check r != 1
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Cortex lowering failed: CheckerInputs: a variable is declared at a type with a type variable
#end

#eval testLaurelVerification <|
#strata
program Laurel;

composite Base {
  procedure m(self: Base, x: int) returns (r: int)
    opaque
    ensures r >= 0
  {
    r := 0
  };
}

composite Sub extends Base {
  procedure m<V>(self: V, x: int) returns (r: int)
    opaque
    ensures (forall(a: V) => a == a) && r == 1
  {
    r := 1
  };
}

procedure main() opaque modifies * {
  var b: Base := new Sub;
  var r: int := b#m(1);
  check r == 1
//^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Cortex lowering failed: GroundAnnots: the expression if forall a : V :: a == a then r == 1 else false has an operator or binder without a type annotation or annotated with a type that has a type variable
#end

/-! ## The base's postcondition stands in for one that writes the override's own type parameter

`Sub.m<V>`'s postcondition quantifies over its own `V`, which the dispatcher does not bind, so a
call of `Base.m` gets `Base.m`'s `r#v == x` in its place. The annotated false assertion guards
against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Obj { var k: int }
composite Dog extends Obj { var bark: int }
composite Cell<X> { var v: X }

composite Base {
  procedure m(self: Base, x: Dog) returns (r: Cell<Obj>)
    opaque
    ensures r#v == x
  {
    r := new Cell<Obj>;
    r#v := x
  };
}

composite Sub extends Base, Obj {
  procedure m<V>(self: V, x: V) returns (r: Cell<V>)
    opaque
    ensures (forall(a: V) => a == a) && r#v == x
  {
    r := new Cell<V>;
    r#v := x
  };
}

procedure main() opaque modifies * {
  var b: Base := new Sub;
  var d: Dog := new Dog;
  var r: Cell<Obj> := b#m(d);
  check r#v == d;
  check r#v != d
//^^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## Every form that writes a type variable

A cast, a type test, a declaration and a constructor's type argument each write `V`, one per family,
and each call gets its base's postcondition. The annotated false assertion, after all four calls,
guards against a contract that lets both values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Obj { var k: int }
composite Dog extends Obj { var bark: int }
composite Cell<X> { var v: X }

composite B1 {
  procedure m(self: B1, x: Dog) returns (r: Cell<Obj>)
    opaque
    ensures r#v == x
  {
    r := new Cell<Obj>;
    r#v := x
  };
}

composite S1 extends B1, Obj {
  procedure m<V>(self: V, x: V) returns (r: Cell<V>)
    opaque
    ensures (r as Cell<V>)#v == x && r#v == x
  {
    r := new Cell<V>;
    r#v := x
  };
}

composite B2 {
  procedure m(self: B2, x: Dog) returns (r: Cell<Obj>)
    opaque
    ensures r#v == x
  {
    r := new Cell<Obj>;
    r#v := x
  };
}

composite S2 extends B2, Obj {
  procedure m<V>(self: V, x: V) returns (r: Cell<V>)
    opaque
    ensures (r is Cell<V>) && r#v == x
  {
    r := new Cell<V>;
    r#v := x
  };
}

composite B3 {
  procedure m(self: B3, x: Dog) returns (r: Cell<Obj>)
    opaque
    ensures r#v == x
  {
    r := new Cell<Obj>;
    r#v := x
  };
}

composite S3 extends B3, Obj {
  procedure m<V>(self: V, x: V) returns (r: Cell<V>)
    opaque
    ensures ({ var y: V := x; y == x }) && r#v == x
  {
    r := new Cell<V>;
    r#v := x
  };
}

composite B4 {
  procedure m(self: B4, x: Obj) returns (r: NullableRef<Obj>)
    opaque
    ensures NullableRef..isNonNull(r)
  {
    r := NonNull(x)
  };
}

composite S4 extends B4, Obj {
  procedure m<V>(self: V, x: V) returns (r: NullableRef<V>)
    opaque
    ensures r != Null()
  {
    r := NonNull(x)
  };
}

procedure main() opaque modifies * {
  var d: Dog := new Dog;
  var o: Obj := new Obj;
  var b1: B1 := new S1;
  var r1: Cell<Obj> := b1#m(d);
  check r1#v == d;
  var b2: B2 := new S2;
  var r2: Cell<Obj> := b2#m(d);
  check r2#v == d;
  var b3: B3 := new S3;
  var r3: Cell<Obj> := b3#m(d);
  check r3#v == d;
  var b4: B4 := new S4;
  var r4: NullableRef<Obj> := b4#m(o);
  check NullableRef..isNonNull(r4);
  check r1#v != d
//^^^^^^^^^^^^^^^ error: assertion could not be proved
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'NullableRef..isNonNull' in a contract has no pure form: its body is not a single returned expression, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support a postcondition that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support a postcondition that reads the heap, calls a procedure or tests a type, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## The type parameters the dispatcher binds may be written

The owner's `T` and the method's own `U`: `SBox<T>.m<U>`'s `r == 1` reaches a caller that knows the
receiver is an `SBox<int>`. The annotated false assertion guards against a contract that lets both
values verify.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Box<T> {
  procedure m<U>(self: Box<T>, d: T, u: U) returns (r: int)
    opaque
    ensures r >= 0
  {
    r := 1
  };
}

composite SBox<T> extends Box<T> {
  procedure m<U>(self: SBox<T>, d: T, u: U) returns (r: int)
    opaque
    ensures (forall(t: T) => t == t) && (forall(v: U) => v == v) && r == 1
  {
    r := 1
  };
}

procedure main() opaque modifies * {
  var b: Box<int> := new SBox<int>;
  var r: int := b#m(5, true);
  check (b is SBox<int>) ==> r == 1;
  check (b is SBox<int>) ==> r != 1
//^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support a type test against a non-composite type, Cortex does not support a type test against a non-composite type, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

/-! ## An override that writes its own type parameter and breaks its base's postcondition

It is reported at the override, and at `Base.m` as a postcondition of its dispatcher.
-/

#eval testLaurelVerification <|
#strata
program Laurel;

composite Obj { var k: int }
composite Dog extends Obj { var bark: int }
composite Cell<X> { var v: X }

composite Base {
  procedure m(self: Base, x: Dog) returns (r: Cell<Obj>)
//          ^ error: postcondition could not be proved
    opaque
    ensures r#v == x
  {
    r := new Cell<Obj>;
    r#v := x
  };
}

composite Sub extends Base, Obj {
  procedure m<V>(self: V, x: V) returns (r: Cell<V>)
//          ^ error: override postcondition no weaker than 'r#v == x' from 'Base.m' does not hold
    opaque
    ensures (forall(a: V) => a == a)
  {
    r := new Cell<V>
  };
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end
