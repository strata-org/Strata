/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Generic overrides that dynamic dispatch does not support

Dynamic dispatch refuses an override in a composite that extends its generic base at other type
arguments than its own type parameters, or whose type parameters differ from the base's. The
refusals are of the program's definitions, reported when it is lowered, not of a run, so the
interpreters are skipped. -/

-- An overrider that extends its generic base only at other type arguments is refused, though its
-- override fits.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: T) opaque { r := d };
}
composite Sub<T> extends Box<int> {
  procedure get(self: Sub<T>, d: int) returns (r: int) opaque { r := d };
//          ^^^ error: dynamic dispatch does not yet support an override in a composite that extends its generic base at other type arguments: 'Sub' extends 'Box<int>', not 'Box<T>'.
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types]
#end

-- So is one that repeats its base's type parameters but extends it at others: `P2<A, B>` extends
-- `Pair<B, A>`.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Pair<A, B> {
  procedure fst(self: Pair<A, B>, a: A) returns (r: A) opaque { r := a };
}
composite P2<A, B> extends Pair<B, A> {
  procedure fst(self: P2<A, B>, a: B) returns (r: B) opaque { r := a };
//          ^^^ error: dynamic dispatch does not yet support an override in a composite that extends its generic base at other type arguments: 'P2' extends 'Pair<B, A>', not 'Pair<A, B>'
}
procedure u() opaque { var p: Pair<int, bool> := new P2<bool, int>; var r: int := p#fst(1) };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- `extends Box<Id<T>>` is not `extends Box<T>`: the alias is not unfolded.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
type Id<X> = X
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: T) opaque ensures r == d { r := d };
}
composite Sub<T> extends Box<Id<T>> {
  procedure get(self: Sub<T>, d: T) returns (r: T) opaque ensures r == d { r := d };
//          ^^^ error: dynamic dispatch does not yet support an override in a composite that extends its generic base at other type arguments: 'Sub' extends 'Box<Id<T>>', not 'Box<T>'
}
procedure main() entry opaque modifies * { var s: Sub<int> := new Sub<int>; var r: int := s#get(5); check r == 5 };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- In a generic `Sub<T>`, a raw `extends Box` extends `Box` at none of its type parameters.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: T) opaque ensures r == d { r := d };
}
composite Sub<T> extends Box {
  procedure get(self: Sub<T>, d: T) returns (r: T) opaque ensures r == d { r := d };
//          ^^^ error: dynamic dispatch does not yet support an override in a composite that extends its generic base at other type arguments: 'Sub' extends 'Box', not 'Box<T>'
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types]
#end

-- An override through a raw `extends` is refused by dispatch: the raw `Box` passes `Unknown`.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: int) opaque { r := 0 };
}
composite Sub extends Box {
  procedure get(self: Sub, d: int) returns (r: int) opaque { r := 1 };
//          ^^^ error: dynamic dispatch does not yet support an override of a generic method whose type parameters differ from the base
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types]
#end

-- A renamed type parameter is reported once, as such, although `SBox` also extends `Box` at `int`.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Box<T> {
  procedure get(self: Box<T>, d: T) returns (r: T) opaque { r := d };
}
composite SBox<U> extends Box<int> {
  procedure get(self: SBox<U>, d: int) returns (r: int) opaque { r := d };
//          ^^^ error: dynamic dispatch does not yet support an override of a generic method whose type parameters differ from the base
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types]
#end

-- A call through a `Box<NullableRef<Dog>>`, whose override dispatch refuses, reports only the
-- refusal.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Animal { var legs: int }
composite Dog extends Animal { }
composite Box<T> {
  procedure put(self: Box<T>, x: T) returns (r: int) opaque ensures r == 0 { r := 0 };
}
composite DB extends Box<NullableRef<Dog>> {
  procedure put(self: DB, x: Dog) returns (r: int) opaque ensures r == 0 { var l: int := x#legs; r := l - l };
//          ^^^ error: dynamic dispatch does not yet support an override of a generic method whose type parameters differ from the base: 'DB' declares type parameters [] but the overridden generic 'Box' declares [T]
}
procedure main() opaque modifies * { var b: Box<NullableRef<Dog>> := new DB; var r: int := b#put(Null()); check r == 0 };
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- Where `Box`'s contract quantifies over `T`, the refusal is still the only diagnostic: no
-- refinement check is built for an override that dispatch refuses.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Box<T> {
  var v: T
  procedure get(self: Box<T>, d: T) returns (r: int) opaque ensures exists(t: T) => t == self#v { r := 0 };
}
composite Sub<T> extends Box<int> {
  procedure get(self: Sub<T>, d: int) returns (r: int) opaque ensures r == d { r := d };
//          ^^^ error: dynamic dispatch does not yet support an override in a composite that extends its generic base at other type arguments: 'Sub' extends 'Box<int>', not 'Box<T>'
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- So for `IntBox extends Box<int>`, which declares no type parameters.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Box<T> {
  var v: T
  procedure get(self: Box<T>, d: T) returns (r: int) opaque ensures exists(t: T) => t == self#v { r := 0 };
}
composite IntBox extends Box<int> {
  procedure get(self: IntBox, d: int) returns (r: int) opaque ensures r == d { r := d };
//          ^^^ error: dynamic dispatch does not yet support an override of a generic method whose type parameters differ from the base: 'IntBox' declares type parameters [] but the overridden generic 'Box' declares [T]
}
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end
