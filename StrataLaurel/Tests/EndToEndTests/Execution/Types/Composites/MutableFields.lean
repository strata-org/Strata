/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite Container {
  var intValue: int // var indicates mutable field
  var realValue: real
  var boolValue: bool
  var stringValue: string
}

procedure newsAreNotEqual()
  entry
  opaque
  modifies *
{
  var c: Container := new Container;
  var d: Container := new Container;
  check c != d
};

procedure simpleAssign()
  entry
  opaque
  modifies *
{
  var c: Container := new Container;
  var iv: int := c#intValue;
  var rv: real := c#realValue;
  var boolVar: bool := c#boolValue;
  var sv: string := c#stringValue;

  c#intValue := 2;
  c#realValue := 3.0;
  c#boolValue := true;
  c#stringValue := "hello";

  check c#intValue == 2;
  check c#realValue == 3.0;
  check c#boolValue == true;
  check c#stringValue == "hello"
};

procedure updatesAndAliasing()
  entry
  opaque
  modifies *
{
  var c: Container := new Container;
  var d: Container := new Container;

  // A field starts unspecified, so give both a value before reading them.
  c#intValue := 10;
  d#intValue := 20;

  var initialCValue: int := c#intValue;
  var initialDValue: int := d#intValue;
  d#intValue := d#intValue + 1;
  check initialCValue == c#intValue;
  c#intValue := c#intValue + 1;
  check initialCValue + 1 == c#intValue;
  check initialDValue + 1 == d#intValue;

  var dAlias: Container := d;
  dAlias#intValue := dAlias#intValue + 1;
  check dAlias#intValue == d#intValue
};

procedure subsequentHeapMutations()
  entry
  opaque
  modifies *
{
  var c: Container := new Container;

  // The additional parenthesis on the next line are needed to let the parser succeed. Joe, any idea why this is needed?
  var sum: int := ((c#intValue := 1) + c#intValue) + (c#intValue := 2);
  check sum == 4
};

procedure implicitEquality()
  entry
  opaque
  modifies *
{
  var c: Container := new Container;
  var d: Container := new Container;
  c#intValue := 1;
  d#intValue := 2;
  if c#intValue == d#intValue then {
    check c == d
  } else {
    // Somehow we can't prove this here
    // assert c != d;
  }
};

procedure useBool() returns (r: bool)
  entry
  opaque
  modifies *
{
  var c: Container := new Container;
  r := c#boolValue
};

composite SameFieldName {
  var intValue: bool
}

procedure sameFieldNameDifferentType()
  entry
  opaque
  modifies *
{
  var a: Container := new Container;
  var b: SameFieldName := new SameFieldName;
  a#intValue := 1;
  b#intValue := true;

  check a#intValue == 1;
  check b#intValue
};

datatype Color {
  Red(),
  Green(),
  Blue()
}

composite Pixel {
  var x: int
  var color: Color
}

procedure datatypeField()
  entry
  opaque
  modifies *
{
  var p: Pixel := new Pixel;
  p#color := Red();
  check Color..isRed(p#color);
  p#color := Blue();
  check Color..isBlue(p#color);
  check !Color..isRed(p#color)
};

// Following test-cases can't be run because Core procedures are not transparent.
// procedure modifiesFirst(c: Container, d: Container) returns (x: int) {
//  c#intValue := 3;
//  3
// }

// procedure caller() {
//   var c: Container := new Container;
//   var d: Container := new Container;
//   assume d#intValue == 1;
//   var x: int := modifiesFirst(c, d);
//   assert d#intValue == 1;
// }

// procedure allowHeapMutatingCallerInExpression() {
//   var c: Container := new Container;
//   var d: Container := new Container;
//   assume d#intValue == 1;
//   var x: int := modifiesFirst(c, d) + 1;
//   assert d#intValue == 1;
//   assert x == 4;
// }

// The three procedures below call `modifyHeapAndReturnMultiple`, which is bodiless. They
// stay verification-only; the rest of the file is `entry`.
procedure modifyHeapAndReturnMultiple(c: Container) returns (x: int, y: int, z: int)
  opaque
  ensures x == 1 && y == 2 && z == 3
  modifies c
;

procedure heapModifyingMultipleReturnCaller()
  opaque
{
  var c: Container := new Container;
  var y: int;
  assign var x: int, y, var z: int := modifyHeapAndReturnMultiple(c);
  check x == 1;
  check y == 2;
  check z == 3
};

procedure fieldAssignsFromHeapModifyingMultipleReturnCaller()
  opaque
{
  var c: Container := new Container;
  var y: int;
  assign var w: int, y, var z: int := modifyHeapAndReturnMultiple(c);
  c#intValue := w;
  check c#intValue == 1;
  check y == 2;
  check z == 3
};

procedure fieldTargetInMultiAssign()
  opaque
{
  var c: Container := new Container;
  var y: int;
  assign c#intValue, y, var z: int := modifyHeapAndReturnMultiple(c);
  check c#intValue == 1;
  check y == 2;
  check z == 3
};
// current cortex-interpret: fails 'subsequentHeapMutations': an expression did not evaluate (diagnostics: [the interpreter fails here: an expression did not evaluate])
#end

-- A heap of twelve objects: its map literal holds more than `Core.maxLitSize` constants, which
-- the concrete run evaluates all the same (`Core.extendUncapped`).
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite Box {
  var v: int
}
procedure manyBoxes()
  entry
  opaque
  modifies *
{
  var b0: Box := new Box;
  b0#v := 0;
  var b1: Box := new Box;
  b1#v := 1;
  var b2: Box := new Box;
  b2#v := 2;
  var b3: Box := new Box;
  b3#v := 3;
  var b4: Box := new Box;
  b4#v := 4;
  var b5: Box := new Box;
  b5#v := 5;
  var b6: Box := new Box;
  b6#v := 6;
  var b7: Box := new Box;
  b7#v := 7;
  var b8: Box := new Box;
  b8#v := 8;
  var b9: Box := new Box;
  b9#v := 9;
  var b10: Box := new Box;
  b10#v := 10;
  var b11: Box := new Box;
  b11#v := 11;
  assert b0#v == 0;
  assert b11#v == 11
};
#end
