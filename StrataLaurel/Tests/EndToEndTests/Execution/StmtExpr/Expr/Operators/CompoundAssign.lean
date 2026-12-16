/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-!
End-to-end verification of C-style compound assignment (`+=`, `-=`, `*=`,
`/=`, `%=`, and `^=` for string concatenation), on locals (first program) and on composite-type fields
including chained targets (second program), in both statement and expression
positions.

`x op= e` lowers (in `EliminateIncrDecrAndCompoundAssign`) to `x := x op e` and yields the new
value. The accepted element types are per-operator: `+= -= *= /=` work on `int`
and `real`; `%=` is `int`-only; `^=` is `string`-only. (Rejections are covered in
`CompoundAssignTypeRejectionTest.lean`; the `++`/`--`-vs-`+=` real asymmetry is
pinned there too.)

Field targets go through Laurel's heap parameterization: `EliminateIncrDecrAndCompoundAssign`
(pass 1) lowers `(c#n) += e` to `c#n := c#n + e`; `HeapParameterization` (pass 5)
rewrites the field-assign into `$writeValue`/`$heap` local-target sequences, so by the
time `LiftImperativeExpressions` (pass 11) runs every assignment target is a
local. `c#n += e` parses paren-free because `fieldAccess` (prec 95) binds tighter
than `+=` (prec 10).
-/

-- No Core interpreter: real `+=` etc. do not reduce, so `realOperators`' asserts fail with "condition did not reduce to bool".
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
constrained nat = v: int where v >= 0 witness 0
procedure intOperators()
  opaque
{
  var x: int := 10;
  x += 5;
  check x == 15;
  x -= 3;
  check x == 12;
  x *= 2;
  check x == 24;
  x /= 4;
  check x == 6;
  x %= 4;
  check x == 2
};

procedure exprYieldsNewValue()
  opaque
{
  var x: int := 5;
  // Compound assignment in expression position yields the NEW value.
  var y: int := (x += 2);
  check x == 7;
  check y == 7
};

procedure exprYieldsNewValueNonPlus()
  opaque
{
  // The yielded value is the new value for every operator, not just `+=`.
  var x: int := 10;
  var y: int := (x -= 3);
  check x == 7;
  check y == 7;
  var s: string := "a";
  var t: string := (s ^= "b");
  check s == "ab";
  check t == "ab"
};

procedure intDivMod()
  opaque
{
  // Integer `/=` truncates and `%=` is the matching remainder (not exact division).
  var x: int := 7;
  x /= 2;
  check x == 3;
  var w: int := 7;
  w %= 3;
  check w == 1
};

procedure nestedRhs()
  opaque
{
  var x: int := 1;
  var y: int := 10;
  // RHS itself contains a compound assignment; lowered bottom-up.
  x += (y += 1);
  check y == 11;
  check x == 12
};

procedure realOperators()
  opaque
{
  var r: real := 1.5;
  r += 2.5;
  check r == 4.0;
  r -= 1.0;
  check r == 3.0;
  r *= 2.0;
  check r == 6.0;
  r /= 2.0;
  check r == 3.0
};

procedure stringConcat()
  opaque
{
  var s: string := "foo";
  s ^= "bar";
  check s == "foobar"
};

procedure constrainedInt()
  opaque
{
  var n: nat := 3;
  n += 2;
  check n == 5
};

procedure rightAssocChain()
  opaque
{
  // The ops are `rightassoc`, so `a += b += c` groups as `a += (b += c)`.
  var a: int := 1;
  var b: int := 2;
  var c: int := 3;
  a += b += c;
  // b += c : b becomes 5, yields 5; a += 5 : a becomes 6.
  check b == 5;
  check a == 6
};

procedure runAll() entry opaque {
  intOperators();
  exprYieldsNewValue();
  exprYieldsNewValueNonPlus();
  intDivMod();
  nestedRhs();
  realOperators();
  stringConcat();
  constrainedInt();
  rightAssocChain()
};
// current cortex-interpret: fails 'runAll': an expression did not evaluate (diagnostics: [the interpreter fails here: an expression did not evaluate])
#end

-- Compound assignment on composite-type fields, including chained targets.
-- No Core interpreter: real `/=` does not reduce, so `realFieldDiv`'s assert fails with
-- "condition did not reduce to bool".
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
composite Counter {
  var n: int
}

composite Inner {
  var count: int
}

composite Outer {
  var inner: Inner
}

composite RBox {
  var r: real
}

composite SBox {
  var s: string
}

procedure fieldStatement()
  opaque
{
  var c: Counter := new Counter;
  c#n := 10;
  c#n += 5;
  check c#n == 15;
  c#n -= 3;
  check c#n == 12;
  c#n *= 2;
  check c#n == 24
};

procedure fieldInExpression()
  opaque
{
  var c: Counter := new Counter;
  c#n := 5;
  // Yields the NEW field value (7); c#n is updated to 7.
  var y: int := (c#n += 2);
  check c#n == 7;
  check y == 7
};

// Compound assign through a chained field target (`o#inner#count += e`).
procedure chainedFieldStatement()
  opaque
{
  var o: Outer := new Outer;
  var i: Inner := new Inner;
  o#inner := i;
  o#inner#count := 10;
  o#inner#count += 5;
  check o#inner#count == 15
};

procedure chainedFieldInExpression()
  opaque
{
  var o: Outer := new Outer;
  var i: Inner := new Inner;
  o#inner := i;
  o#inner#count := 5;
  var y: int := (o#inner#count += 2);
  check o#inner#count == 7;
  check y == 7
};

// Non-`+=`/`int` operators on field targets: real `/=`, string `^=`, and an
// int field `/=` (whose lowered division-by-zero VC must discharge for a
// constant nonzero divisor). These exercise the field heap-rewrite path for
// the operators the single `c#n += …` cases above don't reach.
procedure realFieldDiv()
  opaque
{
  var b: RBox := new RBox;
  b#r := 6.0;
  b#r /= 2.0;
  check b#r == 3.0
};

procedure stringFieldConcat()
  opaque
{
  var b: SBox := new SBox;
  b#s := "foo";
  b#s ^= "bar";
  check b#s == "foobar"
};

procedure intFieldDiv()
  opaque
{
  var c: Counter := new Counter;
  c#n := 7;
  c#n /= 2;
  check c#n == 3
};

procedure runAll() entry opaque modifies * {
  fieldStatement();
  fieldInExpression();
  chainedFieldStatement();
  chainedFieldInExpression();
  realFieldDiv();
  stringFieldConcat();
  intFieldDiv()
};
// current cortex-interpret: fails 'runAll': an expression did not evaluate (diagnostics: [the interpreter fails here: an expression did not evaluate])
#end

/-! `x /= d` is `x := x / d`, so a zero divisor violates the same precondition. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure divideBy(d: int)
  opaque
{
  var x: int := 10;
  x /= d
//^^^^^^ error: divisor is non-zero does not hold
};

procedure runAll()
  entry
  opaque
{
  divideBy(0)
};
#end

/-! A field target's receiver is evaluated once, before the right-hand side, so an
effectful receiver runs once and a right-hand side that reassigns the receiver's local
does not redirect the write. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
composite Box {
  var f: int
}

procedure receiverReassignedInRhs()
  entry
  opaque
  modifies *
{
  var a: Box := new Box;
  a#f := 0;
  var b: Box := new Box;
  b#f := 100;
  var o: Box := a;
  o#f += { o := b; 1 };
  check a#f == 1;
  check b#f == 100
};

procedure receiverEvaluatedOnce()
  entry
  opaque
  modifies *
{
  var o: Box := new Box;
  o#f := 0;
  var k: int := 0;
  { k := k + 1; o }#f += 1;
  check k == 1;
  var old: int := { k := k + 1; o }#f++;
  check k == 2;
  check old == 1;
  check o#f == 2
};
// current cortex-verify: extra L17 error: assertion does not hold
// current cortex-verify: extra L18 error: assertion does not hold
// current cortex-verify: extra L30 error: assertion does not hold
// current cortex-verify: extra L32 error: assertion does not hold
// current cortex-interpret: extra L17 error: assertion does not hold
// current cortex-interpret: extra L18 error: assertion does not hold
// current cortex-interpret: extra L30 error: assertion does not hold
// current cortex-interpret: extra L32 error: assertion does not hold
#end

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Box {
  var v: int
}
constrained CB = b: Box where b#v >= 0 witness <??>
//                                             ^^^^ error: assertion does not hold

procedure compoundOnViolatedReceiver(c: CB)
  opaque
  modifies *
{
  c#v := 0 - 5;
  c#v += 1;
  check c#v == 0 - 4;
  c#v++;
  check c#v == 0 - 3
};
// current cortex-verify: missing L5 error: assertion does not hold
#end
