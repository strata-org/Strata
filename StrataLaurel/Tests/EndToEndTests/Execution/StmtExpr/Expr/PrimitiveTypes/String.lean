/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testStringKO()
  returns (result: string)
  entry
  opaque
{
  var message: string := "Hello";
  check(message == "Hell");
//^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold

  return message
};

procedure testStringOK()
returns (result: string)
  entry
  opaque
{
  var message: string := "Hello";
  check(message == "Hello");

  return message
};

procedure testStringLiteralConcatOK()
  entry
  opaque
{
  var result: string := "a" ^ "b";
  check(result == "ab")
};

procedure testStringLiteralConcatKO()
  entry
  opaque
{
  var result: string := "a" ^ "b";
  check(result == "cd")
//^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure testStringVarConcatOK()
  entry
  opaque
{
  var x: string := "Hello";
  var result: string := x ^ " World";
  check(result == "Hello World")
};

procedure testStringVarConcatKO()
  entry
  opaque
{
  var x: string := "Hello";
  var result: string := x ^ " World";
  check(result == "Goodbye")
//^^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ## Ordering (`<`, `<=`, `>`, `>=`) under concrete execution.

The prelude's `string` comparison overloads lower to Core's `Str.Lt`/`Str.Le`
(`CoreDefinitionsForLaurel.lean`). Those two carry a concrete evaluator, so the
INTERPRETER can reduce them. These blocks guard that evaluator and check the same
comparisons with the verifier, so the two have to agree.

The evaluator is the lexicographic order over CODE POINTS, matching the SMT
`str.<` the verifier uses. The non-ASCII pair that would distinguish a code-point
order from a byte order is pinned on the INTERPRETER ONLY, at the end of this
file: a non-ASCII literal cannot reach the solver at all today (it is emitted raw
and the solver rejects it as a non-printable character in a string literal), which
is a pre-existing limitation of the SMT string-literal emitter and not of these
operators.

These blocks run on the verifier and on both interpreters; the standalone Laurel
interpreter compares strings by code point too. -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testStringOrderingOK()
  entry
  opaque
{
  var a: string := "apple";
  var b: string := "banana";
  check(a < b);
  check(a <= b);
  check(b > a);
  check(b >= a);
  check(a <= a);
  check(a >= a)
};

procedure testStringOrderingPrefixOK()
  entry
  opaque
{
  var a: string := "ab";
  var b: string := "abc";
  check(a < b);
  check(!(b < a))
};

procedure testStringOrderingCaseOK()
  entry
  opaque
{
  var a: string := "Zebra";
  var b: string := "apple";
  check(a < b)
};

procedure testStringOrderingKO()
  entry
  opaque
{
  var a: string := "apple";
  var b: string := "banana";
  check(b < a)
//^^^^^^^^^^^^ error: assertion does not hold
};

procedure testStringOrderingStrictKO()
  entry
  opaque
{
  var a: string := "apple";
  check(a < a)
//^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! ### Non-ASCII ordering — INTERPRETER ONLY.

`skipVerification := true` is required because the two literals below are not
ASCII, and the SMT emitter writes them raw, so the solver rejects the query
outright (`Non-printable character in string literal`) — a pre-existing emitter
limitation, reproducible on a plain `assert a != "héllo"` with a symbolic `a` and
unrelated to ordering. Dropping the skip turns these into `strata-bug` diagnostics
rather than verdicts.

What this block buys that no ASCII pair can: `"hello" < "héllo"` holds under the
CODE-POINT order the evaluator implements. `é` is U+00E9, which is above `e`
(U+0065) as a code point and whose UTF-8 encoding also begins `0xC3`, so the two
orders agree here; what the block excludes is a *case-* or *locale-folding*
comparison, under which the pair would compare on `hello`/`hllo` and flip. -/

#eval testLaurelExecution { skipVerification := true, skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testStringOrderingNonAsciiInterpretOnly()
  entry
  opaque
{
  var a: string := "hello";
  var b: string := "héllo";
  check(a < b);
  check(b > a);
  check(!(b < a))
};
#end


#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure testStringPrimitivesOK()
  entry
  opaque
{
  var s: string := "hello";
  check($strLength(s) == 5);
  check($strAt(s, 1) == "e");
  check($strAt(s, 5) == "");
  check($strToCode($strAt(s, 0)) == 104);
  check($strToCode(s) == -1);
  check($strFromCode(104) ^ $strAt(s, 4) == "ho");
  check($strFromInt(42) == "42");
  check($strFromInt(-1) == "")
};

procedure testStringLengthKO()
  entry
  opaque
{
  var s: string := "hello";
  check($strLength(s) == 4)
//^^^^^^^^^^^^^^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-- error: No ExternalBackend support for calling external procedure '$strFromCode' -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipCortexInterpreter := true } <|
#strata
program Laurel;
procedure testStringFromCodeSurrogate()
  entry
  opaque
{
  var c: int := 55296;
  check($strLength($strFromCode(c)) == 1)
};
#end

/-! ### A literal outside SMT-LIB's alphabet

A Laurel string is a Core string, an SMT-LIB string, which has no code point at or above U+30000
(here U+30000 itself, a CJK ideograph), so translation to Core refuses such a literal. -/

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure outsideAlphabet()
  opaque
{
  var s: string := "a𰀀b";
//                 ^^^^^ not-yet-implemented: string literals with a code point at or above U+30000 are not supported: Core's strings are SMT-LIB strings
  check(s == s)
};
// current cortex-verify: fails Laurel to Cortex translation failed: [string literals with a code point at or above U+30000 are not supported: Core's strings are SMT-LIB strings]
#end
