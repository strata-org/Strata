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
procedure fooReassign(): int
  opaque // required because we don't yet support destructive assignment in transparent bodies
{
  var x: int := 0;
  x := x + 1;
  check x == 1;
  x := x + 1;
  x
};

procedure fooSingleAssign(): int
{
  var x: int := 0;
  var x2: int := x + 1;
  var x3: int := x2 + 1;
  return x3
};

procedure fooProof()
  entry
  opaque
{
  var x: int := fooReassign();
  var y: int := fooSingleAssign()
// The following assertions fails while it should succeed,
// because we don't yet support making fooReassign transparent
//  assert x == y;
};

procedure aFunction(x: int): int
{
  return x
};

procedure aFunctionCaller()
  entry
  opaque
{
  var x: int := aFunction(3);
  check x == 3
};
#end

/-! Multi-argument and nested procedure calls with boolean return values.

    The helper procedures are transparent (no `opaque`) so the verifier sees the
    bodies and can prove the call-site assertions, matching what the interpreters
    compute concretely. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure idBool(b: bool) returns (r: bool)
{ return b };

procedure myAnd(a: bool, b: bool) returns (r: bool)
{ return a & b };

procedure check3(a: bool, b: bool, c: bool) returns (r: bool)
{ return a & b & !c };

procedure myNot(b: bool) returns (r: bool)
{ return !b };

procedure myNand(a: bool, b: bool) returns (r: bool)
{ return myNot(a & b) };

procedure boolCallsOK()
  entry
  opaque
{
  var t: bool := true;
  var f: bool := false;

  check idBool(t) == true;
  check myAnd(t, t) == true;
  check myAnd(t, f) == false;
  check check3(t, t, f) == true;
  check myNand(t, t) == false;
  check myNand(t, f) == true
};
#end

/-! An output that is also an input is an in-out parameter: it starts with the
argument's value. Run by the Laurel interpreter only. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure inc(x: int) returns (x: int)
  opaque
{
  x := x + 1
};

procedure main()
  entry
  opaque
{
  var y: int := 4;
  y := inc(y);
  check y == 5
};
#end

/-! The Laurel interpreter runs a program only once it resolves, as the Core
interpreter does: without resolution an overloaded call cannot be bound to its
overload. -/

/-- error: laurel-interpret: resolution failed: #[Resolution failed: 'undefinedThing' is not defined]
-/
#guard_msgs in
#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure f(x: int): int { return x + 1 };
procedure f(x: bool): bool { return !x };

procedure broken()
  opaque
{
  var z: int := undefinedThing
//              ^^^^^^^^^^^^^^ error: 'undefinedThing' is not defined
};

procedure main()
  entry
  opaque
{
  var a: int := f(1);
  check a == 2
};
// current cortex-verify: fails Laurel resolution failed: [Resolution failed: 'undefinedThing' is not defined]
// current cortex-interpret: fails Laurel resolution failed: [Resolution failed: 'undefinedThing' is not defined]
#end

/-! An output the body never assigns, a field never written and a declared local
never assigned each hold an arbitrary but fixed value, which can be computed with.
The Laurel interpreter starts each at its type's default; the Core interpreter
does not reduce an assertion over an unconstrained value, so it does not run this
block. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
composite Box {
  var v: int
}

procedure unassigned() returns (r: int)
  opaque
{
  check true
};

procedure main()
  entry
  opaque
  modifies *
{
  var x: int := unassigned();
  check x + 0 == x;
  var b: Box := new Box;
  var f: int := b#v;
  check f == b#v;
  var d: int;
  check d == d
};
#end

/-! An unassigned local or field of a constrained type satisfies its constraint: the
Laurel interpreter starts it at the type's witness, not at the base type's zero.
The Core interpreter does not reduce an assertion over an unconstrained value, so it
does not run this block. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
composite PosBox {
  var v: pos
}

procedure unassignedConstrained()
  entry
  opaque
  modifies *
{
  var q: pos;
  check q > 0;
  var b: PosBox := new PosBox;
  check b#v > 0
};
#end

/-! A negative witness, integer or real, is the starting value too. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
constrained negInt = x: int where x < 0 witness -2
constrained negReal = x: real where x < 0.0 witness -1.5

procedure unassignedNegative()
  entry
  opaque
{
  var i: negInt;
  check i < 0;
  var r: negReal;
  check r < 0.0
};
// current cortex-interpret: fails 'unassignedNegative': an expression did not evaluate (diagnostics: [])
#end

/-! A witness need not be a literal: it is evaluated before the entry runs. The
Core interpreter does not reduce an assertion over such a value. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
constrained two = x: int where x > 1 witness 1 + 1

procedure unassignedComputedWitness()
  entry
  opaque
{
  var i: two;
  check i > 1
};
#end

/-! A witness is checked against its type's constraint whether or not the type is
used, and a partial operation in it is reported at the witness, as the verifier
reports both. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
constrained bad = x: int where x > 0 witness 1 / 0
//                                           ^^^^^ error: divisor is non-zero does not hold
//                                           ^^^^^ error: assertion does not hold
procedure main()
  entry
  opaque
{
  var y: int := 1;
  check y == 1
};
// current cortex-verify: missing L2 error: divisor is non-zero does not hold
// current cortex-verify: missing L2 error: assertion does not hold
// current cortex-interpret: missing L2 error: divisor is non-zero does not hold
// current cortex-interpret: missing L2 error: assertion does not hold
#end

/-! A witness the interpreter cannot evaluate, because it calls an external procedure
or throws, is reported at the witness and leaves its type without a starting value; a
run that never uses the type carries on. The verifier rejects or cannot prove these
witnesses, so only the Laurel interpreter runs these blocks. A witness that does not
terminate runs the interpreter out of fuel, as any other non-terminating code does. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure mk() returns (r: int) external;
procedure thr() returns (r: int) throws (e: int) opaque { throw 1 };
constrained ext = x: int where x > 0 witness mk()
//                                           ^^^^ error: witness of 'ext' could not be evaluated
constrained thrown = x: int where x > 0 witness thr()
//                                              ^^^^^ error: witness of 'thrown' could not be evaluated
procedure main()
  entry
  opaque
{
  var y: int := 1;
  check y == 1
};
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support a non-composite thrown value, Cortex does not support a non-composite throws type]
#end

/-! A witness that does not terminate runs the whole program out of fuel before `main`
starts, even though `main` never uses the type. -/

/-- error: out of fuel
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure lp() returns (r: int) { var i: int := 0; while (true) invariant true { i := i + 1 }; return i };
constrained diverges = x: int where x > 0 witness lp()
procedure main()
  entry
  opaque
{
  var y: int := 1;
  check y == 1
};
#end

/-! Declaring a variable of such a type is an error, since it has no value to start
at. -/

/-- error: 'i' has no starting value: the witness of 'ext' could not be evaluated
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure mk() returns (r: int) external;
constrained ext = x: int where x > 0 witness mk()
//                                           ^^^^ error: witness of 'ext' could not be evaluated
procedure main()
  entry
  opaque
{
  var i: ext;
  var j: int := i + 1
};
// current cortex-interpret: missing L3 error: witness of 'ext' could not be evaluated
#end

/-! A witness is checked against the constraint of every constrained type it refines,
not only its own. -/

#eval testLaurelExecution { skipCoreInterpreter := true } <|
#strata
program Laurel;
constrained big = x: int where x > 5 witness 6
constrained small = y: big where y > 0 witness 1
//                                             ^ error: assertion does not hold
procedure main()
  entry
  opaque
{
  var y: int := 1;
  check y == 1
};
// current cortex-verify: missing L3 error: assertion does not hold
// current cortex-interpret: missing L3 error: assertion does not hold
#end

/-! A file-scope initialiser's failure is reported at the initialiser, not at a
witness evaluated before it. The verifier does not check a file-scope initialiser's
preconditions, so only the Laurel interpreter runs this block. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
constrained pos = x: int where x > 0 witness 1
var g: int := 1 / 0
//            ^^^^^ error: divisor is non-zero does not hold
procedure main()
  entry
  opaque
{
  var y: int := 1;
  check y == 1
};
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support an initializer of the global 'g' that reads the heap, calls a procedure or tests a type]
#end

/-! A precondition of an operator is reported at the caller's statement even when an
operand is itself a call. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure zero() returns (r: int)
  opaque
  ensures r == 0
{
  var t: int := 0;
  r := t
};

procedure main()
  entry
  opaque
{
  var z: int := 10 / zero()
//              ^^^^^^^^^^^ error: divisor is non-zero does not hold
};
// current cortex-verify: missing L14 error: divisor is non-zero does not hold
// current cortex-verify: extra L14 error: divisor is non-zero could not be proved
#end

/-! The Laurel interpreter refuses a call to a procedure with no implementation that could
change something: an output (an in-out one included), a `modifies` target, a written global,
or whether it throws. Each assertion below would pass if the interpreter guessed instead (a
default output, the argument for an in-out one, the heap and globals left as they were, no
throw), and the verifier rejects each. -/

/-- error: procedure 'positive' has no implementation, so its output 'r' is undetermined
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure positive() returns (r: int) opaque ensures r > 0;
procedure main() entry opaque { check positive() == 0 };
// current cortex-interpret: fails 'main': a call to 'positive', which has no body to run (diagnostics: [the interpreter fails here: a call to 'positive', which has no body to run])
#end

/-- error: procedure 'bump' has no implementation, so its output 'x' is undetermined
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure bump(x: int) returns (x: int) opaque ensures x == old(x) + 1;
procedure main() entry opaque {
  var y: int := 7;
  y := bump(y);
  check y == 7
};
// current cortex-interpret: fails 'main': a call to 'bump', which has no body to run (diagnostics: [the interpreter fails here: a call to 'bump', which has no body to run])
#end

/-- error: procedure 'clear' has no implementation, so the state its `modifies` clause names is undetermined
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
composite Box { var v: int }
procedure clear(b: Box) opaque modifies b;
procedure main() entry opaque modifies * {
  var b: Box := new Box;
  b#v := 1;
  clear(b);
  check b#v == 1
};
// current cortex-interpret: fails 'main': a call to 'clear', which has no body to run (diagnostics: [the interpreter fails here: a call to 'clear', which has no body to run])
#end

/-- error: procedure 'clobber' has no implementation, so the global 'g' it writes is undetermined
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
var g: int := 0
procedure clobber() opaque writes g;
procedure main() entry opaque {
  var before: int := g;
  clobber();
  check g == before
};
// current cortex-interpret: fails 'main': a call to 'clobber', which has no body to run (diagnostics: [the interpreter fails here: a call to 'clobber', which has no body to run])
#end

/-- error: procedure 'mayThrow' has no implementation, so whether it throws is undetermined
-/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
composite E {}
procedure mayThrow() throws (e: E) opaque;
procedure main() entry opaque {
  var out: int := 0;
  try { mayThrow(); out := 1 } catch c { out := 99 };
  check out == 1
};
// current cortex-interpret: fails 'main': a call to 'mayThrow', which has no body to run (diagnostics: [the interpreter fails here: a call to 'mayThrow', which has no body to run])
#end

/-! A call that can change nothing, such as one that only reads a global, still runs. -/

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
var g: int := 0
procedure peek() opaque reads g;
procedure main() entry opaque { peek() };
// current cortex-interpret: fails 'main': a call to 'peek', which has no body to run (diagnostics: [the interpreter fails here: a call to 'peek', which has no body to run])
#end
