/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-!
## An inout output may be assigned to any target

An inout parameter is declared by giving an input and an output the same name. Call
arguments are passed by value and the outputs are assigned to the targets by position,
so the target at an inout position need not be the variable passed as the argument.
`assign t, u := f(x)` sets `t` and `u` and leaves `x` unchanged, and
`assign a, x := f(x)` sets `a` from the inout output and `x` from the ordinary one.

The same holds where an earlier pass picks the targets: `ContractPass` binds each output
of a call with a postcondition to a fresh temp, and `EliminateExceptions` binds a
throwing call's inout outputs alongside its `Result`.
-/

#guard_msgs (drop info) in
#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure f(x: int) returns (x: int, a: int)
  opaque
  ensures x == 5 && a == 7
{
  x := 5;
  a := 7
};
procedure otherTarget()
  entry
  opaque
{
  var x: int := 1;
  var t: int := 0;
  var u: int := 0;
  assign t, u := f(x);
  check t == 5;
  check u == 7;
  check x == 1;
  check false
//^^^^^^^^^^^ error: assertion does not hold
};
procedure swappedTargets()
  entry
  opaque
{
  var x: int := 1;
  var a: int := 0;
  assign a, x := f(x);
  check a == 5;
  check x == 7;
  check false
//^^^^^^^^^^^ error: assertion does not hold
};
procedure declaredTargets()
  entry
  opaque
{
  var x: int := 1;
  assign var t: int, var u: int := f(x);
  check t == 5 && u == 7 && x == 1
};
procedure sameTarget()
  entry
  opaque
{
  var x: int := 1;
  var u: int := 0;
  assign x, u := f(x);
  check x == 5 && u == 7
};
// current cortex-verify: missing L20 error: assertion does not hold
// current cortex-verify: missing L32 error: assertion does not hold
// current cortex-verify: extra L20 error: assertion could not be proved
// current cortex-verify: extra L32 error: assertion could not be proved
#end

#guard_msgs (drop info) in
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite E {}
procedure g(x: int) returns (x: int)
  opaque
  ensures x == 5
{
  x := 5
};
procedure h(x: int) returns (x: int)
  throws (e: E)
  opaque
  ensures x == 5
{
  x := 5
};
procedure expressionPosition()
  entry
  opaque
{
  var x: int := 1;
  var z: int := g(x) + 1;
  check z == 6 && x == 1
};
procedure throwingCallee()
  entry
  opaque
{
  var x: int := 1;
  var t: int := 0;
  try {
    assign t := h(x)
  } catch e {
    t := 5
  };
  check t == 5 && x == 1
};
#end

#guard_msgs (drop info) in
#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure idp<T>(x: T) returns (x: T)
  opaque
  ensures x == old(x)
{
};
procedure genericCallee()
  entry
  opaque
{
  var x: int := 1;
  var b: bool := true;
  var t: int := 0;
  var c: bool := false;
  assign t := idp(x);
  assign c := idp(b);
  check t == 1 && c;
  check false
//^^^^^^^^^^^ error: assertion does not hold
};
// current cortex-verify: fails Cortex lowering failed: CheckerInputs: a variable is declared at a type with a type variable
// current cortex-interpret: fails 'genericCallee': the nondeterministic-choice oracle was exhausted (diagnostics: [the interpreter fails here: the nondeterministic-choice oracle was exhausted])
// current cortex-cfg: fails translation to Core with CFG bodies failed: CheckerInputs: a variable is declared at a type with a type variable
#end

#guard_msgs (drop info) in
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite E {}
procedure h(x: int) returns (x: int)
  throws (e: E)
  opaque
  modifies *
{
  x := 9;
  var e: E := new E;
  throw e
};
procedure throwLeavesOtherTarget()
  entry
  opaque
  modifies *
{
  var x: int := 1;
  var t: int := 0;
  try { assign t := h(x) } catch e { check t == 0 };
  check x == 1
};
procedure throwLeavesInPlaceTarget()
  entry
  opaque
  modifies *
{
  var x: int := 1;
  try { assign x := h(x) } catch e { check x == 1 }
};
#end
