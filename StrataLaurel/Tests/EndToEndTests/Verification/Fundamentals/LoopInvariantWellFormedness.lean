/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Loop invariant well-formedness

A loop invariant is assumed and re-asserted at the loop head, over the
loop-carried variables on an arbitrary iteration, so its well-formedness is
established at that state rather than in the loop's pre-state — where more is
known and the obligation can be vacuously discharged.

The `LoopInvariantWellFormedness` pass emits, as the first statement of each loop header with invariants,
`if * { assume each invariant in order; assume false }`. The loop cut havocs the
loop's modified variables before the header, so lowering those assumed invariants
produces the well-formedness obligations (precondition asserts for calls,
definedness asserts for partial operations) at the loop-head state.

This happens in Laurel rather than Core: a Core loop invariant is a plain
expression and cannot carry the `assert callee$pre_i(args)` a call's check
requires.

These cases are **verifier-only**, so they live here rather than under
`Execution/` and run through `testLaurelVerification` (verification only). Each obligation is about the *symbolic*
loop-head state, where the loop cut has havoc'd the loop-carried variables. The interpreter
walks one concrete path on which those variables hold specific values (`d == 1`
on the first iteration), so it never reaches the state that violates the
precondition and cannot reproduce these diagnostics. See the wording and
strictness notes on `testLaurelVerification` / `testLaurelExecution` in `StrataTest/Util/TestLaurel.lean`.

For the interpretable counterpart — an ordinary loop whose verification the
emitted block leaves undisturbed — see
`Execution/StmtExpr/Stmt/LoopInvariantWellFormedness.lean`.
-/

/-! ## A call in an invariant has its precondition checked at the loop head

`d` is havoc'd at the loop head, so `pureDiv`'s `y != 0` cannot be discharged
there and the verifier reports the precondition failure against the call.

Two diagnostics land on the invariant, at different spans. The narrower one
covers the call and is the well-formedness failure this pass exists to surface.
The wider one covers the whole invariant: with its call's precondition
unproven, `pureDiv(10, d)` is an uninterpreted application, so the invariant
itself cannot be proved at the loop head either. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure callInInvariantUnchecked() entry opaque {
  var d: int := 1;
  var i: int := 0;
  while (i < 10)
    invariant pureDiv(10, d) >= 0
//            ^^^^^^^^^^^^^^ error: precondition could not be proved
//            ^^^^^^^^^^^^^^^^^^^ error: loop invariant 0 maintained could not be proved
  {
    d := d + 1;
    i := i + 1
  }
};
// current cortex-verify: missing L13 error: precondition could not be proved
// current cortex-verify: missing L13 error: loop invariant 0 maintained could not be proved
// current cortex-verify: extra L13 error: precondition of a call in a contract could not be proved
#end

/-! ## Well-formedness obligations chain across invariants

Each invariant is assumed after its own checks, so `d > 0` is available when
`pureDiv(10, d)`'s precondition is checked and the obligation is discharged. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure chainedInvariants() entry opaque {
  var d: int := 1;
  var i: int := 0;
  while (i < 10)
    invariant d > 0
    invariant pureDiv(10, d) >= 0
  {
    d := d + 1;
    i := i + 1
  }
};
#end

/-! ## The pre-state does not discharge a loop-head obligation

`d` is `1` before the loop and decreases toward `0` across iterations. The
obligation holds in the pre-state but not at the loop head, where `d` is havoc'd,
so checking it at the loop head is what surfaces the failure. As above, the
unproven precondition also leaves the invariant itself unprovable. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure preStateIsNotEnough() entry opaque {
  var d: int := 1;
  var i: int := 0;
  while (i < 10)
    invariant pureDiv(10, d) >= 0
//            ^^^^^^^^^^^^^^ error: precondition could not be proved
//            ^^^^^^^^^^^^^^^^^^^ error: loop invariant 0 maintained could not be proved
  {
    d := d - 1;
    i := i + 1
  }
};
// current cortex-verify: missing L13 error: precondition could not be proved
// current cortex-verify: missing L13 error: loop invariant 0 maintained could not be proved
// current cortex-verify: extra L13 error: precondition of a call in a contract could not be proved
#end

/-! ## A quantifier in an invariant keeps its call's obligation

The contract pass injects `pureDiv`'s precondition assert inside the
quantifier's body, and the transparency pass must strip it from the invariant
— a proof block is a block expression with uninitialized declarations, which
nothing lowers in a spec position. The obligation is not lost: the
well-formedness block planted in the loop header carries the same assert in
statement position, so unguarded it fails at the loop head, and guarded by a
preceding invariant it is discharged and the loop verifies. The quantifier's
goal is reflexive on purpose -- the invariant itself is trivially provable, so
the precondition obligation is the only thing each case can fail on. Before the
transparency pass learned to keep loop spec positions pure, both of these
programs were refused with "local variables must have initializers in
transparent bodies or contracts". -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure quantifiedCallInInvariantUnchecked() entry opaque {
  var d: int := 1;
  var i: int := 0;
  while (i < 10)
    invariant forall(k: int) => 0 <= k ==> pureDiv(k, d) == pureDiv(k, d)
//                                         ^^^^^^^^^^^^^ error: precondition could not be proved
//                                                          ^^^^^^^^^^^^^ error: precondition could not be proved
  {
    d := d - 1;
    i := i + 1
  }
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of 'pureDiv', which has preconditions, under a quantifier in a contract]
#end

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure quantifiedCallInInvariantChecked() entry opaque {
  var d: int := 1;
  var i: int := 0;
  while (i < 10)
    invariant d > 0
    invariant forall(k: int) => 0 <= k ==> pureDiv(k, d) == pureDiv(k, d)
  {
    d := d + 1;
    i := i + 1
  }
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a call of 'pureDiv', which has preconditions, under a quantifier in a contract]
#end

/-! ## A loop closed by a later sibling's `goto` checks well-formedness at the loop head

The loop is the header block and the sibling statements up to the one that jumps back to it,
so `d`, assigned in a sibling, is loop-carried state, arbitrary at the loop head like the `d` of
the `while` above. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure siblingGotoLoop() entry opaque {
  var d: int := 1;
  var i: int := 0;
  { } head
    invariant pureDiv(10, d) >= 0
//            ^^^^^^^^^^^^^^ error: precondition could not be proved
//            ^^^^^^^^^^^^^^^^^^^ error: loop invariant 0 maintained could not be proved
  ;
  {
    d := d - 1;
    i := i + 1;
    if (i < 10) then { goto head }
  } tail
};
// current cortex-verify: missing L13 error: precondition could not be proved
// current cortex-verify: missing L13 error: loop invariant 0 maintained could not be proved
// current cortex-verify: extra L13 error: precondition of a call in a contract could not be proved
#end

/-! ## A header entered only by a jump keeps its well-formedness check

The header follows a `goto` to itself, so a well-formedness block placed before it would be dead
code. The block is the first statement of the header, so it is reachable and its obligations are
checked. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure jumpedHeader() opaque {
  var d: int := 1;
  var i: int := 0;
  goto head;
  { } head
    invariant pureDiv(10, d) >= 0
//            ^^^^^^^^^^^^^^ error: precondition could not be proved
//            ^^^^^^^^^^^^^^^^^^^ error: loop invariant 0 maintained could not be proved
  ;
  {
    d := d - 1;
    i := i + 1;
    if (i < 10) then { goto head }
  } tail
};
// current cortex-verify: missing L14 error: precondition could not be proved
// current cortex-verify: missing L14 error: loop invariant 0 maintained could not be proved
// current cortex-verify: extra L14 error: precondition of a call in a contract could not be proved
#end

/-! ## A header nested in a block is closed by a `goto` after the block

The loop is the header, the statements that follow it inside its block, and the statements up to
the one that jumps back, so `d`, assigned after the block, is loop-carried state. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure pureDiv(x: int, y: int): int
  requires y != 0
{
  return x / y
};

procedure nestedHeaderLoop() entry opaque {
  var d: int := 1;
  var i: int := 0;
  {
    { } head
      invariant pureDiv(10, d) >= 0
//              ^^^^^^^^^^^^^^ error: precondition could not be proved
//              ^^^^^^^^^^^^^^^^^^^ error: loop invariant 0 maintained could not be proved
    ;
    i := i + 1
  } outer;
  d := d - 1;
  if (i < 10) then { goto head }
};
// current cortex-verify: missing L14 error: precondition could not be proved
// current cortex-verify: missing L14 error: loop invariant 0 maintained could not be proved
// current cortex-verify: extra L14 error: precondition of a call in a contract could not be proved
#end

/-! ## Loop labels are local to a procedure

Two procedures close a loop labelled `head` with a later sibling's `goto`. Each loop is
resolved within its own procedure: `d`, which only `first` declares, plays no part in the loop
of `second`, and both loops verify. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure first() entry opaque {
  var d: int := 1;
  var i: int := 0;
  { } head
    invariant i >= 0
  ;
  {
    d := d + 1;
    i := i + 1;
    if (i < 10) then { goto head }
  } tail
};

procedure second() entry opaque {
  var k: int := 0;
  { } head
    invariant k >= 0
  ;
  {
    k := k + 1;
    if (k < 10) then { goto head }
  } tail
};
#end

/-! ## A variable assigned after the loop's last back jump is not loop-modified

`z` is assigned only after the `goto bb1` that closes the loop, so it is not part of the loop
and must not be treated as loop-modified: its `0` survives the loop and the assertion holds. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure single() opaque {
  var x: int := 0;
  var z: int := 0;
  { } bb1
    invariant 0 <= x && x <= 10;
  {
    x := x + 1;
    if (x < 10) then { goto bb1 };
    if (x > 100) then { z := 1 };
    check z == 0
  } bb2
};
#end

/-! ## A nested loop's variable assigned after its last back jump is not loop-modified

The inner loop at `bb6` is closed by `goto bb6`; `i` is assigned only after that jump, so it is
not modified by the inner loop and must not be treated as such, and the program verifies. -/

#eval testLaurelVerification <|
#strata
program Laurel;

procedure flat() opaque {
  var i: int := 0;
  var j: int := 0;
  { j := 0 } bb1 invariant 0 <= i && i <= 2;
  { if (!(i == 2)) then { goto bb12 };
    goto bb14 } bb6 invariant 0 <= j && j <= 5;
  {
    j := j + 1;
    if (!(j >= 3)) then { goto bb6 };
    i := i + 1;
    if (!(i >= 100)) then { goto bb1 }
  } bb12;
  { check i == 2 } bb14
};
#end
