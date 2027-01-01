/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Jumps to blocks that do not enclose them

A `goto L` or `exit L` may name any labelled block in a statement position of
the procedure body, not only an enclosing one. The translations to Core and to
Cortex make each jump an edge of a control-flow graph; the Laurel interpreter runs
the jumps directly. Each program below is checked by the verifier and the
interpreters alike. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure forwardToSibling()
  entry
  opaque
{
    var x: int := 0;
    { if (x == 0) then { goto done }; x := 5 } first;
    { x := 7 } skipped;
    { check x == 0 } done
};

procedure loopClosedFromNested()
  entry
  opaque
{
    var i: int := 0;
    var s: int := 0;
    { s := s + 1 } head
      invariant 0 <= i && i <= 3 && s == i;
    {
        { i := i + 1; if (i <= 3) then { goto head } } inner
    } tail;
    check i == 4;
    check s == 4
};

procedure overlappingRanges(p: bool, q: bool)
  opaque
{
    var r: int := 0;
    { if (p) then { goto c }; r := r + 1 } a;
    { if (q) then { goto d }; r := r + 10 } b;
    { r := r + 100 } c;
    { check r == 111 || r == 101 || r == 100 || r == 1 } d
};

procedure runOverlapping()
  entry
  opaque
{
    overlappingRanges(false, false);
    overlappingRanges(false, true);
    overlappingRanges(true, false);
    overlappingRanges(true, true)
};

procedure exitPastSibling()
  entry
  opaque
{
    var x: int := 1;
    { if (x > 0) then { exit second }; x := 2 } first;
    { x := 3 } second;
    check x == 1
};
#end

/-! A wrong assertion after the overlapping jumps fails on both paths: the
interpreters reach it when the second jump skips `r := r + 100`. -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure overlappingRangesWrong(p: bool, q: bool)
  opaque
{
    var r: int := 0;
    { if (p) then { goto c }; r := r + 1 } a;
    { if (q) then { goto d }; r := r + 10 } b;
    { r := r + 100 } c;
    { check r >= 100 } d
//    ^^^^^^^^^^^^^^ error: assertion does not hold
};

procedure runAll()
  entry
  opaque
{
    overlappingRangesWrong(false, true)
};
#end

/-! A loop entered at two blocks is irreducible: the restructuring refuses it
rather than duplicating code. The Laurel interpreter runs it as written. -/

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure irreducible(c: bool)
  opaque
{
    var i: int := 0;
    { if (c) then { goto second } } start;
    { i := i + 1 } first;
    { i := i + 2; if (i < 10) then { goto first } } second
//  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: the jumps in this block form a loop that is entered other than through its first statement at 'second'; irreducible control flow cannot be restructured
};
// current cortex-verify: fails Core verification failed: procedure 'irreducible': irreducible control flow: the cycle through [first$start$#, first$end$#, second$start$#, $then$#, $region$#] has no loop header that dominates it, so its loops cannot be cut
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure irreducible()
  entry
  opaque
{
    var c: bool := true;
    var i: int := 0;
    { if (c) then { goto second } } start;
    { i := i + 1 } first;
    { i := i + 2; if (i < 10) then { goto first } } second;
    check i == 11
};
#end

/-! A jump out of a `try` runs its `finally` on the way out, on every path. -/

/-! A `finally` is translated once for each way out of its `try` — here the jump out of it,
its end and an escaping exception — so the blocks it jumps between are emitted once per copy. -/

/-! Nested loops whose outer latch is where the inner loop exits: the latch follows
the inner loop rather than sitting inside it, so the inner loop does not change the
outer counter and the invariants prove the result. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure nestedLoops()
  entry
  opaque
{
    var i: int := 0;
    var j: int := 0;
    var x: int := 0;
    { if (!(i < 3)) then { goto done }; j := 0 } outer
      invariant 0 <= i && i <= 3 && x == i * 2;
    { if (!(j < 2)) then { goto latch }; x := x + 1; j := j + 1; goto inner } inner
      invariant 0 <= i && i < 3 && 0 <= j && j <= 2 && x == i * 2 + j;
    { i := i + 1; goto outer } latch;
    { check x == 6 } done
};
#end

/-! A block after a `throw` that a jump reaches is kept when the exception is
lowered. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure throwThenTarget()
  entry
  opaque
{
    var r: int := 0;
    try {
        if (r == 0) then { goto ok };
        throw 1;
        { r := 5 } ok
    } catch c { r := 7 };
    check r == 5
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support a non-composite thrown value]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support a non-composite thrown value]
#end

/-! Locals of the same name in sibling blocks stay apart when the blocks are
nested into structured control flow. -/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure siblingLocals()
  entry
  opaque
{
    var r: int := 0;
    { var t: int := 1; r := r + t; goto second } first;
    { var t: int := 10; r := r + t; if (r < 30) then { goto second } } second
      invariant r >= 1;
    check r >= 30
};
#end

/-! Resolution refuses the jumps that cannot be restructured faithfully, on every
path. -/

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure pastDeclaration()
  entry
  opaque
{
    var x: int := 0;
    { if (x == 0) then { goto use } } first;
//                       ^^^^^^^^ error: a jump to 'use' would enter the scope of 'y' past its declaration
    var y: int := 1;
    { check y == 1 } use
};

procedure intoLoop()
  entry
  opaque
{
    var i: int := 0;
    goto body;
//  ^^^^^^^^^ error: a jump to 'body' would enter a loop body from outside it
    while (i < 3) { { i := i + 1 } body }
};

procedure ambiguous()
  entry
  opaque
{
    { goto twice } first;
//    ^^^^^^^^^^ error: label 'twice' names more than one block, so a jump from outside it is ambiguous
    { { } twice } a;
    { { } twice } b
};
// current cortex-verify: fails Laurel resolution failed: [a jump to 'use' would enter the scope of 'y' past its declaration, a jump to 'body' would enter a loop body from outside it, label 'twice' names more than one block, so a jump from outside it is ambiguous]
#end

/-! The Laurel interpreter refuses the same program, at resolution. -/

/-- error: laurel-interpret: resolution failed: #[a jump to 'use' would enter the scope of 'y' past its declaration, a jump to 'body' would enter a loop body from outside it, label 'twice' names more than one block, so a jump from outside it is ambiguous] -/
#guard_msgs in
#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true } <|
#strata
program Laurel;
procedure pastDeclaration()
  entry
  opaque
{
    var x: int := 0;
    { if (x == 0) then { goto use } } first;
    var y: int := 1;
    { check y == 1 } use
};

procedure intoLoop()
  entry
  opaque
{
    var i: int := 0;
    goto body;
    while (i < 3) { { i := i + 1 } body }
};

procedure ambiguous()
  entry
  opaque
{
    { goto twice } first;
    { { } twice } a;
    { { } twice } b
};
// current cortex-interpret: fails Laurel resolution failed: [a jump to 'use' would enter the scope of 'y' past its declaration, a jump to 'body' would enter a loop body from outside it, label 'twice' names more than one block, so a jump from outside it is ambiguous]
#end

/-! A jump between blocks of a `finally` arm stays inside it: it does not leave the
`try` around it, so the outer `finally` runs once, when that `try` ends. -/

/-! Restructuring moves a block's locals to the top of the region, so a local of
the same name declared later inside an `if`, a loop or a block value, which is
kept whole, is renamed rather than left in the moved local's scope. -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure hoistedClashesWithKeptIf()
  entry
  opaque
{
    { var x: int := 0; if (x == 0) then { goto b } } a;
    { } b;
    if (true) then { var x: int := 2; check x == 2 }
};
procedure hoistedClashesWithKeptWhile()
  entry
  opaque
{
    var i: int := 0;
    { var x: int := 0; if (x == 0) then { goto b } } a;
    { } b;
    while (i < 1) { var x: int := 2; i := i + 1 }
};
procedure hoistedClashesWithBlockValue()
  entry
  opaque
{
    var r: int := 0;
    { var x: int := 0; if (x == 0) then { goto b } } a;
    { } b;
    r := { var x: int := 9; x };
    check r == 9
};
procedure hoistedClashesWithBlockInitializer()
  entry
  opaque
{
    { var x: int := 0; if (x == 0) then { goto b } } a;
    { } b;
    var s: int := { var x: int := 4; x + 1 };
    check s == 5
};
#end

/-! Locals declared by one assignment of several targets are moved and renamed like
single ones. -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure pair(a: int) returns (x: int, y: int)
  opaque
  ensures x == a && y == a + 1
{
  return a, a + 1
};
procedure multiTargetSiblings()
  entry
  opaque
{
    var r: int := 0;
    { assign var t: int, var u: int := pair(1); r := t + u; goto second } first;
    { assign var t: int, var u: int := pair(10); r := r + t + u } second;
    check r == 24
};
procedure multiTargetClash()
  entry
  opaque
{
    { assign var x: int, var y: int := pair(0); if (x == 0) then { goto b } } a;
    { } b;
    if (true) then { var y: int := 5; check y == 5 }
};
#end

/-! A block that no jump names is still kept when a jump targets a block inside it. -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
procedure intoNested()
  entry
  opaque
{
    var x: int := 0;
    { x := 1; goto inner } a;
    { x := 2; { check x == 1 } inner } outer
};
#end

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure intoNestedWrong(p: bool)
  opaque
{
    var x: int := 0;
    { x := 1; if (p) then { goto inner } } a;
    { x := 2; { check x == 2 } inner } outer
//              ^^^^^^^^^^^^ error: assertion does not hold
};
#end

/-! A local declared with neither a type nor an initializer takes the type of its
first assignment, so a jump target can rethrow a caught exception at the type the
`catch` binding was inferred at, as javac's `finally` handler does through a local.
When the `catch` can never fire, the blocks only it jumps to are dropped with it. -/

#eval testLaurelExecution { skipCortexInterpreter := false } <|
#strata
program Laurel;
composite Failure {}
procedure fails() throws (e: Failure) opaque {
    var f: Failure := new Failure;
    throw f
};
procedure untypedLocalInferred() entry opaque {
    var t;
    { t := 3 } a;
    check t == 3
};
procedure rethrows() throws (e: Failure) opaque {
    var t;
    { try { fails() } catch e { t := e; goto handler } } tr;
    { goto done } normal;
    { throw t } handler;
    { } done
};
procedure callsRethrows() entry opaque modifies * {
    try { rethrows() } catch e { check true }
};
#end

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure rethrowAfterDeadCatch() entry opaque {
    var r: int := 0;
    var t;
    { try { r := 1 } catch e { t := e; goto handler } } tr;
//    ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ warning: the `catch` clause(s) of this `try` can never fire: no exception type could be determined for the `try` body, so they are discarded and the body is verified as if no handler were present
    { r := r + 1; goto done } normal;
    { r := r + 1; throw t } handler;
    { check r == 2 } done
};
// current cortex-verify: missing L5 warning: the `catch` clause(s) of this `try` can never fire: no exception type could be determined for the `try` body, so they are discarded and the body is verified as if no handler were present
#end

#eval testLaurelResolution <|
#strata
program Laurel;
procedure neverAssigned() opaque {
    var u;
//  ^^^^^ error: cannot infer a type for 'u'
    check true
};
// current cortex-resolve: missing L3 error: cannot infer a type for 'u'
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

/-! A coroutine body is split into states at its suspension points, so it may
not jump to a block that does not enclose the jump. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
coroutine counter() yields (x: int)
  modifies *
{
    { x := 1; goto second } first;
//            ^^^^^^^^^^^ error: a jump to 'second', a block that does not enclose it, is not supported in a coroutine
    { x := 2; yield } second
};
#end

/-! A jump into a `try` inside a loop enters the loop first, and says so. -/

#eval testLaurelResolution (skipCortexResolution := true) <|
#strata
program Laurel;
procedure intoTryInLoop()
  opaque
{
    var i: int := 0;
    goto inside;
//  ^^^^^^^^^^^ error: a jump to 'inside' would enter a loop body from outside it
    while (i < 3) {
        try { { i := i + 1 } inside } finally { }
    }
};
#end

/-! A jump to a label nested in an unlabelled block that follows a jump reaches it: the block is
kept when the jump is lifted out of its statement. -/

#eval testLaurelVerification <|
#strata
program Laurel;
procedure nestedInUnlabelled(x: int)
  opaque
{
    if (x > 0) then { goto lbl };
    goto done;
    { { check x > 100 } lbl };
//      ^^^^^^^^^^^^^ error: assertion does not hold
    { } done
};
#end
