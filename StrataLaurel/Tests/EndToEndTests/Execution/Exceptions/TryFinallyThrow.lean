/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-
`try` / `finally` + `throw`: the `finally` arm and the unwinding rules, with no
calls involved. Handler *selection* is `TryCatchThrow.lean`; the smoke test for
the whole shape is `TryCatchThrow.lean`.

These tests assert *observable outcomes* of the lowered control flow rather than
just that the construct lowers:
  * `finally` runs on every way out of the `try` — fall-through, a caught
    exception, an early `return`, and an `exit` to an enclosing label — and on each
    arm it crosses when the arms nest;
  * abrupt completion of a `finally` *supersedes* the completion pending from the
    body (Java JLS §14.20.2), so a `return` in a `finally` swallows an in-flight
    `throw` and a `throw` in a `finally` discards a pending `return`;
  * a swallowed throw needs no `throws` declaration, since nothing escapes.

The `return` and `exit` cases are the reason the lowering carries `$returning` and
`$exiting_<label>` alongside `$thrown`: each is a pending completion that has to
survive the arms it unwinds through.

Exceptions are constructed *before* the `try` (a `new` inside a `try` body hits a
known lifting-pass gap), and all throws are direct so the verifier knows each
value's runtime type and can discharge the `is`-guards precisely.

Every case has an `entry`, and runs under the verifier and both interpreters unless its
block says why not.
-/

-- `finally` runs on both the normal (no-throw) and the caught-exception paths.
-- `doThrow` is a symbolic input, so the verifier checks both.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite Exception {}
procedure finallyAlwaysRuns(doThrow: bool)
  returns (r: int)
  opaque
{
  var e: Exception := new Exception;
  var ran: int := 0;
  try {
    if doThrow then {
      throw e
    };
    r := 1
  } catch c {
    r := 2
  } finally {
    ran := 99
  };
  check ran == 99
};

procedure runAll() entry opaque modifies * {
  var a: int := finallyAlwaysRuns(true);
  var b: int := finallyAlwaysRuns(false)
};
#end
-- `finally` runs on an early `return` out of the try body: the return
-- unwinds through the `try`, so `finally` sets `ran := 99` before the procedure
-- exits, and the statement after the `try` is skipped.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure earlyReturnRunsFinally()
  returns (ran: int)
  opaque
  ensures ran == 99
{
  ran := 0;
  try {
    return
  } finally {
    ran := 99
  };
  ran := 7
};

procedure runAll() entry opaque {
  var r: int := earlyReturnRunsFinally()
};
#end

-- A `return` in the try body skips the `catch` (no exception is in flight) but
-- still runs `finally`: the handler's `r := 1` does not fire; `finally` sets
-- `r := 5`.
-- The Core interpreter path does not report the static never-fires warning.
#eval testLaurelExecution { skipCoreInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure returnSkipsCatchRunsFinally()
  returns (r: int)
  opaque
  ensures r == 5
{
  r := 0;
  try {
//^ warning: the `catch` clause(s) of this `try` can never fire
    return
  } catch c {
    r := 1
  } finally {
    r := 5
  }
};

procedure runAll() entry opaque {
  var r: int := returnSkipsCatchRunsFinally()
};
#end

-- Nested try/finally: a `return` in the innermost body runs both `finally` arms
-- on the way out (inner then outer), so `log` ends at 3.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure nestedReturnRunsAllFinally()
  returns (log: int)
  opaque
  ensures log == 3
{
  log := 0;
  try {
    try {
      return
    } finally {
      log := log + 1
    }
  } finally {
    log := log + 2
  }
};

procedure runAll() entry opaque {
  var r: int := nestedReturnRunsAllFinally()
};
#end
-- `finally` also runs on a `return` from inside a `catch` handler (the
-- two-label case): the caught `throw` runs the handler, whose `return` unwinds
-- through `finally` (`r := 5`) before leaving the procedure.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
procedure returnInCatchRunsFinally()
  returns (r: int)
  opaque
  ensures r == 5
{
  var e: MyError := new MyError;
  r := 0;
  try {
    throw e
  } catch c when c is MyError {
    return
  } finally {
    r := 5
  }
};

procedure runAll() entry opaque modifies * {
  var r: int := returnInCatchRunsFinally()
};
#end

-- A `return` from a `catch` handler runs both the inner and outer `finally`
-- arms (nested), so `log` ends at 3.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
procedure returnInCatchNestedFinally()
  returns (log: int)
  opaque
  ensures log == 3
{
  var e: MyError := new MyError;
  log := 0;
  try {
    try {
      throw e
    } catch c when c is MyError {
      return
    } finally {
      log := log + 1
    }
  } finally {
    log := log + 2
  }
};

procedure runAll() entry opaque modifies * {
  var r: int := returnInCatchNestedFinally()
};
#end

-- Abrupt completion of a `finally` supersedes a pending completion from the try
-- body (Java JLS §14.20.2 / C#). Here a `return` in the `finally` swallows the
-- in-flight `throw`: the procedure completes normally, so — despite declaring
-- `throws MyError` — it provably never lets an exception escape (`throwsOn false`)
-- and returns the value set before the `try`. Without the supersede the stale
-- `$thrown` would build a `Bad` result and violate `throwsOn false`.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
procedure returnInFinallySwallowsThrow()
  returns (y: int)
  throws (e: MyError)
  opaque
  ensures y == 7
// A case with a `false` guard forces nothing, so its only effect is the
// exhaustiveness claim `isBad ==> false`: this procedure never throws.
  throwsOn false {
  }
{
  var e: MyError := new MyError;
  y := 7;
  try {
    throw e
  } finally {
    return
  }
};

procedure runAll() entry opaque modifies * {
  try {
    var r: int := returnInFinallySwallowsThrow()
  } catch c {
  }
};
#end

-- The `throws` check must agree with the supersede rule: the `catch` does not match
-- the `MyError`, but the `finally`'s `return` provably swallows it, so nothing outside
-- the declared `Other` escapes. (The analysis discards a pending body/handler
-- completion when the `finally` arm definitely completes abruptly; without that it
-- reports "may throw 'MyError', which is not a subtype of its declared `throws` type
-- 'Other'" here and rejects this legal program.)
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
composite SubError extends MyError {}
composite Other {}
procedure swallowedPastCatch()
  returns (y: int)
  throws (e: Other)
  opaque
  ensures y == 7
  throwsOn false {
  }
{
  var e: MyError := new MyError;
  y := 7;
  try {
    throw e
  } catch c when c is SubError {
    y := 8
  } finally {
    return
  }
};

procedure runAll() entry opaque modifies * {
  try {
    var r: int := swallowedPastCatch()
  } catch c {
  }
};
#end

-- The dual: a `throw` in the `finally` discards a pending `return`. The inner
-- `return` is superseded by the `finally`'s `throw`, which propagates to the
-- outer `catch` (y := 1); execution then continues past the outer `try` (y := 3).
-- Without the supersede the stale `$returning` would exit the procedure early
-- (returning y == 1), violating `ensures y == 3`.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
procedure throwInFinallyDiscardsReturn()
  returns (y: int)
  opaque
  ensures y == 3
{
  var e: MyError := new MyError;
  y := 0;
  try {
    try {
      return
    } finally {
      throw e
    }
  } catch c {
    y := 1
  };
  y := 3;
  return
};

procedure runAll() entry opaque modifies * {
  var r: int := throwInFinallyDiscardsReturn()
};
#end

-- An `exit` that leaves a `try` runs its `finally` arm on the way out, just as a
-- `return` does: the `exit out` below still sets `r` to 1 before leaving the block.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure exitRunsFinally()
  returns (r: int)
  opaque
  ensures r == 1
{
  r := 0;
  {
    try {
      exit out
    } finally {
      r := 1
    }
  } out;
  check r == 1
};

procedure runAll() entry opaque {
  var r: int := exitRunsFinally()
};
#end

-- An `exit` crossing two `try`/`finally` boundaries runs both arms, innermost
-- first, then lands at its label (the `return` analogue is
-- `nestedReturnRunsAllFinally`). `log` ends at 3, and the statement between the
-- inner and outer `try` is skipped.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure exitRunsAllFinally()
  returns (log: int)
  opaque
  ensures log == 3
{
  log := 0;
  {
    try {
      try {
        exit out
      } finally {
        log := log + 1
      };
      log := 100
    } finally {
      log := log + 2
    }
  } out;
  check log == 3
};

procedure runAll() entry opaque {
  var r: int := exitRunsAllFinally()
};
#end

-- An `exit` whose target label is opened *inside* the `try` does not leave it, so
-- it needs no unwinding: control resumes after the labeled block, the rest of the
-- body runs, and `finally` runs once at the end as usual (r == 2 + 10).
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure exitInsideTryNeedsNoUnwind()
  returns (r: int)
  opaque
  ensures r == 12
{
  r := 0;
  try {
    {
      exit skip
    } skip;
    r := 2
  } finally {
    r := r + 10
  }
};

procedure runAll() entry opaque {
  var r: int := exitInsideTryNeedsNoUnwind()
};
#end

-- An `exit` out of a `catch` handler also runs the `finally` (the two-label case,
-- mirroring `returnInCatchRunsFinally`): the caught `throw` runs the handler,
-- whose `exit` unwinds through `finally` (r := 5) before leaving the block.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
procedure exitFromCatchRunsFinally()
  returns (r: int)
  opaque
  ensures r == 5
{
  var e: MyError := new MyError;
  r := 0;
  {
    try {
      throw e
    } catch c when c is MyError {
      exit out
    } finally {
      r := 5
    }
  } out;
  check r == 5
};

procedure runAll() entry opaque modifies * {
  var r: int := exitFromCatchRunsFinally()
};
#end

-- Abrupt completion by `exit` supersedes a pending completion, like `return` and
-- `throw` do (post-27 rule): the `finally`'s `exit` discards the in-flight
-- `throw`, so the procedure completes normally past the labeled block and needs
-- no `throws` clause — the escape check agrees, because an `exit` that *leaves*
-- the `finally` arm counts as definite abrupt completion there.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
procedure exitInFinallySwallowsThrow()
  returns (y: int)
  opaque
  ensures y == 4
{
  var e: MyError := new MyError;
  y := 7;
  {
    try {
      throw e
    } finally {
      exit out
    }
  } out;
  y := 4
};

procedure runAll() entry opaque modifies * {
  var r: int := exitInFinallySwallowsThrow()
};
#end

-- An `exit` in a `finally` arm whose target is *inside* that arm is an ordinary
-- jump: it does not complete the arm abruptly, so a pending `throw` survives it
-- and still propagates to the enclosing handler (y == 1).
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite MyError {}
procedure exitWithinFinallyKeepsThrow()
  returns (y: int)
  opaque
  ensures y == 1
{
  var e: MyError := new MyError;
  y := 0;
  try {
    try {
      throw e
    } finally {
      {
        exit inner
      } inner
    }
  } catch c {
    y := 1
  }
};

procedure runAll() entry opaque modifies * {
  var r: int := exitWithinFinallyKeepsThrow()
};
#end

-- `try` with only a `finally` arm (no catch).
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure tryFinally() opaque {
  try {
    check true
  } finally {
    check true
  }
};

procedure runAll() entry opaque {
  tryFinally()
};
#end

-- An `exit` out of a *loop* body, leaving the `try` on the way: the `finally` runs
-- before control reaches the label. `r == 1` holds on both paths and that is the
-- point — if the loop body runs, the `exit` unwinds through the arm; if the encoding
-- lets the loop fall through instead, the arm still runs on the normal edge. Either
-- way the arm is not skipped, which is what an `exit` crossing a lowered loop *and* a
-- try region could plausibly break.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure exitFromLoopRunsFinally()
  returns (r: int)
  opaque
  ensures r == 1
{
  r := 0;
  {
    try {
      var i: int := 0;
      while(i < 3)
        invariant i >= 0
      {
        exit out
      }
    } finally {
      r := 1
    }
  } out;
  check r == 1
};

procedure runAll() entry opaque {
  var r: int := exitFromLoopRunsFinally()
};
#end

-- A `finally` that throws after a handler ran leaves once: it is not run again on
-- the way out.
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
var g: int := 0

procedure finallyThrowsOnce() entry
  opaque
{
  try {
    try {
      throw 3
    } catch e {
      g := g + 1
    } finally {
      g := g + 10;
      throw 4
    }
  } catch o {
    check o == 4
  };
  check g == 11
};
#end

-- The cap applies inside a `try` that only has a `finally`, which passes on what
-- its body throws: `Sub.m`'s `ParseError` is reported there too, and so is a
-- `ParseError` that escapes a nested `try` whose handler does not catch it.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite Exc {}
composite ArithError extends Exc {}
composite ParseError extends Exc {}
composite Base {
  procedure m(self: Base, x: int) returns (r: int)
    throws (e: ArithError)
    opaque;
}
composite Sub extends Base {
  procedure m(self: Sub, x: int) returns (r: int)
    throws (e: inferred)
    opaque
  {
    r := 1;
    if x < 0 then {
      try {
        var p: ParseError := new ParseError;
        throw p
//      ^^^^^^^ error: uncaught exception 'ParseError' is not thrown does not hold
      } finally {
        r := 9
      }
    };
    if x == 0 then {
      try {
        try {
//      ^ error: an exception escaping this `try` is a 'ArithError' does not hold
          var q: ParseError := new ParseError;
          throw q
        } catch c when c is ArithError {
          r := 2
        }
      } finally {
        r := 8
      }
    }
  };
}
#end

-- A `finally` that always returns discards the pending exception: verifies (an
-- `assert false` at the `throw` would have been a false alarm here).
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite Boom {}
procedure swallowedByFinally() returns (r: int)
  opaque
  ensures r == 7
{
  var b: Boom := new Boom;
  try {
    throw b
  } finally {
    r := 7;
    return
  }
};
#end

-- Several throw sites in one `try` with a `finally`: each reachable one is reported
-- at its own `throw`.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite A {}
procedure twoSites(x: int) returns (r: int)
  requires x != 2
  opaque
{
  r := 0;
  try {
    if x == 0 then { var a: A := new A; throw a };
//                                      ^^^^^^^ error: uncaught exception 'A' is not thrown does not hold
    if x == 1 then { var a2: A := new A; throw a2 };
//                                       ^^^^^^^^ error: uncaught exception 'A' is not thrown does not hold
    if x == 2 then { var a3: A := new A; throw a3 };
    r := 1
  } finally { r := 2 }
};
#end

-- An inner `try` that does not match passes the exception on unchanged: the
-- original `throw` is reported, not the inner `try`.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite Exception {}
composite A extends Exception {}
composite B extends Exception {}
procedure throughInner() returns (r: int)
  opaque
{
  r := 0;
  try {
    try {
      var a: Exception := new A;
      throw a
//    ^^^^^^^ error: uncaught exception 'Exception' is not thrown does not hold
    } catch c when c is B {
      r := 1
    }
  } finally { r := 2 }
};
#end

-- An outermost `try` in another one's `finally`, with a throw site of its own: the
-- outer `throw` is still reported.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite A {}
composite B {}
procedure innerTryInFinally() returns (r: int)
  opaque
{
  r := 0;
  try {
    var a: A := new A;
    throw a
//  ^^^^^^^ error: uncaught exception 'A' is not thrown does not hold
  } finally {
    try { var b: B := new B; throw b } catch c { r := 3 }
  }
};
#end

-- Well-typed try / catch / finally: parses, resolves, type-checks, lowers, and both
-- verifies and interprets (the bodies have no failing proof obligations).
#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;

procedure tryCatchFinally() entry
  opaque
{
  try {
    throw 7
  } catch e {
    check e == 7
  } finally {
    check true
  }
};
#end

-- The cast is asserted where the exception crosses into an `A`-typed `try`. In
-- `nestedInHandler`, the inner `try` propagates into its handler's `try`, typed `A` by
-- that `try`'s body alone. `parameterEscape` verifies: its `h#b` is a `B4` and is caught,
-- the parameter `c`, thrown in a nested `try` and rethrown by the handler, is an `A`, and
-- the `int` raised inside, which `is` cannot test, is caught.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
composite A {}
composite A2 extends A {}
composite B {}
composite B3 extends B {}
composite B4 extends B {}
composite C extends A, B {}
composite H { var b: B4 }
procedure nestedInHandler(k: int)
  opaque
{
  var c: C := new C;
  var a2: A2 := new A2;
  var b3: B3 := new B3;
  var b4: B4 := new B4;
  try {
    if k == 0 then { throw a2 } else { throw c }
  } catch x {
    try {
//  ^^^^^^^^^^^^^^^^^^^^^^^^^^ error: the exception escaping this try fits the 'A' it propagates into does not hold
      if k == 1 then { throw b4 } else { throw b3 }
    } catch e when e is B4 { }
  }
};

procedure parameterEscape(h: H, c: C, b4: B4, k: int)
  opaque
{
  var a2: A2 := new A2;
  try {
    try {
      try { throw 42 } catch n { };
      if k == 0 then { try { throw c } finally { } }
      else { if k == 1 then { throw b4 } else { throw h#b } }
    } catch e when e is B4 { throw c };
    if k == 5 then { throw a2 }
  } catch e { check e is A }
};
#end

#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
var g: int := 10
procedure inTry()
  requires g == 10
  opaque
{
  try var g: int := 1 finally { };
  check g == 10
};

procedure inCatch()
  requires g == 10
  opaque
{
  try { throw 0 } catch c var g: int := 3;
  check g == 10
};

procedure runAll()
  entry
  opaque
{
  inTry();
  inCatch()
};
#end

#eval testLaurelExecution { skipVerification := true, skipCoreInterpreter := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
var g: int := 10
procedure inFinally()
  entry
  opaque
{
  try { } finally var g: int := 2;
  check g == 10
};
#end

#eval testLaurelExecution { skipVerification := true, skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure throughFinally()
  entry
  opaque
{
    var i: int := 0;
    var cleanups: int := 0;
    {
        try {
            i := i + 1;
            if (i < 3) then { goto again }
        } finally {
            cleanups := cleanups + 1
        }
    } again
      invariant 0 <= i && i <= 3 && cleanups == i;
    check cleanups == 3
};
#end

#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure outOfTry()
  entry
  opaque
{
    var x: int := 0;
    var cleanups: int := 0;
    try {
        if (x == 0) then { goto after };
        x := 5
    } finally { cleanups := cleanups + 1 };
    { check false } skipped;
    { check x == 0 && cleanups == 1 } after
};
#end

#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure jumpsInFinally()
  entry
  opaque
{
    var x: int := 0;
    var cleanups: int := 0;
    try {
        if (x == 0) then { goto after };
        x := 5
    } finally {
        { if (cleanups == 0) then { goto counted } } gate;
        { check false } missed;
        { cleanups := cleanups + 1 } counted
    };
    { check false } skipped;
    { check x == 0 && cleanups == 1 } after
};
#end

#eval testLaurelExecution { skipCortexInterpreter := true, skipCortexVerification := true } <|
#strata
program Laurel;
procedure jumpInsideNestedFinally()
  entry
  opaque
{
    var z: int := 0;
    try {
        try { z := z } finally {
            if (z == 0) then { goto b };
            { z := 100 } a;
            { } b
        }
    } finally { z := z + 1 };
    check z == 1
};
#end
