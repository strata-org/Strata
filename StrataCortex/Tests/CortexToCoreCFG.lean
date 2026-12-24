/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

/-!
# Cortex to Core with CFG bodies

Each test translates a Laurel program through Cortex to Core
(`Cortex.translate`), pins the emitted procedures, whose bodies are CFGs, and
pins that the whole program type-checks with Core's CFG type checker.
-/

open StrataTest.Util
open Strata

-- Straight-line code, a branch that merges, and a loop.
/--
info: procedure branchAndLoop (n : int, out r : int)
cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var s : int;
    var i : int;
    goto $start;
  }
  $start: {
    branch (int.gt(n, 0)) goto $then$2 else goto $else$3;
  }
  $then$2: {
    s := 1;
    goto $endif$4;
  }
  $else$3: {
    s := 2;
    goto $endif$4;
  }
  $endif$4: {
    i := 0;
    goto loop$start$0;
  }
  loop$start$0: {
    branch (int.ge(i, n)) goto $then$6 else goto $else$7;
  }
  $then$6: {
    goto $region$9;
  }
  $region$9: {
    goto loop$end$1;
  }
  $else$7: {
    goto $endif$8;
  }
  $endif$8: {
    s := int.add(s, i);
    i := int.add(i, 1);
    goto $region$12;
  }
  $region$12: {
    goto loop$start$0;
  }
  loop$end$1: {
    r := s;
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["branchAndLoop"]) <|
#strata
program Laurel;
procedure branchAndLoop(n: int) returns (r: int)
  opaque
{
    var s: int := 0;
    if n > 0 then { s := 1 } else { s := 2 };
    var i: int := 0;
    {
        if i >= n then { exit loop };
        s := s + i;
        i := i + 1;
        goto loop
    } loop;
    r := s
};
#end

-- A local declared in a loop body, and nested loops left by `exit`.
/--
info: procedure nested (n : int)
cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var i : int;
    var j : int;
    var t : int;
    goto $start;
  }
  $start: {
    i := 0;
    goto $loop_head$0;
  }
  $loop_head$0: {
    branch (int.lt(i, n)) goto $loop_body$1 else goto $loop_exit$2;
  }
  $loop_body$1: {
    j := 0;
    goto $loop_head$3;
  }
  $loop_head$3: {
    branch (int.lt(j, i)) goto $loop_body$4 else goto $loop_exit$5;
  }
  $loop_body$4: {
    t := int.add(j, 1);
    j := t;
    goto $loop_head$3;
  }
  $loop_exit$5: {
    i := int.add(i, 1);
    goto $loop_head$0;
  }
  $loop_exit$2: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["nested"]) <|
#strata
program Laurel;
procedure nested(n: int)
  opaque
{
    var i: int := 0;
    while (i < n) {
        var j: int := 0;
        while (j < i) {
            var t: int := j + 1;
            j := t
        };
        i := i + 1
    }
};
#end

-- An assigned input is copied into `$copy$x` at the start of the entry block, and the body
-- works on the copy.
/--
info: procedure assignInput (x : int, out r : int)
cfg $heap$entry {
  $heap$entry: {
    var $copy$x : int := x;
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    $copy$x := int.add($copy$x, 1);
    r := $copy$x;
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["assignInput"]) <|
#strata
program Laurel;
procedure assignInput(x: int) returns (r: int)
  opaque
{
    x := x + 1;
    r := x
};
#end

-- A call, after `LowerHeap` and `LowerGlobals`, and field accesses.
/--
info: procedure callAndHeap (inout $heap : $Heap)
spec {
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var $c1 : $Composite;
    var $c2 : int;
    var $c3 : int;
    goto $start;
  }
  $start: {
    assume [$heapNextNonneg]: int.le(0, $Heap..nextReference!($heap));
    $c1 := $MkComposite($Heap..nextReference!($heap), Node$TypeTag);
    assume [Heap.new_tag]: $tagOfRef($Heap..nextReference!($heap)) == Node$TypeTag;
    $heap := $MkHeap($Heap..data!($heap), int.add($Heap..nextReference!($heap), 1));
    call inc(3, out $c2);
    $heap := $MkHeap(($Heap..data!($heap))[$Composite..ref!($c1) := (($Heap..data!($heap))[$Composite..ref!($c1)])[$field$Node.value := $Box$int($c2)]], $Heap..nextReference!($heap));
    $c3 := $Box..$val$int!((($Heap..data!($heap))[$Composite..ref!($c1)])[$field$Node.value]);
    check [assert_4]: $c3 == 4;
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["callAndHeap"]) <|
#strata
program Laurel;
composite Node { var value: int }
procedure inc(x: int) returns (r: int)
  opaque
{
    r := x + 1
};
procedure callAndHeap()
  opaque
  modifies *
{
    var a: Node := new Node;
    a#value := inc(3);
    check a#value == 4
};
#end

-- try/catch/finally after `LowerExceptions`. `PruneUnreachable` drops the
-- handler of the `finally` region, which no `throw` reaches.
/--
info: procedure handlers (inout $heap : $Heap)
spec {
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    goto $entry;
  }
  $entry: {
    var caught : int;
    var $c0 : $Composite;
    var $c6 : $Composite;
    var f : int;
    var $c12 : $Composite;
    var $c14 : $Composite;
    goto $start;
  }
  $start: {
    goto $region$5;
  }
  $catch$exn0: {
    $c0 := $exv;
    goto $catch_dispatch$1;
  }
  $region$5: {
    assume [$heapNextNonneg]: int.le(0, $Heap..nextReference!($heap));
    $c6 := $MkComposite($Heap..nextReference!($heap), Exn$TypeTag);
    assume [Heap.new_tag]: $tagOfRef($Heap..nextReference!($heap)) == Exn$TypeTag;
    $heap := $MkHeap($Heap..data!($heap), int.add($Heap..nextReference!($heap), 1));
    $exv := $c6;
    goto $catch$exn0;
  }
  $catch_dispatch$1: {
    caught := 1;
    goto $try_end$4;
  }
  $try_end$4: {
    goto $region$17;
  }
  $region$17: {
    f := 1;
    goto $region$18;
  }
  $region$18: {
    goto $try_end$16;
  }
  $try_end$16: {
    f := int.add(f, 10);
    check [assert_22]: if caught == 1 then f == 11 else false;
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["handlers"]) <|
#strata
program Laurel;
composite Exn { var code: int }
procedure handlers()
  opaque
  modifies *
{
    var caught: int := 0;
    try {
      var x: Exn := new Exn;
      throw x
    } catch err {
      caught := 1
    };
    var f: int := 0;
    try { f := 1 } finally { f := f + 10 };
    check caught == 1 && f == 11
};
#end

-- A dynamically dispatched call after `LowerDispatch`.
/--
info: procedure dispatch (a : $Composite, $heap : $Heap, out r : int)
spec {
  free requires [requires_0]: int.le(0, $Composite..ref!(a)) && (int.lt($Composite..ref!(a), $Heap..nextReference!($heap)) && $Composite..typeTag!(a) == $tagOfRef($Composite..ref!(a)));
  } cfg $cteEntry {
  $cteEntry: {
    assume [constraint_A_0]: ($Composite..typeTag!(a) == A$TypeTag || $Composite..typeTag!(a) == B$TypeTag) && (int.le(0, $Composite..ref!(a)) && (int.lt($Composite..ref!(a), $Heap..nextReference!($heap)) && $Composite..typeTag!(a) == $tagOfRef($Composite..ref!(a))));
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    goto $dispatchEntry;
  }
  $dispatchEntry: {
    var $dispatchTest : bool;
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $dispatch_default$vd1: {
    call A$get(a, $heap, out r);
    goto $dispatch_join$vd0;
  }
  $dispatch$vd2: {
    call B$get(a, $heap, out r);
    goto $dispatch_join$vd0;
  }
  $dispatch_test$vd3: {
    $dispatchTest := $Composite..typeTag!(a) == B$TypeTag;
    branch ($dispatchTest) goto $dispatch$vd2 else goto $dispatch_default$vd1;
  }
  $start: {
    goto $dispatch_test$vd3;
  }
  $dispatch_join$vd0: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["dispatch"]) <|
#strata
program Laurel;
composite A {
  procedure get(self: A) returns (r: int) opaque { r := 1 };
}
composite B extends A {
  procedure get(self: B) returns (r: int) opaque { r := 2 };
}
procedure dispatch(a: A) returns (r: int)
  opaque
{
    r := a#get()
};
#end

-- A typed catch: the dispatch block tests the type of the thrown object and
-- falls through to the next clause when it does not match.
/--
info: procedure typedCatch (out r : int, inout $heap : $Heap)
spec {
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    goto $entry;
  }
  $entry: {
    var $c0 : $Composite;
    var $c6 : $Composite;
    var $c10 : bool;
    goto $start;
  }
  $start: {
    goto $region$5;
  }
  $catch$exn0: {
    $c0 := $exv;
    goto $catch_dispatch$1;
  }
  $region$5: {
    assume [$heapNextNonneg]: int.le(0, $Heap..nextReference!($heap));
    $c6 := $MkComposite($Heap..nextReference!($heap), Exn$TypeTag);
    assume [Heap.new_tag]: $tagOfRef($Heap..nextReference!($heap)) == Exn$TypeTag;
    $heap := $MkHeap($Heap..data!($heap), int.add($Heap..nextReference!($heap), 1));
    $exv := $c6;
    goto $catch$exn0;
  }
  $catch_dispatch$1: {
    $c10 := $Composite..typeTag!($c0) == Special$TypeTag;
    branch ($c10) goto $catch$11 else goto $catch_next$12;
  }
  $catch$11: {
    r := 2;
    goto $try_end$4;
  }
  $catch_next$12: {
    r := 1;
    goto $try_end$4;
  }
  $try_end$4: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["typedCatch"]) <|
#strata
program Laurel;
composite Exn { var code: int }
composite Special extends Exn { }
procedure typedCatch() returns (r: int)
  opaque
  modifies *
{
    try {
      var x: Exn := new Exn;
      throw x
    } catch err when err is Special {
      r := 2
    } catch err2 {
      r := 1
    }
};
#end

-- A callee that throws: its body sets the exception outputs and jumps to the
-- exit block. The caller propagates an exception that it does not catch.
/--
info: procedure thrower (out $thrown : bool, out $exc : $Composite, inout $heap : $Heap)
spec {
  free ensures [Heap.safe_$exc]: int.le(0, $Composite..ref!($exc)) && (int.lt($Composite..ref!($exc), $Heap..nextReference!($heap)) && $Composite..typeTag!($exc) == $tagOfRef($Composite..ref!($exc)));
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    $thrown := false;
    goto $entry;
  }
  $exnExit: {
    return;
  }
  $entry: {
    var $c0 : $Composite;
    goto $start;
  }
  $uncaught$exn0: {
    $exc := $exv;
    $thrown := true;
    goto $exnExit;
  }
  $start: {
    assume [$heapNextNonneg]: int.le(0, $Heap..nextReference!($heap));
    $c0 := $MkComposite($Heap..nextReference!($heap), Exn$TypeTag);
    assume [Heap.new_tag]: $tagOfRef($Heap..nextReference!($heap)) == Exn$TypeTag;
    $heap := $MkHeap($Heap..data!($heap), int.add($Heap..nextReference!($heap), 1));
    $exv := $c0;
    goto $uncaught$exn0;
  }
};
procedure propagates (out r : int, out $thrown : bool, out $exc : $Composite, inout $heap : $Heap)
spec {
  free ensures [Heap.safe_$exc]: int.le(0, $Composite..ref!($exc)) && (int.lt($Composite..ref!($exc), $Heap..nextReference!($heap)) && $Composite..typeTag!($exc) == $tagOfRef($Composite..ref!($exc)));
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    $thrown := false;
    goto $entry;
  }
  $exnExit: {
    return;
  }
  $entry: {
    goto $start;
  }
  $uncaught$exn0: {
    $exc := $exv;
    $thrown := true;
    goto $exnExit;
  }
  $raise$exn1: {
    $exv := $callExc;
    goto $uncaught$exn0;
  }
  $start: {
    call thrower(out $callThrown, out $callExc, inout $heap);
    branch ($callThrown) goto $raise$exn1 else goto $noThrow$exn2;
  }
  $noThrow$exn2: {
    r := 1;
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["thrower", "propagates"]) <|
#strata
program Laurel;
composite Exn { var code: int }
procedure thrower()
  throws (e: Exn)
  opaque
  modifies *
{
    var ex: Exn := new Exn;
    throw ex
};
procedure propagates() returns (r: int)
  throws (e: Exn)
  opaque
  modifies *
{
    thrower();
    r := 1
};
#end

-- try/catch in a loop: the handler blocks are on the loop's cycle, and every
-- local is declared before the loop.
/--
info: procedure catchInLoop (out r : int, inout $heap : $Heap)
spec {
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    goto $entry;
  }
  $entry: {
    var hit : int;
    var i : int;
    var $c6 : $Composite;
    goto $start;
  }
  $start: {
    hit := 0;
    i := 0;
    goto $loop_head$3;
  }
  $loop_head$3: {
    branch (int.lt(i, 2)) goto $loop_body$4 else goto $loop_exit$5;
  }
  $loop_body$4: {
    goto $region$11;
  }
  $catch$exn0: {
    $c6 := $exv;
    goto $catch_dispatch$7;
  }
  $raise$exn1: {
    $exv := $callExc;
    goto $catch$exn0;
  }
  $region$11: {
    call thrower(out $callThrown, out $callExc, inout $heap);
    branch ($callThrown) goto $raise$exn1 else goto $noThrow$exn2;
  }
  $noThrow$exn2: {
    goto $region$12;
  }
  $region$12: {
    goto $try_end$10;
  }
  $catch_dispatch$7: {
    hit := int.add(hit, 1);
    goto $try_end$10;
  }
  $try_end$10: {
    i := int.add(i, 1);
    goto $loop_head$3;
  }
  $loop_exit$5: {
    r := hit;
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["catchInLoop"]) <|
#strata
program Laurel;
composite Exn { var code: int }
procedure thrower()
  throws (e: Exn)
  opaque
  modifies *
{
    var ex: Exn := new Exn;
    throw ex
};
procedure catchInLoop() returns (r: int)
  opaque
  modifies *
{
    var hit: int := 0;
    var i: int := 0;
    while (i < 2) {
      try { thrower() } catch e { hit := hit + 1 };
      i := i + 1
    };
    r := hit
};
#end

-- A procedure that throws without declaring it is not given a `throws` type on
-- the route to Core: the call of `q` keeps its uncaught-exception obligation.
/--
info: procedure p (inout $heap : $Heap)
spec {
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $uncaught$exn0: {
    check [uncaught_exception]: false;
    assume [uncaught_exception]: false;
    return;
  }
  $raise$exn1: {
    $exv := $callExc;
    goto $uncaught$exn0;
  }
  $start: {
    call q(out $callThrown, out $callExc, inout $heap);
    branch ($callThrown) goto $raise$exn1 else goto $noThrow$exn2;
  }
  $noThrow$exn2: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["p"]) <|
#strata
program Laurel;
composite Exn { var code: int }
procedure q()
  throws (e: Exn)
  opaque
  modifies *
{
    var ex: Exn := new Exn;
    throw ex
};
procedure p()
  opaque
  modifies *
{
    q()
};
procedure main()
  entry
  opaque
  modifies *
{
    try { p() } catch err { }
};
#end

-- A procedure without a body is an abstract Core procedure, printed without a body, next to a
-- procedure with a CFG body that calls it.
/--
info: procedure declared (x : int, out r : int, inout $heap : $Heap)
spec {
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } ;
procedure callsDeclared (x : int, out r : int, inout $heap : $Heap)
spec {
  free ensures [|Heap.grows|]: int.le($Heap..nextReference!(old $heap), $Heap..nextReference!($heap));
  } cfg $heap$entry {
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    call declared(x, out r, inout $heap);
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["declared", "callsDeclared"]) <|
#strata
program Laurel;
procedure declared(x: int) returns (r: int);
procedure callsDeclared(x: int) returns (r: int)
  opaque
{
    r := declared(x)
};
#end

/--
info: procedure main ()
cfg $cteEntry {
  $cteEntry: {
    goto $globalsEntry;
  }
  $globalsEntry: {
    var $heap : $Heap;
    goto $heap$entry;
  }
  $heap$entry: {
    assume [heapNext]: int.le(0, $Heap..nextReference!($heap));
    goto $exnEntry;
  }
  $exnEntry: {
    var $exv : $Composite;
    var $callThrown : bool;
    var $callExc : $Composite;
    var $exnTest : bool;
    var $callResult0 : int;
    goto $entry;
  }
  $entry: {
    var y : int;
    var $c10 : $Composite;
    goto $start;
  }
  $start: {
    y := 1;
    goto $loop_head$7;
  }
  $loop_head$7: {
    branch (int.lt(y, 3)) goto $loop_body$8 else goto $loop_exit$9;
  }
  $loop_body$8: {
    goto $region$15;
  }
  $catch$exn0: {
    $c10 := $exv;
    goto $catch_dispatch$11;
  }
  $raise$exn1: {
    $exv := $callExc;
    goto $catch$exn0;
  }
  $region$15: {
    $callResult0 := y;
    call inc(inout $callResult0, out $callThrown, out $callExc, inout $heap);
    branch ($callThrown) goto $raise$exn1 else goto $noThrow$exn2;
  }
  $noThrow$exn2: {
    y := $callResult0;
    goto $region$16;
  }
  $region$16: {
    goto $try_end$14;
  }
  $catch_dispatch$11: {
    check [assert_18]: false;
    goto $try_end$14;
  }
  $try_end$14: {
    goto $loop_head$7;
  }
  $loop_exit$9: {
    check [assert_22]: y == 3;
    check [assert_23]: y == 4;
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["main"]) <|
#strata
program Laurel;
composite Exn { var code: int }
procedure inc(x: int) returns (x: int)
  throws (e: Exn)
  opaque
{
    x := x + 1;
    if x > 100 then { var ex: Exn := new Exn; throw ex }
};
procedure main() entry
  opaque
  modifies *
{
    var y: int := 1;
    while (y < 3) {
      try { y := inc(y) } catch err { check false }
    };
    check y == 3;
    check y == 4
};
#end

-- An in-out argument that is not its target is written to the target before the call, which
-- passes the target in place: the checks of the call's targets come after the call, so `x`'s
-- constraint is checked on `x`'s result, and before `y`'s, as after a call that writes them.
/--
info: procedure main ()
cfg $cteEntry {
  $cteEntry: {
    goto $heap$entry;
  }
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var x : int;
    var y : int;
    goto $start;
  }
  $start: {
    x := 1;
    check [constraint_X_0]: int.gt(x, 0);
    y := 2;
    check [constraint_Y_1]: int.gt(y, 1);
    x := 1;
    call q(inout x, out y);
    check [constraint_X_2]: int.gt(x, 0);
    check [constraint_Y_3]: int.gt(y, 1);
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printCortexCoreCFG (procs := ["main"]) <|
#strata
program Laurel;
constrained X = v: int where v > 0 witness 1
constrained Y = v: int where v > 1 witness 2
procedure q(a: int) returns (a: int, b: int)
  opaque
{
    a := 3;
    b := 4
};
procedure main()
  opaque
{
    var z: int := 1;
    var x: X := 1;
    var y: Y := 2;
    assign x, y := q(z)
};
#end
