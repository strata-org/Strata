/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Implementation
import StrataLaurel.Tests.Util.TestLaurel
import StrataCortex.Implementation.Interpret

open Strata

namespace Cortex.ContractsTest

open Strata.Laurel

private def helpers := "
procedure java?add_int64(x: int, y: int) returns (r: int)
  requires x + y >= -9223372036854775808 summary \"no long overflow on '+'\"
  requires x + y <= 9223372036854775807 summary \"no long overflow on '+'\"
{
  return x + y
};

procedure java?mul_int64(x: int, y: int) returns (r: int)
  requires x * y >= -9223372036854775808 summary \"no long overflow on '*'\"
  requires x * y <= 9223372036854775807 summary \"no long overflow on '*'\"
{
  return x * y
};

procedure java?add_int32(x: int, y: int) returns (r: int)
  requires x + y >= -2147483648 summary \"no int overflow on '+'\"
  requires x + y <= 2147483647 summary \"no int overflow on '+'\"
{
  return x + y
};

procedure java?sub_int32(x: int, y: int) returns (r: int)
  requires x - y >= -2147483648 summary \"no int overflow on '-'\"
  requires x - y <= 2147483647 summary \"no int overflow on '-'\"
{
  return x - y
};

procedure java?mul_int32(x: int, y: int) returns (r: int)
  requires x * y >= -2147483648 summary \"no int overflow on '*'\"
  requires x * y <= 2147483647 summary \"no int overflow on '*'\"
{
  return x * y
};
"

private def printed (source : String) (procs : List String) : IO Unit := do
  let program ← (Strata.parseLaurelText "<cortex-contracts>" source : IO LaurelProgram)
  let cortex ← match Cortex.laurelToCortexForRun program with
    | .ok m => pure m
    | .error e => throw (IO.userError e)
  let core ← match Cortex.toCoreProgram cortex with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Cortex lowering failed: {e}")
  let mut keep := false
  for line in (toString (Std.format core)).splitOn "\n" do
    if procs.any (fun p => line.startsWith s!"procedure {p} (" ||
        line.startsWith s!"rec procedure {p} (") then keep := true
    if keep then IO.println line
    if line == "};" then keep := false
  match Core.typeCheck .quiet core with
  | .ok _ => IO.println "type check: ok"
  | .error e => IO.println s!"type check: {e}"

private def printedFunction (source : String) (name : String) : IO Unit := do
  let program ← (Strata.parseLaurelText "<cortex-contracts>" source : IO LaurelProgram)
  let cortex ← match Cortex.laurelToCortexForRun program with
    | .ok m => pure m
    | .error e => throw (IO.userError e)
  let core ← match Cortex.toCoreProgram cortex with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Cortex lowering failed: {e}")
  let lines := (toString (Std.format core)).splitOn "\n"
  let mut keep := 0
  for line in lines do
    if (line.splitOn name).length > 1 && (line.startsWith "function" || line.startsWith "func") then keep := 3
    if keep > 0 then
      IO.println line
      keep := keep - 1

private def entryOver (call : String) : String :=
  "\nprocedure run() entry\n  opaque\n{\n  " ++ call ++ "\n};\n"

private def alignUp := helpers ++ "
procedure alignUp(value: int, align: int) returns (res: int)
  requires if 0 <= value then value <= 1000000 else false
  requires if 1 <= align then align <= 4096 else false
  opaque
  ensures if value <= res
    then if res % align == 0 then res - value < align else false
    else false
{
  var t1: int := java?add_int32(value, align);
  var t2: int := java?sub_int32(t1, 1);
  var t3: int := t2 / align;
  var t4: int := java?mul_int32(t3, align);
  return t4
};
" ++ entryOver "var x: int := alignUp(10, 8)"

private def integerSqrt := helpers ++ "
procedure isqrt(n: int) returns (r: int)
  requires if 0 <= n then n <= 46340 else false
  opaque
  ensures if 0 <= r
    then if java?mul_int64(r, r) <= n
      then n < java?mul_int64(java?add_int64(r, 1), java?add_int64(r, 1))
      else false
    else false
{
  r := 0;
  {
    {
      var t1: int := java?add_int64(r, 1);
      var t2: int := java?add_int64(r, 1);
      var t3: int := java?mul_int64(t1, t2);
      if !(t3 <= n)
        then {
          exit join
        }
        else {
          r := java?add_int32(r, 1);
          goto bb5
        }
    }bb5
      invariant if 0 <= r then r <= 46340 else false
      invariant java?mul_int64(r, r) <= n
  }join;
  return r
};
" ++ entryOver "var x: int := isqrt(17)"

private def evenOdd := "
procedure isEven(n: int) returns (res: bool)
  requires n >= 0
  opaque
  ensures res == (n % 2 == 0)
{
  if n == 0
    then {
      return true
    };
  var t: int := n - 1;
  var x: bool := isOdd(t);
  return x
};

procedure isOdd(n: int) returns (res: bool)
  requires n >= 0
  opaque
  ensures res == (n % 2 == 1)
{
  if n == 0
    then {
      return false
    };
  var t: int := n - 1;
  var x: bool := isEven(t);
  return x
};
" ++ entryOver "var x: bool := isEven(4)"

private def recursiveMultiply := helpers ++ "
procedure mult(a: int, b: int) returns (res: int)
  requires if 0 <= a then a <= 1000 else false
  requires if 0 <= b then b <= 1000 else false
  opaque
  ensures res == java?mul_int32(a, b)
{
  if a == 0
    then {
      return 0
    };
  var t1: int := java?sub_int32(a, 1);
  var t2: int := mult(t1, b);
  var t3: int := java?add_int32(b, t2);
  return t3
};
" ++ entryOver "var x: int := mult(3, 4)"

private def ackermann := helpers ++ "
procedure ack(m: int, n: int) returns (res: int)
  requires if m >= 0 then n >= 0 else false
  opaque
  ensures res > 0
{
  if m == 0
    then {
      var t: int := n + 1;
      return t
    };
  if n == 0
    then {
      var t1: int := m - 1;
      var t2: int := ack(t1, 1);
      return t2
    };
  var t3: int := n - 1;
  var t4: int := ack(m, t3);
  var t5: int := m - 1;
  var t6: int := ack(t5, t4);
  return t6
};
" ++ entryOver "var x: int := ack(2, 3)"

private def mcCarthy91 := helpers ++ "
procedure mc91(n: int) returns (res: int)
  opaque
  ensures res == (if n > 100 then n - 10 else 91)
{
  if n > 100
    then {
      return n - 10
    };
  var t1: int := n + 11;
  var t2: int := mc91(t1);
  var t3: int := mc91(t2);
  return t3
};
" ++ entryOver "var x: int := mc91(50)"

/--
info: procedure alignUp (value : int, align : int, out res : int)
spec {
  requires [requires_0]: if int.le(0, value) then int.le(value, 1000000) else false;
  requires [requires_1]: if int.le(1, align) then int.le(align, 4096) else false;
  ensures [ensures_0]: if int.le(value, res) then !(align == 0) else true;
  ensures [ensures_1]: if if int.le(value, res) then !(align == 0) else true then if int.le(value, res) then if int.safeMod(res, align) == 0 then int.lt(int.sub(res, value), align) else false else false else true;
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var t1 : int;
    var t2 : int;
    var $c10 : int;
    goto $start;
  }
  $start: {
    call java?add_int32(value, align, out t1);
    call java?sub_int32(t1, 1, out t2);
    check [pre_9]: !(align == 0);
    branch (!(align == 0)) goto $pre_ok$13 else goto $pre_unmet$11;
  }
  $pre_ok$13: {
    $c10 := int.safeDiv(t2, align);
    goto $pre_join$12;
  }
  $pre_unmet$11: {
    havoc $c10;
    goto $pre_join$12;
  }
  $pre_join$12: {
    call java?mul_int32($c10, align, out res);
    goto $region$15;
  }
  $region$15: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed alignUp ["alignUp"]

/--
info: procedure isqrt (n : int, out r : int)
spec {
  requires [requires_0]: if int.le(0, n) then int.le(n, 46340) else false;
  ensures [ensures_0]: if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true;
  ensures [ensures_1]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true else true;
  ensures [ensures_2]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true then if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true else true else true;
  ensures [ensures_3]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true else true else true else true;
  ensures [ensures_4]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true else true else true else true else true;
  ensures [ensures_5]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true else true else true else true else true else true;
  ensures [ensures_6]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.mul(java?add_int64$asFunction(r, 1), java?add_int64$asFunction(r, 1)), int.neg(9223372036854775808)) else true else true else true else true else true else true else true else true;
  ensures [ensures_7]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.mul(java?add_int64$asFunction(r, 1), java?add_int64$asFunction(r, 1)), int.neg(9223372036854775808)) else true else true then if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.mul(java?add_int64$asFunction(r, 1), java?add_int64$asFunction(r, 1)), 9223372036854775807) else true else true else true else true else true else true else true else true else true;
  ensures [ensures_8]: if if int.le(0, r) then int.ge(int.mul(r, r), int.neg(9223372036854775808)) else true then if if int.le(0, r) then int.le(int.mul(r, r), 9223372036854775807) else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.add(r, 1), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.add(r, 1), 9223372036854775807) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.ge(int.mul(java?add_int64$asFunction(r, 1), java?add_int64$asFunction(r, 1)), int.neg(9223372036854775808)) else true else true then if if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.le(int.mul(java?add_int64$asFunction(r, 1), java?add_int64$asFunction(r, 1)), 9223372036854775807) else true else true then if int.le(0, r) then if int.le(java?mul_int64$asFunction(r, r), n) then int.lt(n, java?mul_int64$asFunction(java?add_int64$asFunction(r, 1), java?add_int64$asFunction(r, 1))) else false else false else true else true else true else true else true else true else true else true;
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var t1 : int;
    var t2 : int;
    var t3 : int;
    goto $start;
  }
  $start: {
    r := 0;
    goto join$start$9;
  }
  join$start$9: {
    goto bb5$start$11;
  }
  @[loopInvariant = ((if int.le(0, r) then int.le(r, 46340) else false)), loopInvariant = ((int.ge(int.mul(r, r), int.neg(9223372036854775808)))), loopInvariant = ((if int.ge(int.mul(r, r), int.neg(9223372036854775808)) then int.le(int.mul(r, r), 9223372036854775807) else true)), loopInvariant = ((if int.ge(int.mul(r, r), int.neg(9223372036854775808)) then if int.le(int.mul(r, r), 9223372036854775807) then int.le(java?mul_int64$asFunction(r, r), n) else true else true))] bb5$start$11: {
    call java?add_int64(r, 1, out t1);
    call java?add_int64(r, 1, out t2);
    call java?mul_int64(t1, t2, out t3);
    branch (!(int.le(t3, n))) goto $then$13 else goto $else$14;
  }
  $then$13: {
    goto $region$16;
  }
  $region$16: {
    goto join$end$10;
  }
  $else$14: {
    call java?add_int32(r, 1, out r);
    goto $region$19;
  }
  $region$19: {
    goto bb5$start$11;
  }
  join$end$10: {
    goto $region$21;
  }
  $region$21: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed integerSqrt ["isqrt"]

/--
info: rec procedure isEven (n : int, out res : bool)
spec {
  requires [requires_0]: int.ge(n, 0);
  ensures [ensures_0]: !(2 == 0);
  ensures [ensures_1]: if !(2 == 0) then res == (int.safeMod(n, 2) == 0) else true;
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var t : int;
    goto $start;
  }
  $start: {
    branch (n == 0) goto $then$0 else goto $else$1;
  }
  $then$0: {
    res := true;
    goto $region$3;
  }
  $region$3: {
    goto $return;
  }
  $else$1: {
    goto $endif$2;
  }
  $endif$2: {
    t := int.sub(n, 1);
    call isOdd(t, out res);
    goto $region$6;
  }
  $region$6: {
    goto $return;
  }
  $return: {
    return;
  }
}
procedure isOdd (n : int, out res : bool)
spec {
  requires [requires_0]: int.ge(n, 0);
  ensures [ensures_0]: !(2 == 0);
  ensures [ensures_1]: if !(2 == 0) then res == (int.safeMod(n, 2) == 1) else true;
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var t : int;
    goto $start;
  }
  $start: {
    branch (n == 0) goto $then$9 else goto $else$10;
  }
  $then$9: {
    res := false;
    goto $region$12;
  }
  $region$12: {
    goto $return;
  }
  $else$10: {
    goto $endif$11;
  }
  $endif$11: {
    t := int.sub(n, 1);
    call isEven(t, out res);
    goto $region$15;
  }
  $region$15: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed evenOdd ["isEven", "isOdd"]

/--
info: procedure mult (a : int, b : int, out res : int)
spec {
  requires [requires_0]: if int.le(0, a) then int.le(a, 1000) else false;
  requires [requires_1]: if int.le(0, b) then int.le(b, 1000) else false;
  ensures [ensures_0]: int.ge(int.mul(a, b), int.neg(2147483648));
  ensures [ensures_1]: if int.ge(int.mul(a, b), int.neg(2147483648)) then int.le(int.mul(a, b), 2147483647) else true;
  ensures [ensures_2]: if int.ge(int.mul(a, b), int.neg(2147483648)) then if int.le(int.mul(a, b), 2147483647) then res == java?mul_int32$asFunction(a, b) else true else true;
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var t1 : int;
    var t2 : int;
    goto $start;
  }
  $start: {
    branch (a == 0) goto $then$9 else goto $else$10;
  }
  $then$9: {
    res := 0;
    goto $region$12;
  }
  $region$12: {
    goto $return;
  }
  $else$10: {
    goto $endif$11;
  }
  $endif$11: {
    call java?sub_int32(a, 1, out t1);
    call mult(t1, b, out t2);
    call java?add_int32(b, t2, out res);
    goto $region$15;
  }
  $region$15: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed recursiveMultiply ["mult"]

/--
info: procedure ack (m : int, n : int, out res : int)
spec {
  requires [requires_0]: if int.ge(m, 0) then int.ge(n, 0) else false;
  ensures [ensures_0]: int.gt(res, 0);
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var t : int;
    var t1 : int;
    var t3 : int;
    var t4 : int;
    var t5 : int;
    goto $start;
  }
  $start: {
    branch (m == 0) goto $then$0 else goto $else$1;
  }
  $then$0: {
    t := int.add(n, 1);
    res := t;
    goto $region$3;
  }
  $region$3: {
    goto $return;
  }
  $else$1: {
    goto $endif$2;
  }
  $endif$2: {
    branch (n == 0) goto $then$6 else goto $else$7;
  }
  $then$6: {
    t1 := int.sub(m, 1);
    call ack(t1, 1, out res);
    goto $region$9;
  }
  $region$9: {
    goto $return;
  }
  $else$7: {
    goto $endif$8;
  }
  $endif$8: {
    t3 := int.sub(n, 1);
    call ack(m, t3, out t4);
    t5 := int.sub(m, 1);
    call ack(t5, t4, out res);
    goto $region$12;
  }
  $region$12: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed ackermann ["ack"]

/--
info: procedure mc91 (n : int, out res : int)
spec {
  ensures [ensures_0]: res == (if int.gt(n, 100) then int.sub(n, 10) else 91);
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    var t1 : int;
    var t2 : int;
    goto $start;
  }
  $start: {
    branch (int.gt(n, 100)) goto $then$0 else goto $else$1;
  }
  $then$0: {
    res := int.sub(n, 10);
    goto $region$3;
  }
  $region$3: {
    goto $return;
  }
  $else$1: {
    goto $endif$2;
  }
  $endif$2: {
    t1 := int.add(n, 11);
    call mc91(t1, out t2);
    call mc91(t2, out res);
    goto $region$6;
  }
  $region$6: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed mcCarthy91 ["mc91"]

private def run (source : String) : IO Unit := do
  let program ← (Strata.parseLaurelText "<cortex-contracts>" source : IO LaurelProgram)
  match Cortex.interpretEntries program 10000 with
  | .ok outcome =>
    if outcome.diagnostics.isEmpty && outcome.errors.isEmpty then IO.println "passed"
    for d in outcome.diagnostics do IO.println d.message
    for (p, e) in outcome.errors do IO.println s!"error: '{p}': {e}"
  | .error e => IO.println s!"error: {e}"

/-- info: passed -/
#guard_msgs in
#eval run integerSqrt

/-- info: passed -/
#guard_msgs in
#eval run alignUp

private def badInvariant := (integerSqrt.replace "invariant java?mul_int64(r, r) <= n" "invariant r <= 3")

/--
info: loop invariant does not hold
-/
#guard_msgs in
#eval run badInvariant

private def overflowInPostcondition := helpers ++ "
procedure big() returns (res: int)
  opaque
  ensures java?add_int32(res, 1) > 0
{
  return 2147483647
};
" ++ entryOver "var x: int := big()"

/--
info: no int overflow on '+' does not hold
-/
#guard_msgs in
#eval run overflowInPostcondition

private def failingPostcondition := "
procedure f(x: int) returns (res: int)
  opaque
  ensures res > x
{
  return x
};
" ++ entryOver "var y: int := f(1)"

/--
info: postcondition does not hold
-/
#guard_msgs in
#eval run failingPostcondition

private def invariantOverDeadLocal (value : String) := "
procedure f() returns (r: int)
  opaque
{
  var k: int := 5;
  r := 0;
  {
    {
      if r >= 1
        then {
          exit done
        }
        else {
          r := r + 1;
          goto lp
        }
    }lp
      invariant k == " ++ value ++ "
  }done;
  return r
};
" ++ entryOver "var x: int := f()"

/-- info: passed -/
#guard_msgs in
#eval run (invariantOverDeadLocal "5")

/--
info: loop invariant does not hold
-/
#guard_msgs in
#eval run (invariantOverDeadLocal "6")

private def invariantOverGlobal := "
var g: int := 5

procedure f() returns (r: int)
  opaque
  modifies *
{
  r := 0;
  {
    {
      if r >= 1
        then {
          exit done
        }
        else {
          r := r + 1;
          goto lp
        }
    }lp
      invariant g == 5
  }done;
  return r
};
" ++ entryOver "var x: int := f()"

/-- info: passed -/
#guard_msgs in
#eval run invariantOverGlobal

private def invariantOverParameterCopy := "
procedure f(n: int) returns (r: int)
  opaque
{
  var m: int := n;
  r := 0;
  {
    {
      if r >= n
        then {
          exit done
        }
        else {
          r := r + 1;
          goto lp
        }
    }lp
      invariant r <= m
  }done;
  return r
};
" ++ entryOver "var x: int := f(3)"

/-- info: passed -/
#guard_msgs in
#eval run invariantOverParameterCopy

private def throwingPostcondition := "
composite Exn { var code: int }

procedure t(b: bool) returns (r: int)
  throws (e: Exn)
  opaque
  ensures r > 0
{
  if b
    then {
      var ex: Exn := new Exn;
      throw ex
    };
  r := 1
};

procedure run() entry
  opaque
  modifies *
{
  var x: int := t(false)
};
"

/--
info: procedure t (b : bool, out r : int, out $thrown : bool, out $exc : $Composite, inout $heap : $Heap)
spec {
  ensures [ensures_0]: $thrown || int.gt(r, 0);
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
    var $c3 : $Composite;
    goto $start;
  }
  $start: {
    branch (b) goto $then$0 else goto $else$1;
  }
  $uncaught$exn0: {
    $exc := $exv;
    $thrown := true;
    goto $exnExit;
  }
  $then$0: {
    assume [$heapNextNonneg]: int.le(0, $Heap..nextReference!($heap));
    $c3 := $MkComposite($Heap..nextReference!($heap), Exn$TypeTag);
    assume [Heap.new_tag]: $tagOfRef($Heap..nextReference!($heap)) == Exn$TypeTag;
    $heap := $MkHeap($Heap..data!($heap), int.add($Heap..nextReference!($heap), 1));
    $exv := $c3;
    goto $uncaught$exn0;
  }
  $else$1: {
    goto $endif$2;
  }
  $endif$2: {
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
#eval printed throwingPostcondition ["t"]

private def nestedWrapper := "
procedure twice(x: int) returns (r: int)
{
  {
    {
      return x + x
    }
  }
};

procedure f(n: int) returns (res: int)
  opaque
  ensures res == twice(n)
{
  return n + n
};
" ++ entryOver "var x: int := f(3)"

/-- info: passed -/
#guard_msgs in
#eval run nestedWrapper

private def nestedQuantifiers := "
procedure f(n: int) returns (r: int)
  requires forall(i: int) => i == n ==> (forall(i: int) => i == n)
  opaque
{
  return n + 1
};
" ++ entryOver "var y: int := f(1)"

/--
info: procedure f (n : int, out r : int)
spec {
  requires [requires_0]: forall i : int :: (if i == n then forall i : int :: i == n else true);
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    r := int.add(n, 1);
    goto $region$0;
  }
  $region$0: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed nestedQuantifiers ["f"]

private def siblingQuantifiers := "
procedure f(n: int) returns (r: int)
  opaque
  ensures (forall(i: int) => i > n ==> i + r > n) && (forall(i: int) => i < r ==> i < r + 1)
{
  return n + 1
};
" ++ entryOver "var y: int := f(1)"

/--
info: procedure f (n : int, out r : int)
spec {
  ensures [ensures_0]: if forall i : int :: (if int.gt(i, n) then int.gt(int.add(i, r), n) else true) then forall i : int :: (if int.lt(i, r) then int.lt(i, int.add(r, 1)) else true) else false;
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    r := int.add(n, 1);
    goto $region$0;
  }
  $region$0: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed siblingQuantifiers ["f"]

private def doWhile (invariant : String) := "
procedure f() returns (r: int)
  opaque
{
  r := 0;
  do {
    r := r + 1
  } while (r < 3) invariant " ++ invariant ++ ";
  return r
};
" ++ entryOver "var x: int := f()"

/--
info: loop invariant does not hold
-/
#guard_msgs in
#eval run (doWhile "r >= 1")

/-- info: passed -/
#guard_msgs in
#eval run (doWhile "r <= 2")

private def divisionByZeroInPostcondition := "
procedure g(d: int) returns (r: int)
  opaque
  ensures r / d >= 0
{
  return 1
};
" ++ entryOver "var y: int := g(0)"

/--
info: divisor is non-zero does not hold
-/
#guard_msgs in
#eval run divisionByZeroInPostcondition

private def helperWithLocal := "
procedure h(x: int) returns (r: int)
{
  var t: int := x + 1;
  return t
};

procedure f(x: int) returns (r: int)
  opaque
  ensures r == h(x)
{
  return x + 1
};
" ++ entryOver "var y: int := f(1)"

/-- info: passed -/
#guard_msgs in
#eval run helperWithLocal

private def entryPostconditionOverGlobal := "
var g: int := 5

procedure main() entry
  opaque
  ensures g == 5
  modifies *
{
  check g == 5
};
"

/--
info: error: Laurel resolution failed: [the contract of entry procedure 'main' cannot use file-scope globals: an entry procedure initializes its globals as locals inside its body, which contracts cannot see]
-/
#guard_msgs in
#eval run entryPostconditionOverGlobal

private def verified (source : String) : IO Unit := do
  let program ← (Strata.parseLaurelText "<cortex-contracts>" source : IO LaurelProgram)
  let cortex ← match Cortex.laurelToCortexForRun program with
    | .ok m => pure m
    | .error e => throw (IO.userError e)
  let core ← match Cortex.toCoreProgram cortex with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Cortex lowering failed: {e}")
  let options : Core.VerifyOptions := { Core.VerifyOptions.default with vcgen := .symexec .default, verbose := .quiet }
  let results ← IO.FS.withTempDir fun dir => do
    match ← (Core.verify core dir options).toBaseIO with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{e}")
  let failed := results.filter (!·.isSuccess)
  if failed.isEmpty then IO.println s!"all {results.size} goals passed"
  for r in failed do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/--
info: all 26 goals passed
-/
#guard_msgs in
#eval verified integerSqrt

/--
info: all 14 goals passed
-/
#guard_msgs in
#eval verified alignUp

/--
info: all 12 goals passed
-/
#guard_msgs in
#eval verified evenOdd

/--
info: all 11 goals passed
-/
#guard_msgs in
#eval verified recursiveMultiply

/--
info: all 5 goals passed
-/
#guard_msgs in
#eval verified ackermann

/--
info: all 1 goals passed
-/
#guard_msgs in
#eval verified mcCarthy91

/--
info: ensures_8: ❓ unknown
$__cfgLoopElimAssert_maintain_bb5$start$11_$region$19_1: ❓ unknown
-/
#guard_msgs in
#eval verified badInvariant

/--
info: ensures_0: ❌ fail
-/
#guard_msgs in
#eval verified failingPostcondition

/-- `source` translated to Core through Cortex for the verifier (`Cortex.translate`), with the
procedures `procs` printed when it is not empty, and the verdict of each goal that does not pass,
or the number of goals when all pass. -/
private def translatedVerified (source : String) (procs : List String := []) : IO Unit := do
  let program ← (Strata.parseLaurelText "<cortex-contracts>" source : IO LaurelProgram)
  let core ← match Cortex.translate {} program with
    | (some c, _) => pure c
    | (none, ms) => throw (IO.userError s!"{ms.map (·.message)}")
  let mut keep := false
  for line in (toString (Std.format core)).splitOn "\n" do
    if procs.any (fun p => line.startsWith s!"procedure {p} (") then keep := true
    if keep then IO.println line
    if line == "};" then keep := false
  let options : Core.VerifyOptions :=
    { Core.VerifyOptions.default with vcgen := .symexec .default, verbose := .quiet }
  let results ← IO.FS.withTempDir fun dir => do
    match ← (Core.verify core dir options).toBaseIO with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{e}")
  let failed := results.filter (!·.isSuccess)
  if failed.isEmpty then IO.println s!"all {results.size} goals passed"
  for r in failed do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/-- A loop that assigns its input `n` and whose invariant reads `n`. `CopyAssignedInputs` renames
`n` to its copy `$copy$n` in the invariant as in the loop body, so the invariant constrains the
variable that the loop updates: `n := n - 3` does not maintain `n >= 0`, and the assertion after
the loop follows from the invariant and the exit condition. -/
private def invariantOverAssignedInput := "
procedure f(n: int) returns (r: int)
  requires n >= 0
  opaque
{
  r := 0;
  {
    {
      if n <= 0
        then {
          exit done
        }
        else {
          n := n - 3;
          goto lp
        }
    }lp
      invariant n >= 0
  }done;
  check n == 0;
  return r
};
"

/--
info: procedure f (n : int, out r : int)
spec {
  requires [requires_0]: int.ge(n, 0);
  } cfg $heap$entry {
  $heap$entry: {
    var $copy$n : int := n;
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    r := 0;
    goto done$start$0;
  }
  done$start$0: {
    goto lp$start$2;
  }
  @[loopInvariant = ((int.ge($copy$n, 0)))] lp$start$2: {
    branch (int.le($copy$n, 0)) goto $then$4 else goto $else$5;
  }
  $then$4: {
    goto $region$7;
  }
  $region$7: {
    goto done$end$1;
  }
  $else$5: {
    $copy$n := int.sub($copy$n, 3);
    goto $region$10;
  }
  $region$10: {
    goto lp$start$2;
  }
  done$end$1: {
    check [assert_12]: $copy$n == 0;
    goto $region$13;
  }
  $region$13: {
    goto $return;
  }
  $return: {
    return;
  }
};
$__cfgLoopElimAssert_maintain_lp$start$2_$region$10_0: ❓ unknown
-/
#guard_msgs in
#eval translatedVerified invariantOverAssignedInput ["f"]

private def quantifierBinderSharesParameterName := "
procedure f(i: int) returns (r: int)
  requires i > 0 && (forall(i: int) => i * i >= 0)
  opaque
{
  return i
};
" ++ entryOver "var y: int := f(1)"

/--
info: procedure f (i : int, out r : int)
spec {
  requires [requires_0]: if int.gt(i, 0) then forall i : int :: int.ge(int.mul(i, i), 0) else false;
  } cfg $heap$entry {
  $heap$entry: {
    goto $exnEntry;
  }
  $exnEntry: {
    goto $entry;
  }
  $entry: {
    goto $start;
  }
  $start: {
    r := i;
    goto $region$0;
  }
  $region$0: {
    goto $return;
  }
  $return: {
    return;
  }
};
type check: ok
-/
#guard_msgs in
#eval printed quantifierBinderSharesParameterName ["f"]

private def helperLocalSharesBinderName := "
procedure h(x: int) returns (r: bool)
{
  var i: int := x;
  return forall(i: int) => i == x
};

procedure f(n: int) returns (r: int)
  requires h(n)
  opaque
{
  return n
};
" ++ entryOver "var y: int := f(5)"

/--
info: function h$asFunction (x : int) : bool {
  forall i : int :: i == x
}
-/
#guard_msgs in
#eval printedFunction helperLocalSharesBinderName "h$asFunction"

private def nestedDivisionByZero := "
procedure g(d: int, e: int) returns (r: int)
  opaque
  ensures r / (d / e) >= 0
{
  return 1
};
" ++ entryOver "var y: int := g(1, 0)"

/--
info: divisor is non-zero does not hold
-/
#guard_msgs in
#eval run nestedDivisionByZero

private def transparentOverConstrainedType := "
constrained pos = x: int where x > 0 witness 1

procedure inc(x: pos) returns (r: pos)
{
  return x + 1
};

procedure f() returns (r: int)
  opaque
{
  var a: pos := inc(1);
  check a == 2;
  return a
};
" ++ entryOver "var x: int := f()"

/-- info: type check: ok -/
#guard_msgs in
#eval printed transparentOverConstrainedType []

/-- info: passed -/
#guard_msgs in
#eval run transparentOverConstrainedType

private def transparentOverComposite := "
composite Cell { var v: int }

procedure same(c: Cell) returns (r: Cell)
{
  return c
};

procedure f() returns (r: int)
  opaque
  modifies *
{
  var c: Cell := new Cell;
  var d: Cell := same(c);
  return 0
};

procedure run() entry
  opaque
  modifies *
{
  var x: int := f()
};
"

/-- info: type check: ok -/
#guard_msgs in
#eval printed transparentOverComposite []

/-- info: passed -/
#guard_msgs in
#eval run transparentOverComposite

private def transparentReadingAGlobal := "
var g: int := 5

procedure getG() returns (r: int)
{
  return g
};

procedure f() returns (r: int)
  opaque
  modifies *
{
  var a: int := getG();
  g := g + 1;
  var b: int := getG();
  check a == b;
  return a
};

procedure run() entry
  opaque
  modifies *
{
  var x: int := f()
};
"

/-- info: type check: ok -/
#guard_msgs in
#eval printed transparentReadingAGlobal []

/--
info: assertion does not hold
-/
#guard_msgs in
#eval run transparentReadingAGlobal

private def transparentQuantifyingOverConstrainedType := "
constrained pos = x: int where x > 0 witness 1

procedure allBigger(x: int) returns (r: bool)
{
  return forall(c: pos) => c > x
};

procedure f() returns (r: int)
  opaque
{
  var a: bool := allBigger(0);
  return 0
};
" ++ entryOver "var x: int := f()"

/-- info: type check: ok -/
#guard_msgs in
#eval printed transparentQuantifyingOverConstrainedType []

private def recursiveAroundManyCalls := "
procedure g(x: int) returns (r: int)
{
  return x + 1
};

procedure f(x: int) returns (r: int)
{
  return if x <= 0 then 0 else " ++ String.intercalate " + " (List.replicate 20 "g(x)") ++ " + f(x - 1) + " ++ String.intercalate " + " (List.replicate 20 "g(x)") ++ "
};
" ++ entryOver "var y: int := f(2)"

/-- info: type check: ok -/
#guard_msgs in
#eval printed recursiveAroundManyCalls []

/-- info: passed -/
#guard_msgs in
#eval run recursiveAroundManyCalls

private def verifiedLocated (source : String) (reachableOnly : Bool := true) : IO Unit := do
  let program ← (Strata.parseLaurelText "<cortex-contracts>" source : IO LaurelProgram)
  let cortex ← match Cortex.laurelToCortexForRun program {} reachableOnly with
    | .ok m => pure m
    | .error e => throw (IO.userError e)
  let core ← match Cortex.toCoreProgram cortex with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"Cortex lowering failed: {e}")
  let options : Core.VerifyOptions := { Core.VerifyOptions.default with vcgen := .symexec .default, verbose := .quiet }
  let results ← IO.FS.withTempDir fun dir => do
    match ← (Core.verify core dir options).toBaseIO with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{e}")
  let failed := results.filter (!·.isSuccess)
  if failed.isEmpty then IO.println s!"all {results.size} goals passed"
  for r in failed do
    let where_ := if (Imperative.getFileRange r.obligation.metadata).isSome then "located" else "unlocated"
    IO.println s!"{r.obligation.label}: {r.formatOutcome} {where_}"

private def unreachableFromEntry := "
procedure wrong(x: int) returns (r: int)
  requires x > 0
  opaque
  ensures r > x
{
  return x - 1
};

procedure main() entry
  opaque
{
};
"

/-- info: all 0 goals passed -/
#guard_msgs in
#eval verifiedLocated unreachableFromEntry

/-- info: ensures_0: ❌ fail located -/
#guard_msgs in
#eval verifiedLocated unreachableFromEntry (reachableOnly := false)

/--
info: ensures_8: ❓ unknown located
$__cfgLoopElimAssert_maintain_bb5$start$11_$region$19_1: ❓ unknown located
-/
#guard_msgs in
#eval verifiedLocated badInvariant

private def invariantOnAPlainBlock := "
procedure f(n: int) returns (r: int)
  opaque
{
  r := 0;
  {
    r := n;
    if r > 5 then {
      exit L
    };
    r := r + 1
  }L
    invariant r == 100;
  return r
};
" ++ entryOver "var x: int := f(3)"

/--
info:

Obligation invariant_0: failed!

Result obtained during evaluation.
invariant_0: ❌ fail located
-/
#guard_msgs in
#eval verifiedLocated invariantOnAPlainBlock

private def twinBodyObligation := "
procedure half(x: int, d: int) returns (r: int)
{
  return x / d
};

procedure g(d: int) returns (r: int)
  opaque
  ensures half(r, d) >= 0
{
  return 1
};
" ++ entryOver "var y: int := g(0)"

/--
info: divisor is non-zero does not hold
-/
#guard_msgs in
#eval run twinBodyObligation

private def returningConditionalHelper (result : String) := "
procedure pick(x: int) returns (r: int)
  opaque
{
  if x > 0 then {
    return 1
  } else {
    return 2
  }
};

procedure f(x: int) returns (r: int)
  opaque
  ensures r == pick(x)
{
  return " ++ result ++ "
};
" ++ entryOver "var y: int := f(5)"

/-- info: passed -/
#guard_msgs in
#eval run (returningConditionalHelper "1")

/-- info: postcondition does not hold -/
#guard_msgs in
#eval run (returningConditionalHelper "2")

private def unusedLocalWithDivision (d : String) := "
procedure h(x: int, d: int) returns (r: int)
{
  var t: int := x / d;
  return 5
};

procedure g(d: int) returns (r: int)
  opaque
  ensures r == h(1, d)
{
  return 5
};
" ++ entryOver ("var y: int := g(" ++ d ++ ")")

/-- info: divisor is non-zero does not hold -/
#guard_msgs in
#eval run (unusedLocalWithDivision "0")

/-- info: passed -/
#guard_msgs in
#eval run (unusedLocalWithDivision "2")

private def fallThrough (n : Nat) : String :=
  String.intercalate "\n" (List.replicate n "  if x > 1 then {\n    var z: int := x\n  };")

private def manyFallThroughs (n : Nat) := "
procedure h(x: int) returns (r: int)
{
" ++ fallThrough n ++ "
  return x
};

procedure f(x: int) returns (r: int)
  opaque
  ensures r == h(x)
{
  return x
};
" ++ entryOver "var y: int := f(5)"

/-- info: passed -/
#guard_msgs in
#eval run (manyFallThroughs 3)

/--
info: error: Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'h' in a contract has no pure form: its body is not a single returned expression]
-/
#guard_msgs in
#eval run (manyFallThroughs 16)

private def assertingHelper := "
procedure h(x: int) returns (r: int)
{
  check x > 0;
  return x
};

procedure f(x: int) returns (r: int)
  opaque
  ensures r == h(x)
{
  return x
};
" ++ entryOver "var y: int := f(0)"

/--
info: error: Laurel to Cortex translation failed: [Cortex does not support a call of procedure 'h' in a contract has no pure form: its body is not a single returned expression]
-/
#guard_msgs in
#eval run assertingHelper

/--
info: ["ensures_0", "kept", "ensures_2"]
-/
#guard_msgs in
#eval
  let post (label : String) : Cortex.Postcondition := { label, cond := Cortex.mkFvar "r" }
  let p : Cortex.Procedure :=
    { name := "p", inputs := [], outputs := [], throws := none, body := none,
      ensures := [post "", post "kept", post ""] }
  IO.println (repr (Cortex.Interp.ensuresChecks p).keys)

private def callsBodilessWrongly := "
procedure lib(x: int) returns (r: int) requires x > 0 opaque ensures r > x;
procedure caller() returns (r: int) opaque ensures r == 0 { var t: int := lib(0); return 0 };
"

/--
info: $__callElimAssert_requires_0_5: ❌ fail located
-/
#guard_msgs in
#eval verifiedLocated callsBodilessWrongly (reachableOnly := false)

private def reliesOnBodilessEnsures := "
procedure lib(x: int) returns (r: int) requires x > 0 opaque ensures r > x;
procedure caller() returns (r: int) opaque ensures r > 1 { var t: int := lib(1); return t };
"

/-- info: all 2 goals passed -/
#guard_msgs in
#eval verifiedLocated reliesOnBodilessEnsures (reachableOnly := false)

private def runsIntoBodilessPrecondition := "
procedure lib(x: int) returns (r: int) requires x > 0 opaque ensures r > x;
procedure main() entry opaque { var t: int := lib(0) };
"

/--
info: the interpreter fails here: a call to 'lib', which has no body to run
error: 'main': a call to 'lib', which has no body to run
-/
#guard_msgs in
#eval run runsIntoBodilessPrecondition

private def capturedBy (binder : String) := s!"
procedure f(x: int) returns (r: int)
  requires \{ var j: int := x; forall({binder}: int) => j != {binder} + 1 }
  opaque
\{
  return x
};

procedure caller() returns (r: int) opaque \{ var t: int := f(5); return t };
"

/-- info: $__callElimAssert_requires_0_2: ❌ fail located -/
#guard_msgs in
#eval verifiedLocated (capturedBy "x") (reachableOnly := false)

/-- info: $__callElimAssert_requires_0_2: ❌ fail located -/
#guard_msgs in
#eval verifiedLocated (capturedBy "z") (reachableOnly := false)

private def postCapturedBy (binder : String) := s!"
procedure f(x: int) returns (r: int)
  opaque
  ensures \{ var j: int := x; forall({binder}: int) => j != {binder} + 1 }
\{
  return x
};
"

/-- info: ensures_0: ❌ fail located -/
#guard_msgs in
#eval verifiedLocated (postCapturedBy "x") (reachableOnly := false)

/-- info: ensures_0: ❌ fail located -/
#guard_msgs in
#eval verifiedLocated (postCapturedBy "z") (reachableOnly := false)

private def refusal (source : String) : IO Unit := do
  let program ← (Strata.parseLaurelText "<cortex-contracts>" source : IO LaurelProgram)
  match Cortex.laurelToCortexForRun program with
  | .ok _ => IO.println "ok"
  | .error e => IO.println e

private def checkedRequires := "
procedure f(x: int) returns (r: int)
  checked requires x > 0
  opaque
{
  check x > 0;
  return x
};
"

/-- info: Laurel to Cortex translation failed: [Cortex does not support a checked precondition of procedure 'f'] -/
#guard_msgs in
#eval refusal checkedRequires

private def checkedEnsures := "
procedure f(x: int) returns (r: int)
  opaque
  checked ensures r > 0
{
  return x
};
"

/-- info: Laurel to Cortex translation failed: [Cortex does not support a checked postcondition of procedure 'f'] -/
#guard_msgs in
#eval refusal checkedEnsures

private def freeRequires := "
procedure f(x: int) returns (r: int)
  free requires x > 0
  opaque
{
  check x > 0;
  return x
};

procedure caller() returns (r: int)
  opaque
{
  var t: int := f(-1);
  return t
};
"

/-- info: all 1 goals passed -/
#guard_msgs in
#eval verifiedLocated freeRequires (reachableOnly := false)

private def freeEnsures := "
procedure f(x: int) returns (r: int)
  opaque
  free ensures r > x
{
  return x
};

procedure caller() returns (r: int)
  opaque
  ensures r > 1
{
  var t: int := f(1);
  return t
};
"

/-- info: all 1 goals passed -/
#guard_msgs in
#eval verifiedLocated freeEnsures (reachableOnly := false)

private def freeEnsuresReadingTheHeap := "
composite Cell { var v: int }

procedure peek(c: Cell) returns (r: int)
  opaque
  free ensures c#v == r;

procedure main() entry
  opaque
  modifies *
{
  var c: Cell := new Cell;
  var t: int := 0
};
"

/-- info: ok -/
#guard_msgs in
#eval refusal freeEnsuresReadingTheHeap

/-! A postcondition that reads a field, on the default route: `LowerHeap` reads the field through
`$fromDynamic`, which `LowerDynamic` lowers in the contract as in the body. -/
private def ensuresReadingAField := "
composite Cell { var v: int }

procedure put(c: Cell)
  opaque
  ensures c#v == 5
  modifies c
{
  c#v := 5
};

procedure main() entry
  opaque
  modifies *
{
  var c: Cell := new Cell;
  put(c);
  check c#v == 5
};
"

/-- info: all 2 goals passed -/
#guard_msgs in
#eval verifiedLocated ensuresReadingAField

-- The postcondition is checked: a wrong one is not proved.
/--
info: ensures_0: ❓ unknown located
assert_3: ❓ unknown located
-/
#guard_msgs in
#eval verifiedLocated (ensuresReadingAField.replace "ensures c#v == 5" "ensures c#v == 6")

private def helperOverAnArray := "
procedure len(a: Array<int>) returns (r: int)
{
  return 1
};

procedure main() entry
  opaque
  modifies *
{
  var a: Array<int> := new Array<int>(3);
  var n: int := len(a)
};
"

/-- info: passed -/
#guard_msgs in
#eval run helperOverAnArray

end Cortex.ContractsTest
