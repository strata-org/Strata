/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.Helpers
import Strata.Languages.Core.Monadic.DenoteEquivTactic

namespace Core.Monadic.DenoteEquivTest

open Lean Strata Core.Monadic Core.Monadic.LeanVCGen.TestHelpers
open Imperative Imperative.Monadic Strata.Semantics.Monadic Lambda

def absPgm : StrataDDM.Program :=
#strata
program Core;
procedure abs1(x : int, out y : int)
{
  if (int.lt(x, 0)) {
    y := int.sub(0, x);
  } else {
    y := x;
  }
};
procedure abs2(x : int, out y : int)
{
  y := x;
  if (int.lt(y, 0)) {
    y := int.sub(0, y);
  }
};
procedure absExit(x : int, out y : int)
{
  done: {
    if (int.lt(x, 0)) {
      y := int.sub(0, x);
      exit done;
    }
    y := x;
  }
};
procedure absCFG(x : int, out y : int)
cfg entry {
  entry: {
    branch (int.ge(x, 0)) goto pos else goto neg;
  }
  pos: {
    y := x;
    goto done;
  }
  neg: {
    y := int.sub(0, x);
    goto done;
  }
  done: {
    return;
  }
};
procedure absCall(x : int, out y : int)
{
  call abs1(x, out y);
};
#end

def absP : Core.Program := tc absPgm

@[reducible] def absQ : Core.Program := quote_program% absP

/-- The absolute value by one `if` with two branches equals the one negating a copy. -/
theorem abs_equiv : DenoteEquivOn absQ (IntEnv ["x", "y"]) "abs1" "abs2" ["y"] := by
  denote_equiv

/-- The absolute value equals one that leaves a block by `exit` in its negative case. -/
theorem absExit_equiv : DenoteEquivOn absQ (IntEnv ["x", "y"]) "abs1" "absExit" ["y"] := by
  denote_equiv

/-- The structured absolute value equals one written as a CFG. -/
theorem absCFG_equiv : DenoteEquivOn absQ (IntEnv ["x", "y"]) "abs1" "absCFG" ["y"] := by
  denote_equiv

/-- The absolute value equals a procedure that calls it. -/
theorem absCall_equiv : DenoteEquivOn absQ (IntEnv ["x", "y"]) "abs1" "absCall" ["y"] := by
  denote_equiv

def max3Pgm : StrataDDM.Program :=
#strata
program Core;
procedure maxNested(x : int, y : int, z : int, out m : int)
{
  if (int.ge(x, y)) {
    if (int.ge(x, z)) { m := x; } else { m := z; }
  } else {
    if (int.ge(y, z)) { m := y; } else { m := z; }
  }
};
procedure maxSeq(x : int, y : int, z : int, out m : int)
{
  m := x;
  if (int.lt(m, y)) { m := y; }
  if (int.lt(m, z)) { m := z; }
};
procedure swapTemp(x : int, y : int, out a : int, out b : int)
{
  var t : int := x;
  a := y;
  b := t;
};
procedure swapArith(x : int, y : int, out a : int, out b : int)
{
  a := int.add(x, y);
  b := int.sub(a, y);
  a := int.sub(a, b);
};
#end

def max3P : Core.Program := tc max3Pgm

@[reducible] def max3Q : Core.Program := quote_program% max3P

/-- The maximum of three integers by nested `if`s equals the one by two `if`s in sequence. -/
theorem max3_equiv :
    DenoteEquivOn max3Q (IntEnv ["x", "y", "z", "m"]) "maxNested" "maxSeq" ["m"] := by
  denote_equiv

/-- A swap through a temporary local equals a swap by addition and subtraction. -/
theorem swap_equiv : DenoteEquivOn max3Q (IntEnvL ["x", "y", "a", "b"] ["t"]) "swapTemp"
    "swapArith" ["a", "b"] := by
  denote_equiv

/-! ## Misuse is reported -/

/-- error: denote_intro: the program has no procedure "abs" -/
#guard_msgs in
example : DenoteEquivOn absQ (IntEnv ["x", "y"]) "abs" "abss" ["y"] := by
  denote_equiv

def misusePgm : StrataDDM.Program :=
#strata
program Core;
procedure count(n : int, out y : int)
{
  y := 0;
  if (int.lt(0, n)) {
    call count(int.sub(n, 1), out y);
    y := int.add(y, 1);
  }
};
procedure countCall(n : int, out y : int)
{
  call count(n, out y);
};
procedure addOps(ops : int, hops : int, out y : int)
{
  y := int.add(ops, hops);
};
procedure addOpsRev(ops : int, hops : int, out y : int)
{
  y := int.add(hops, ops);
};
#end

def misuseP : Core.Program := tc misusePgm

@[reducible] def misuseQ : Core.Program := quote_program% misuseP

/-- error: denote_intro: the procedure count, which countCall reaches, is recursive; `denote_simp` would unfold its calls without end. Give a lemma about its meaning and pass `allow_recursive` -/
#guard_msgs in
example : DenoteEquivOn misuseQ (IntEnv ["n", "y"]) "countCall" "count" ["y"] := by
  denote_equiv

/-- The recursion check reduces the program to its quotation through any chain of definitions. -/
@[reducible] def misuseQ1 : Core.Program := misuseQ
@[reducible] def misuseQ2 : Core.Program := misuseQ1
@[reducible] def misuseQ3 : Core.Program := misuseQ2
@[reducible] def misuseQ4 : Core.Program := misuseQ3
@[reducible] def misuseQ5 : Core.Program := misuseQ4
@[reducible] def misuseQ6 : Core.Program := misuseQ5
@[reducible] def misuseQ7 : Core.Program := misuseQ6
@[reducible] def misuseQ8 : Core.Program := misuseQ7
@[reducible] def misuseQ9 : Core.Program := misuseQ8

/-- error: denote_intro: the procedure count, which countCall reaches, is recursive; `denote_simp` would unfold its calls without end. Give a lemma about its meaning and pass `allow_recursive` -/
#guard_msgs in
example : DenoteEquivOn misuseQ9 (IntEnv ["n", "y"]) "countCall" "count" ["y"] := by
  denote_equiv

/-- A procedure name given by a constant is reduced to its literal, so its recursion is checked. -/
def countName : String := "countCall"

/-- error: denote_intro: the procedure count, which countCall reaches, is recursive; `denote_simp` would unfold its calls without end. Give a lemma about its meaning and pass `allow_recursive` -/
#guard_msgs in
example : DenoteEquivOn misuseQ (IntEnv ["n", "y"]) countName "count" ["y"] := by
  denote_equiv

/-- `allow_recursive` lifts the recursion check. -/
example : DenoteEquivOn misuseQ (IntEnv ["n", "y"]) "count" "count" ["y"] := by
  denote_intro allow_recursive
  rfl

/-- error: denote_intro: the lookup of the procedure "abs1" does not evaluate; the program must be a quoted program (`quote_program%`) -/
#guard_msgs in
example : DenoteEquivOn absP (IntEnv ["x", "y"]) "abs1" "abs2" ["y"] := by
  denote_equiv

/-- `denote_equiv` refers to its hypotheses directly, so a variable `ops`, whose store equation is
    named `hops` like the operator-resolution hypothesis, does no harm. -/
theorem addOps_equiv : DenoteEquivOn misuseQ (IntEnv ["ops", "hops", "y"]) "addOps" "addOpsRev"
    ["y"] := by
  denote_equiv

/-- error: denote_intro: the name hops would be given to two hypotheses; rename the variable, or use `denote_equiv`, which does not rely on the names -/
#guard_msgs in
example : DenoteEquivOn misuseQ (IntEnv ["ops", "hops", "y"]) "addOps" "addOpsRev" ["y"] := by
  denote_intro

/-! ## CFG runs: branches that meet again, and a run that diverges -/

def cfgPgm : StrataDDM.Program :=
#strata
program Core;
procedure join(x : int, out y : int)
cfg entry {
  entry: {
    branch (int.lt(x, 0)) goto l1 else goto l2;
  }
  l1: {
    y := x;
    goto l3;
  }
  l2: {
    y := x;
    goto l3;
  }
  l3: {
    return;
  }
};
procedure setY(x : int, out y : int)
{
  y := x;
};
procedure countTo3(out y : int)
cfg start {
  start: {
    y := 0;
    goto head;
  }
  head: {
    branch (int.lt(y, 3)) goto body else goto fin;
  }
  body: {
    y := int.add(y, 1);
    goto head;
  }
  fin: {
    return;
  }
};
procedure set3(out y : int)
{
  y := 3;
};
procedure spin(x : int, out y : int)
cfg entry {
  entry: {
    branch (int.lt(x, 0)) goto again else goto fin;
  }
  again: {
    y := x;
    goto again;
  }
  fin: {
    y := x;
    return;
  }
};
#end

def cfgP : Core.Program := tc cfgPgm

@[reducible] def cfgQ : Core.Program := quote_program% cfgP

/-- Two branches that meet again at `l3`, in one environment, are not a cycle: the CFG `join`
    equals the assignment `setY`. -/
theorem join_equiv : DenoteEquivOn cfgQ (IntEnv ["x", "y"]) "join" "setY" ["y"] := by
  denote_equiv

/-- error: denote_cfg: the CFG run comes back to a block it has left, from the same environment, so it diverges: its loop needs a lemma in the lemma list -/
#guard_msgs in
example : DenoteEquivOn cfgQ (IntEnv ["x", "y"]) "spin" "setY" ["y"] := by
  denote_equiv

/-- A loop with a literal bound is run to its end: `head` is entered four times. -/
theorem countTo3_equiv : DenoteEquivOn cfgQ (IntEnv ["y"]) "countTo3" "set3" ["y"] := by
  denote_equiv

/-- error: denote_cfg: a path of the CFG run enters the block head more than 3 times: it goes around a loop whose bound is symbolic or large, which needs a lemma about the loop in the lemma list, or a larger `denote.maxBlockVisits` -/
#guard_msgs in
set_option denote.maxBlockVisits 3 in
example : DenoteEquivOn cfgQ (IntEnv ["y"]) "countTo3" "set3" ["y"] := by
  denote_equiv

end Core.Monadic.DenoteEquivTest
