/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.Helpers
import Strata.Languages.Core.Monadic.LeanVCGen.Env
import Strata.Languages.Core.Monadic.LeanVCGen.Driver
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

/-! # Wrong loop invariants, in both Lean modes

A goal is `valid` only with kernel-checked certificates, and a certificate of a program with a
loop proves the loop's invariant at every arrival at the loop. With the invariant `i ≤ n`, every
goal of `good` is `valid`. With a wrong invariant, no certificate of the procedure is accepted, so
every goal of the procedure is `unknown`, in both modes:

- `notPreserved`, whose invariant `i == 0` holds on entry but is not preserved;
- `falseOnEntry`, whose invariant `i == 1` is false on entry;
- `nestedWrong`, whose inner loop's invariant `j == 0` is not preserved;
- `cfgWrong`, a CFG loop whose cut-point assertion `y == 0` at the head of the block `loop` is not
  preserved;
- `cfgBadAnnot`, a CFG loop whose annotation `@[loopInvariant = (y == n + 100)]` on the block
  `loop` is false on entry.

`tc` rejects at elaboration a program that does not type-check (`mistyped`), so that no test
runs on the empty program.
-/

namespace Core.Monadic.LeanVCGen.WrongInvariantTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- `NP(n) returns (i)`, counting `i` up to `n` with the invariant `i == 0`. -/
def notPreservedPgm : StrataDDM.Program :=
#strata
program Core;
procedure NP(n : int, out i : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [done]: (i == n);
}
{
  i := 0;
  while (int.lt(i, n))
    invariant (i == 0)
  {
    i := int.add(i, 1);
  }
};
#end

/-- `notPreservedPgm`, type-checked. -/
def notPreserved : Core.Program := tc notPreservedPgm

/-- `FE(n) returns (i)`, counting `i` up to `n` with the invariant `i == 1`. -/
def falseOnEntryPgm : StrataDDM.Program :=
#strata
program Core;
procedure FE(n : int, out i : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [done]: (int.ge(i, n));
}
{
  i := 0;
  while (int.lt(i, n))
    invariant (i == 1)
  {
    i := int.add(i, 1);
  }
};
#end

/-- `falseOnEntryPgm`, type-checked. -/
def falseOnEntry : Core.Program := tc falseOnEntryPgm

/-- `NW(n) returns (i)`: an outer loop with the invariant `i ≤ n`, whose body runs an inner loop
with the invariant `j == 0`. -/
def nestedWrongPgm : StrataDDM.Program :=
#strata
program Core;
procedure NW(n : int, out i : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [done]: (i == n);
}
{
  var j : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    j := 0;
    while (int.lt(j, 2))
      invariant (j == 0)
    {
      j := int.add(j, 1);
    }
    i := int.add(i, 1);
  }
};
#end

/-- `nestedWrongPgm`, type-checked. -/
def nestedWrong : Core.Program := tc nestedWrongPgm

/-- `CW(n) returns (y)`, a CFG loop through the block `loop`, which asserts `y == 0` at its
head. -/
def cfgWrongPgm : StrataDDM.Program :=
#strata
program Core;
procedure CW(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures [done]: (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  loop: {
    assert [inv]: (y == 0);
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};
#end

/-- `cfgWrongPgm`, type-checked. -/
def cfgWrong : Core.Program := tc cfgWrongPgm

/-- `CB(n) returns (y)`, a CFG loop through the block `loop`, annotated with the invariant
`y == n + 100`, false on entry. -/
def cfgBadAnnotPgm : StrataDDM.Program :=
#strata
program Core;
procedure CB(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures [t]: true;
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  @[loopInvariant = (y == int.add(n, 100))]
  loop: {
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};
#end

/-- `cfgBadAnnotPgm`, type-checked. -/
def cfgBadAnnot : Core.Program := tc cfgBadAnnotPgm

/-- `OK(n) returns (i)`, `NP` with the invariant `i ≤ n`. -/
def goodPgm : StrataDDM.Program :=
#strata
program Core;
procedure OK(n : int, out i : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [done]: (i == n);
}
{
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
};
#end

/-- `goodPgm`, type-checked. -/
def good : Core.Program := tc goodPgm

/--
info: done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts good

/--
info: done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts good (mode := .step)

/--
info: done: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts notPreserved

/--
info: done: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts notPreserved (mode := .step)

/--
info: done: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts falseOnEntry

/--
info: done: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts falseOnEntry (mode := .step)

/--
info: done: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_1_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts nestedWrong

/--
info: done: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_1_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0: unknown (tactic)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts nestedWrong (mode := .step)

/--
info: inv: unknown (tactic)
done: unknown (tactic)
-/
#guard_msgs in
#eval verdicts cfgWrong

/--
info: inv: unknown (tactic)
done: unknown (tactic)
-/
#guard_msgs in
#eval verdicts cfgWrong (mode := .step)

/-- `MT(x) returns (y)`, which assigns a Boolean to the integer `y`. -/
def mistypedPgm : StrataDDM.Program :=
#strata
program Core;
procedure MT(x : int, out y : int)
{
  y := int.lt(x, 1);
};
#end

/-- error: tc: the program does not type-check: -/
#guard_msgs (substring := true) in
def mistyped : Core.Program := tc mistypedPgm

/-! The annotated CFG invariant `y == n + 100` is checked: its entry and maintenance goals, and the
postcondition, whose certificates prove the invariant at every arrival at `loop`, are unknown, in
both modes. -/

/--
info: $__cfgLoopElimAssert_entry_loop_0: unknown (tactic)
$__cfgLoopElimAssert_maintain_loop_body_0: unknown (tactic)
t: unknown (tactic)
-/
#guard_msgs in
#eval verdicts cfgBadAnnot

/--
info: $__cfgLoopElimAssert_entry_loop_0: unknown (tactic)
$__cfgLoopElimAssert_maintain_loop_body_0: unknown (tactic)
t: unknown (tactic)
-/
#guard_msgs in
#eval verdicts cfgBadAnnot (mode := .step)

end Core.Monadic.LeanVCGen.WrongInvariantTest

