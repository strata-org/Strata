/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples confirmed under `--vcgen usp` and `--vcgen uwp`

Under `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when replaying it fails
the check it was found for. Under passive VC generation the phase's back-link
(`passiveVCCexLink`) reads the run to replay off the model: the parameters' values on entry and
the values the procedure's nondeterministic steps choose along the model's path to the check
(`PassiveVC.passiveSeedW`). The phases before it have their links in the other orders
(`passiveVCGenLink`): those inserting checks map them back to what they check, opaque type
parameters replay with the generic functions, and the procedure filters and the termination
check use the direct link (`withDirectCexLink`), which rebuilds the counterexample at the
phase's input and checks it by running it there.

Each program is run under `usp`, `uwp` and, for comparison, `wp`:
- real failures, which need the model's choices (`❌ fail`);
- failures only an abstraction allows: a callee's contract, a cut loop (`❓ unknown`);
- procedures with CFG bodies, lifted across the passive VC phase to their bracketed CFG and
  compared with `--vcgen symexec`;
- generic code: a check through a generic function (`❌ fail`);
- covers, of structured and CFG bodies: reached with the model's choices (`✅ pass`), or only
  through a callee's contract (`❓ unknown`). -/

meta section

namespace Strata.CounterexamplePassiveVCTest

/-- The outcome of each result of `pgm` under gating with each VC generator of `vcs`. -/
private def gatingAll (pgm : StrataDDM.Program)
    (vcs : List (String × Core.VCGenMode) := [("usp", .usp), ("uwp", .uwp), ("wp", .wp)]) :
    IO Unit := do
  for (n, vc) in vcs do
    IO.println s!"{n}:"
    let options := { Core.VerifyOptions.quiet with vcgen := vc, celMode := .gating }
    match ← (Core.verify pgm (options := options)).toBaseIO with
    | .ok rs => for r in rs do IO.println s!"  {r.obligation.label}: {r.formatOutcome}"
    | .error e => IO.println s!"  error: {e}"

/-! ## Real failures -/

/-- `a2` fails when the second havoc chooses `y = 2`. -/
private def unboundChoice :=
#strata
program Core;
procedure R(out x : int, out y : int)
{
  havoc x;
  havoc y;
  assert [a2]: y != 2;
};
#end

/--
info: usp:
  a2: ❌ fail
uwp:
  a2: ❌ fail
wp:
  a2: ❌ fail
-/
#guard_msgs in
#eval gatingAll unboundChoice

/-- `notTen` fails on either branch (`i = 9` on the first, or the havoc choosing `10` on the
    second), and `post` on either (`i = 6`, or the havoc choosing `7`). -/
private def branches :=
#strata
program Core;
procedure B(i : int, out r : int)
spec { requires [pos]: int.gt(i, 0); ensures [post]: r != 7; }
{
  var c : bool;
  if (c) {
    r := int.add(i, 1);
  } else {
    havoc r;
    assume [above]: int.gt(r, i);
  }
  assert [notTen]: r != 10;
};
#end

/--
info: usp:
  notTen: ❌ fail
  post: ❌ fail
uwp:
  notTen: ❌ fail
  post: ❌ fail
wp:
  notTen: ❌ fail
  post: ❌ fail
-/
#guard_msgs in
#eval gatingAll branches

/-- A choice on the branch the failure does not take comes before one on the branch it takes,
    in program order: the seed holds only the choices on the model's path, so `b` gets the
    model's value. -/
private def untakenChoice :=
#strata
program Core;
procedure U(out a : int, out b : int)
{
  a := 0;
  b := 0;
  if * {
    havoc a;
  } else {
    havoc b;
    assert [bNot3]: b != 3;
  }
};
#end

/--
info: usp:
  bNot3: ❌ fail
uwp:
  bNot3: ❌ fail
wp:
  bNot3: ❌ fail
-/
#guard_msgs in
#eval gatingAll untakenChoice

/-- A failure behind an uninitialised local and an input the precondition constrains. -/
private def localAndInput :=
#strata
program Core;
procedure L(n : int)
spec { requires [big]: int.gt(n, 100); }
{
  var k : int;
  assume [kBelow]: int.lt(k, n);
  assert [gap]: int.lt(int.add(k, 50), n);
};
#end

/--
info: usp:
  gap: ❌ fail
uwp:
  gap: ❌ fail
wp:
  gap: ❌ fail
-/
#guard_msgs in
#eval gatingAll localAndInput

/-! ## Checks a phase inserts

A check that call elimination or the loop phases insert into a structured procedure is mapped
back to what it checks, as under `--vcgen wp`: a callee's precondition at the call, a loop
invariant on entry. -/

private def structuredInserted :=
#strata
program Core;
procedure Pos(x : int, out y : int)
spec { requires [xPos]: int.gt(x, 0); }
{
  y := x;
};
procedure Calls(a : int, out r : int)
{
  call Pos(a, out r);
};
procedure Loops(n : int, out i : int)
{
  i := n;
  while (int.lt(i, 10)) invariant int.le(0, i) { i := int.add(i, 1); }
};
#end

/--
info: usp:
  $__callElimAssert_xPos_2: ❌ fail
  insertLoopInvAssert_invariant_loop_4_0: ❌ fail (fail on 1 path, pass on 1 path): entry
uwp:
  $__callElimAssert_xPos_2: ❌ fail
  insertLoopInvAssert_invariant_loop_4_0: ❌ fail (fail on 1 path, pass on 1 path): entry
wp:
  $__callElimAssert_xPos_2: ❌ fail
  insertLoopInvAssert_invariant_loop_4_0: ❌ fail (fail on 1 path, pass on 1 path): entry
-/
#guard_msgs in
#eval gatingAll structuredInserted

/-! ## Failures only an abstraction allows -/

/-- `exact` holds, but call elimination replaces the call by the callee's contract, under which
    it fails. -/
private def weakContract :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec { ensures [grows]: int.gt(y, x); }
{
  y := int.add(x, 1);
};
procedure Caller(x : int, out y : int)
{
  call Inc(x, out y);
  assert [exact]: y == int.add(x, 1);
};
#end

/--
info: usp:
  grows: ✅ pass
  exact: ❓ unknown (counterexample not confirmed)
uwp:
  grows: ✅ pass
  exact: ❓ unknown (counterexample not confirmed)
wp:
  grows: ✅ pass
  exact: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval gatingAll weakContract

/-- `ten` holds, but fails once the loop is cut with an invariant too weak to show it
    (`i ≥ 0`, so `i ≥ 10` after the loop). -/
private def cutLoop :=
#strata
program Core;
procedure P(out i : int) {
  i := 0;
  while (int.lt(i, 10)) invariant int.le(0, i) { i := int.add(i, 1); }
  assert [ten]: i == 10;
};
#end

/--
info: usp:
  insertLoopInvAssert_invariant_loop_0_0: ✅ pass
  ten: ❓ unknown (counterexample not confirmed)
uwp:
  insertLoopInvAssert_invariant_loop_0_0: ✅ pass
  ten: ❓ unknown (counterexample not confirmed)
wp:
  insertLoopInvAssert_invariant_loop_0_0: ✅ pass
  ten: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval gatingAll cutLoop

/-! ## Generic code -/

/-- `polyBad` fails for every `x ≥ 0`, through the generic `idf`: the replay at the input of
    `genOpaqueTypeParams` (`segmentTopCexLink`) runs with the generic functions, which the
    monomorphized program below it has replaced by their instances. -/
private def genericCall :=
#strata
program Core;
function idf<T>(x : T) : T { x }
procedure poly(x : int) { assert [polyBad]: int.lt(idf(x), 0); };
#end

/--
info: usp:
  polyBad: ❌ fail
uwp:
  polyBad: ❌ fail
wp:
  polyBad: ❌ fail
-/
#guard_msgs in
#eval gatingAll genericCall

/-! ## CFG bodies

A check of a procedure with a CFG body lifts across the passive VC phase to the procedure's
bracketed CFG (`PassiveVC.crossLink`), then through the CFG back-links of the phases before it,
the same as under `--vcgen symexec` (`CFGCounterexampleGatingTest` has these programs and more).
Each is compared with `--vcgen symexec`; `--vcgen wp` refuses a CFG body.
- `cfgFailure`, `withCall`, `cfgHavoc`: real failures (`❌`), the last needing the model's value
  for a `havoc`;
- `cfgJumpThenHavoc`, `cfgHavocThenJump`: real failures behind a nondeterministic `goto a, b`
  (`❌`), needing the Boolean the jump takes in the seed's oracle, in order with the havocs;
- `cfgJumpSelf`, `cfgJumpBacktrack`: a jump to one label, which still draws a Boolean, and a
  failure whose path the seed finds only by backtracking past a successor with no assumptions;
- `cfgAfterCheck`: the same failure with assignments and an assumption after the check, which
  the obligation does not constrain: the seed reads the check's block only up to the check;
- `entryFails`, `cfgCallPre`: checks a phase inserts (a loop invariant on entry, a callee's
  precondition at the call), mapped back to what they check (`❌`);
- `cfgWeakContract`: a failure only the callee's contract allows (`❓`);
- `havocAfterCall`: a known limit shared with symexec: call elimination's `havoc` of the call's
  output shifts the later choices, so the rerun does not confirm (`❓`);
- `mixed`: a structured and a CFG procedure, each lifted by its own lane (`❌`). -/

private def cfgFailure :=
#strata
program Core;
procedure P(x : int, out y : int)
cfg entry {
  entry: {
    y := x;
    goto check;
  }
  check: {
    assert [pos]: int.gt(y, 0);
    return;
  }
};
#end

private def withCall :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec { ensures [inc]: (y == int.add(x, 1)); }
{
  y := int.add(x, 1);
};
procedure Q(x : int, out r : int)
cfg entry {
  entry: { call Inc(x, out r); goto done; }
  done: { assert [big]: int.gt(r, 5); return; }
};
#end

private def cfgWeakContract :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := int.add(x, 10);
};
procedure Q(x : int, out r : int)
cfg entry {
  entry: { call Grow(x, out r); goto done; }
  done: { assert [far]: int.gt(r, int.add(x, 5)); return; }
};
#end

private def entryFails :=
#strata
program Core;
procedure L(n : int, out y : int)
cfg entry {
  entry: { y := n; goto loop; }
  @[loopInvariant = (int.ge(y, 0))]
  loop: { branch (int.gt(y, 0)) goto body else goto done; }
  body: { y := int.sub(y, 1); goto loop; }
  done: { return; }
};
#end

private def cfgCallPre :=
#strata
program Core;
procedure Pos(a : int, out b : int)
spec { requires [apos]: int.gt(a, 0); ensures [bpos]: int.gt(b, 0); }
{
  b := a;
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { call Pos(x, out r); return; }
};
#end

private def cfgHavoc :=
#strata
program Core;
procedure H(out y : int)
cfg entry {
  entry: { var z : int; havoc z; y := z; assert [nn]: int.ge(y, 0); return; }
};
#end

/-- `nn` fails only along `b`, the jump's second label, for a negative `z`: the seed reads
    `false` for the jump before `z`'s value. -/
private def cfgJumpThenHavoc :=
#strata
program Core;
procedure N(out y : int)
cfg entry {
  entry: { y := 0; goto a, b; }
  a: { y := 1; goto check; }
  b: { var z : int; havoc z; y := z; goto check; }
  check: { assert [nn]: int.ge(y, 0); return; }
};
#end

/-- `wp` fails only along `a`, the jump's first label, for a non-positive `w`: the seed reads
    `w`'s value before `true` for the jump. -/
private def cfgHavocThenJump :=
#strata
program Core;
procedure W()
cfg entry {
  entry: { var w : int; havoc w; goto a, b; }
  a: { assert [wp]: int.gt(w, 0); return; }
  b: { return; }
};
#end

/-- A jump to one label still draws a Boolean, which the seed records before `x`'s value. -/
private def cfgJumpSelf :=
#strata
program Core;
procedure S(out x : int)
cfg entry {
  entry: { goto a, a; }
  a: { havoc x; assert [ne3]: !(x == 3); return; }
};
#end

/-- `one` fails only through `b`: the path to the check through `a` and `a2` assigns `y := 1`,
    an assumption the model makes false, so the seed's path backtracks to `b`. -/
private def cfgJumpBacktrack :=
#strata
program Core;
procedure B(out y : int)
cfg entry {
  entry: { goto a, b; }
  a: { goto a2; }
  a2: { y := 1; goto j; }
  b: { y := 2; goto j; }
  j: { assert [one]: y == 1; return; }
};
#end

/-- `c` fails only through `b`, for `z = 7`. After the check, `x := y + 1` and the assumption
    `big` are not part of the obligation, so the model values `x`'s incarnation arbitrarily and
    may break `big`: were the check's block read past the check, no path would be possible, and
    the fallback walk would take `a`, which has no assumptions. -/
private def cfgAfterCheck :=
#strata
program Core;
procedure A(out y : int, out x : int)
cfg entry {
  entry: { y := 0; goto a, b; }
  a: { goto a1; }
  a1: { y := 1; goto check; }
  b: { var z : int; havoc z; y := z; goto check; }
  check: { assert [c]: y != 7; x := int.add(y, 1); assume [big]: int.gt(x, 100); return; }
};
#end

/-- `p` fails only when `c2` is false: the seed's path has to reach the else branch of the
    second `if`, after the join of the first. -/
private def twoDiamonds :=
#strata
program Core;
procedure D(c1 : bool, c2 : bool, out y : int)
{
  if (c1) { y := 1; } else { y := 2; }
  if (c2) { y := y; } else { y := 0; }
  assert [p]: int.gt(y, 0);
};
#end

private def havocAfterCall :=
#strata
program Core;
procedure Inc(x : int, out y : int)
spec { ensures [inc]: (y == int.add(x, 1)); }
{
  y := int.add(x, 1);
};
procedure HC(x : int, out y : int)
cfg entry {
  entry: { call Inc(x, out y); var z : int := 0; havoc z; assert [hz]: !(z == int.add(y, 1));
    return; }
};
#end

private def mixed :=
#strata
program Core;
procedure S(x : int, out r : int)
{
  r := int.sub(x, 1);
  assert [spos]: int.gt(r, 0);
};
procedure C(x : int, out r : int)
cfg entry {
  entry: { r := int.add(x, 1); goto done; }
  done: { assert [cpos]: int.gt(r, 0); return; }
};
#end

/-- The comparison with `--vcgen symexec`. -/
private def withSymExec : List (String × Core.VCGenMode) :=
  [("usp", .usp), ("uwp", .uwp), ("symexec", .symexec .never)]

/--
info: usp:
  pos: ❌ fail
uwp:
  pos: ❌ fail
symexec:
  pos: ❌ fail
-/
#guard_msgs in
#eval gatingAll cfgFailure withSymExec

/--
info: usp:
  inc: ✅ pass
  big: ❌ fail
uwp:
  inc: ✅ pass
  big: ❌ fail
symexec:
  inc: ✅ pass
  big: ❌ fail
-/
#guard_msgs in
#eval gatingAll withCall withSymExec

/--
info: usp:
  grows: ✅ pass
  far: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
uwp:
  grows: ✅ pass
  far: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
symexec:
  grows: ✅ pass
  far: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
-/
#guard_msgs in
#eval gatingAll cfgWeakContract withSymExec

/--
info: usp:
  $__cfgLoopElimAssert_entry_loop_0: ❌ fail
  $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass
uwp:
  $__cfgLoopElimAssert_entry_loop_0: ❌ fail
  $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass
symexec:
  $__cfgLoopElimAssert_entry_loop_0: ❌ fail
  $__cfgLoopElimAssert_maintain_loop_body_0: ✅ pass
-/
#guard_msgs in
#eval gatingAll entryFails withSymExec

/--
info: usp:
  bpos: ✅ pass
  $__callElimAssert_apos_2: ❌ fail
uwp:
  bpos: ✅ pass
  $__callElimAssert_apos_2: ❌ fail
symexec:
  bpos: ✅ pass
  $__callElimAssert_apos_2: ❌ fail
-/
#guard_msgs in
#eval gatingAll cfgCallPre withSymExec

/--
info: usp:
  nn: ❌ fail
uwp:
  nn: ❌ fail
symexec:
  nn: ❌ fail
-/
#guard_msgs in
#eval gatingAll cfgHavoc withSymExec

/--
info: usp:
  nn: ❌ fail
uwp:
  nn: ❌ fail
symexec:
  nn: ❌ fail (fail on 1 path, pass on 1 path)
-/
#guard_msgs in
#eval gatingAll cfgJumpThenHavoc withSymExec

/--
info: usp:
  wp: ❌ fail
uwp:
  wp: ❌ fail
symexec:
  wp: ❌ fail
-/
#guard_msgs in
#eval gatingAll cfgHavocThenJump withSymExec

/--
info: usp:
  ne3: ❌ fail
uwp:
  ne3: ❌ fail
symexec:
  ne3: ❌ fail
-/
#guard_msgs in
#eval gatingAll cfgJumpSelf withSymExec

/--
info: usp:
  one: ❌ fail
uwp:
  one: ❌ fail
symexec:
  one: ❌ fail (fail on 1 path, pass on 1 path)
-/
#guard_msgs in
#eval gatingAll cfgJumpBacktrack withSymExec

/--
info: usp:
  c: ❌ fail
uwp:
  c: ❌ fail
symexec:
  c: ❌ fail (fail on 1 path, pass on 1 path)
-/
#guard_msgs in
#eval gatingAll cfgAfterCheck withSymExec

/--
info: usp:
  p: ❌ fail
uwp:
  p: ❌ fail
wp:
  p: ❌ fail
-/
#guard_msgs in
#eval gatingAll twoDiamonds

/--
info: usp:
  inc: ✅ pass
  hz: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
uwp:
  inc: ✅ pass
  hz: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
symexec:
  inc: ✅ pass
  hz: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
-/
#guard_msgs in
#eval gatingAll havocAfterCall withSymExec

/--
info: usp:
  spos: ❌ fail
  cpos: ❌ fail
uwp:
  spos: ❌ fail
  cpos: ❌ fail
symexec:
  spos: ❌ fail
  cpos: ❌ fail
-/
#guard_msgs in
#eval gatingAll mixed withSymExec

/-! ## Covers

A cover's counterexample is a run that reaches it with its condition true; under `gating` a
reached cover is `✅ pass` and one the rerun does not reach is `❓ unknown`. The seed reads the
run to the cover off the model as it does for an assertion (`PassiveVC.passiveSeedW`).
- `coverChoice`, `cfgCoverJump`: a cover reached only with the model's value for a `havoc`,
  and only behind the model's choice at a nondeterministic `goto a, b` (`✅`);
- `coverContract`, `cfgCoverContract`: a cover reached only through a callee's contract,
  which the rerun with the callee's body does not reach (`❓`);
- `cfgCoverBranch`: a cover on one side of a conditional jump, as in
  `CFGCounterexampleGatingTest` (`✅`). -/

/-- `hit` is reached when the havoc chooses `5`. -/
private def coverChoice :=
#strata
program Core;
procedure C(out r : int)
{
  havoc r;
  cover [hit]: r == 5;
};
#end

/-- `same` is reached only for a `y` the contract of `Grow` allows and its body does not. -/
private def coverContract :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := int.add(x, 10);
};
procedure Q(x : int, out r : int)
{
  call Grow(x, out r);
  cover [same]: (r == x);
};
#end

/-- `big` is reached along `a`, for `x > 10`. -/
private def cfgCoverBranch :=
#strata
program Core;
procedure V(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 10)) goto a else goto b; }
  a: { r := x; goto done; }
  b: { r := 0; goto done; }
  done: { cover [big]: int.gt(r, 10); return; }
};
#end

/-- `seven` is reached only along `b`, the jump's second label, with the havoc choosing `7`. -/
private def cfgCoverJump :=
#strata
program Core;
procedure N(out y : int)
cfg entry {
  entry: { y := 0; goto a, b; }
  a: { y := 1; goto check; }
  b: { var z : int; havoc z; y := z; goto check; }
  check: { cover [seven]: (y == 7); return; }
};
#end

/-- `same` is reached only for an `r` the contract of `Grow` allows and its body does not. -/
private def cfgCoverContract :=
#strata
program Core;
procedure Grow(x : int, out y : int)
spec { ensures [grows]: int.ge(y, x); }
{
  y := int.add(x, 10);
};
procedure Q(x : int, out r : int)
cfg entry {
  entry: { call Grow(x, out r); goto done; }
  done: { cover [same]: (r == x); return; }
};
#end

/--
info: usp:
  hit: ✅ pass
uwp:
  hit: ✅ pass
wp:
  hit: ✅ pass
-/
#guard_msgs in
#eval gatingAll coverChoice

/--
info: usp:
  grows: ✅ pass
  same: ❓ unknown (counterexample not confirmed)
uwp:
  grows: ✅ pass
  same: ❓ unknown (counterexample not confirmed)
wp:
  grows: ✅ pass
  same: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval gatingAll coverContract

/--
info: usp:
  big: ✅ pass
uwp:
  big: ✅ pass
symexec:
  big: ✅ pass (fail on 1 path, pass on 1 path)
-/
#guard_msgs in
#eval gatingAll cfgCoverBranch withSymExec

/--
info: usp:
  seven: ✅ pass
uwp:
  seven: ✅ pass
symexec:
  seven: ✅ pass (fail on 1 path, pass on 1 path)
-/
#guard_msgs in
#eval gatingAll cfgCoverJump withSymExec

/--
info: usp:
  grows: ✅ pass
  same: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
uwp:
  grows: ✅ pass
  same: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
symexec:
  grows: ✅ pass
  same: ❓ unknown (counterexample not confirmed: its replay at the input of the phase callElim does not confirm it)
-/
#guard_msgs in
#eval gatingAll cfgCoverContract withSymExec

end Strata.CounterexamplePassiveVCTest

end
