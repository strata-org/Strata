/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier
import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils
import Strata.Languages.Core.Counterexample.Run
import Strata.Languages.Core.Interpreter

/-! # Calls outside their callee's contract under `--cel-mode gating`

The verification condition assumes every postcondition of a call, free ones included, and
reaches a callee only through its preconditions; the replay runs a bodied callee from its entry
frame and takes the store its body ends in. A counterexample the replay confirms through a call
that leaves its callee's contract is therefore no counterexample of what was verified: the
contract guard (`VCResult.contractDemotion?`) reports it `❓ unknown`.

Each program below asserts, after a call, a fact the call's contract gives, behind a loop with
no invariant, so the solver finds a model and the result reaches the gate:
* `freeEnsures`: the callee's free postcondition is false of what its body returns;
* `freeRequires`: the call is made outside the callee's free precondition, and its body then
  breaks its postcondition;
* `recursive`: a recursive call made outside the callee's precondition returns a value that
  breaks the postcondition.

* `innerTarget`: the assertion is inside a recursive callee's activation entered with its
  non-free precondition false, which the callee's own verification condition assumes.
* `freeInnerTarget`: the assertion fails only inside a recursive activation entered with its
  free precondition false: a free precondition gates an activation as a non-free one does.

Each is `❓ unknown` under `gating`, as under `off`; the twin of each of the first three, with the
loop invariant that proves the assertion, is `✅ pass`. `respects`, whose call keeps its
callee's contract and whose assertion fails, is `❌ fail`. `secondCall`'s check of the second
call's precondition is `✅ pass`: the first call checks the same precondition and then assumes
it, in the trace and in call elimination alike.

A call's trace assumes each precondition and each postcondition after checking it, so the replay
itself stops at the false assumption of each of these counterexamples, before the guard is
consulted, and the result names that assumption. `independentAfterCall`'s assertion, which does
not depend on the callee's precondition, is `❌ fail`: the model keeps the precondition, which
call elimination assumes after checking it. -/

namespace Strata.CounterexampleContractGuardTest

local instance : Core.LiftWorkBudget := Core.testLiftWorkBudget

/-- A free postcondition the callee's body breaks. -/
private def freeEnsures :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free ensures [fe]: int.gt(r, 0); }
{
  r := a;
};
procedure P(x : int)
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

/-- `freeEnsures` with the loop invariant that proves `a1`. -/
private def freeEnsuresTwin :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free ensures [fe]: int.gt(r, 0); }
{
  r := a;
};
procedure P(x : int)
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.le(i, 1) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

/-- A call outside the callee's free precondition, whose body then breaks its postcondition. -/
private def freeRequires :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free requires [fr]: int.gt(a, 0); ensures [en]: int.gt(r, 0); }
{
  r := a;
};
procedure P(x : int)
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

/-- `freeRequires` with the loop invariant that proves `a1`. -/
private def freeRequiresTwin :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free requires [fr]: int.gt(a, 0); ensures [en]: int.gt(r, 0); }
{
  r := a;
};
procedure P(x : int)
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.le(i, 1) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

/-- A recursive call outside the callee's precondition, which returns a value that breaks the
    postcondition. -/
private def recursive :=
#strata
program Core;
procedure R(n : int, out r : int)
spec { requires [rp]: int.ge(n, 0); ensures [re]: int.ge(r, 0); }
{
  if (n == 1) { call R(int.sub(0, 1), out r); } else { r := n; }
};
procedure P()
{
  var r : int := 0;
  call R(1, out r);
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.ge(r, 0) && i == 1;
};
#end

/-- `recursive` with the loop invariant that proves `a1`. -/
private def recursiveTwin :=
#strata
program Core;
procedure R(n : int, out r : int)
spec { requires [rp]: int.ge(n, 0); ensures [re]: int.ge(r, 0); }
{
  if (n == 1) { call R(int.sub(0, 1), out r); } else { r := n; }
};
procedure P()
{
  var r : int := 0;
  call R(1, out r);
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.le(i, 1) { i := int.add(i, 1); }
  check [a1]: int.ge(r, 0) && i == 1;
};
#end

/-- A call that keeps its callee's contract, followed by a failing assertion. -/
private def respects :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { requires [fr]: int.gt(a, 0); ensures [en]: int.gt(r, 0); }
{
  r := a;
};
procedure P(x : int)
{
  var r : int := 0;
  assume int.gt(x, 0);
  call F(x, out r);
  check [a1]: int.gt(r, 5);
};
#end

/-- A target inside an activation entered with the callee's non-free precondition false. -/
private def innerTarget :=
#strata
program Core;
procedure R(n : int)
spec { requires [rp]: int.ge(n, 0); }
{
  if (n == 0) { call R(int.sub(0, 1)); } else { }
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.ge(n, 0) && i == 1;
};
#end

/-- Two calls whose precondition the counterexample of the second's check breaks at both. -/
private def secondCall :=
#strata
program Core;
procedure g(y : int)
spec { requires [gpre]: int.gt(y, 0); }
{ };
procedure f(x : int)
{
  call g(x);
  call g(x);
};
#end

/-- The verdict of `a1` in `pgm` under `--cel-mode gating`, each VC generator. -/
private def a1 (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := .gating })
    for r in rs do
      if r.obligation.label == "a1" then IO.println s!"{repr v}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval a1 freeEnsures

/--
info: Core.VCGenMode.symbolic: ✅ pass
Core.VCGenMode.wp: ✅ pass
-/
#guard_msgs in
#eval a1 freeEnsuresTwin

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval a1 freeRequires

/--
info: Core.VCGenMode.symbolic: ✅ pass
Core.VCGenMode.wp: ✅ pass
-/
#guard_msgs in
#eval a1 freeRequiresTwin

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'rp', which the counterexample breaks)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'rp', which the counterexample breaks)
-/
#guard_msgs in
#eval a1 recursive

/--
info: Core.VCGenMode.symbolic: ✅ pass
Core.VCGenMode.wp: ✅ pass
-/
#guard_msgs in
#eval a1 recursiveTwin

/--
info: Core.VCGenMode.symbolic: ❌ fail
Core.VCGenMode.wp: ❌ fail
-/
#guard_msgs in
#eval a1 respects

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval a1 innerTarget

/-- A recursive procedure with a free precondition and a free postcondition whose assertion
    fails only in the activation `P(n - 10)`, entered with its free precondition false. -/
private def freeInnerTarget :=
#strata
program Core;
procedure P(n : int, out r : int)
spec { free requires [fr]: int.ge(n, 0); free ensures [fe]: int.ge(r, 0); }
{
  var s : int := 0;
  if (int.ge(n, 0)) { call P(int.sub(n, 10), out s); }
  r := s;
  if (int.lt(n, 0)) { r := 7; }
  check [a1]: r != 7;
  r := 1;
};
#end

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fr', which the counterexample breaks)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fr', which the counterexample breaks)
-/
#guard_msgs in
#eval a1 freeInnerTarget

/-- The verdicts of `secondCall` under `--cel-mode gating`, each VC generator. -/
private def calls : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify secondCall
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := .gating })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) => r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: [❌ fail, ✅ pass]
Core.VCGenMode.wp: [❌ fail, ✅ pass]
-/
#guard_msgs in
#eval calls

/-! ## A loop invariant check and a point check

The guard covers the targets of a loop's invariant checks (`.loopVC`) and of a point check
(`.atPoint`) as it covers an assertion. In each program below, a first loop with no invariant
leaves `j` unknown to the solver, and the check fails only when the callee `F` returns what its
free postcondition excludes:
* `loopEntry`: the entry check of a loop invariant `F`'s postcondition gives;
* `loopMaintain`: the preservation check of an invariant that holds at entry, with `P` requiring
  `x ≤ 0`, so that `F`, which returns `x`, breaks its free postcondition;
* `pointCheck`: the precondition of a function `g` at a definition whose argument is `1` when
  `F`'s postcondition holds and `0` otherwise.

Each check is `❓ unknown` under `gating`, under both VC generators, the replay stopping at the
assumption `fe`, which the counterexample breaks. -/

/-- The entry check of an invariant that holds only when `F` keeps its free postcondition. -/
private def loopEntry :=
#strata
program Core;
procedure F(a : int, out r : int) spec { free ensures [fe]: int.gt(r, 0); } { r := a; };
procedure P(x : int) {
  var r : int := 0; call F(x, out r);
  var j : int := 0; while (int.lt(j, 1)) { j := int.add(j, 1); }
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.gt(r, 0) && j == 1 { i := int.add(i, 1); }
};
#end

/-- The preservation check of an invariant that holds at entry, which the first iteration keeps
    only when `F` keeps its free postcondition. -/
private def loopMaintain :=
#strata
program Core;
procedure F(a : int, out r : int) spec { free ensures [fe]: int.gt(r, 0); } { r := a; };
procedure P(x : int) spec { requires [px]: int.le(x, 0); } {
  var r : int := 0; call F(x, out r);
  var j : int := 0; while (int.lt(j, 1)) { j := int.add(j, 1); }
  var i : int := 0;
  while (int.lt(i, 1)) invariant (int.gt(r, 0) && j == 1) || int.le(i, 0) {
    i := int.add(i, 1);
  }
};
#end

/-- The precondition of `g` at a definition whose argument is `0` only when `F` breaks its free
    postcondition. -/
private def pointCheck :=
#strata
program Core;
function g (y : int) : int requires y != 0; { y }
procedure F(a : int, out r : int) spec { free ensures [fe]: int.gt(r, 0); } { r := a; };
procedure P(x : int) {
  var r : int := 0; call F(x, out r);
  var j : int := 0; while (int.lt(j, 1)) { j := int.add(j, 1); }
  var z : int := g(if (int.gt(r, 0) && j == 1) then 1 else 0);
};
#end

/-- The verdict of each check of `pgm` that does not pass under `--cel-mode gating`, each VC
    generator, with the lift's work budget `budget`. -/
private def notPassing (pgm : StrataDDM.SourcedProgram)
    (budget : Nat := Core.defaultLiftWorkBudget) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, liftWorkBudget := budget })
    for r in rs do
      if r.formatOutcome != "✅ pass" then
        IO.println s!"{repr v}: {r.obligation.label}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
Core.VCGenMode.wp: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval notPassing loopEntry

/--
info: Core.VCGenMode.symbolic: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): maintenance (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
Core.VCGenMode.wp: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): maintenance (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval notPassing loopMaintain

/--
info: Core.VCGenMode.symbolic: init_calls_g_0: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
Core.VCGenMode.wp: init_calls_g_0: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval notPassing pointCheck

/-! The walk that decides a loop invariant check or a point check does not enforce assumptions:
it records them, and its feasibility check evaluates them, most recent first, within the work
budget. Where the walk stops is read from that evaluation:
* `pointCheckUnevaluated`: `pointCheck` with a definition from the uninterpreted `h` after the
  call, which the walk cannot evaluate, so that the walk ends with an error after the
  assumption `fe`. The replay stops at `fe`, which is false, and the result says so;
* `loopEntryCostly`: `loopEntry` with the assumption `big`, whose evaluation unfolds `fib(n)`
  into exponentially many calls, before the call; `n` is `40`, the budget 70,000 steps. The
  replays that enforce assumptions run out of their shares at `big`. The walk's feasibility
  check fails at `fe` before it reaches `big`, and the walk records `fe` where the check fails,
  so the result names both the work budget and `fe`;
* `costlyAfter`: `loopEntry` with the assumption `big` (`fib(9) ≥ 0`) after the call, at 50,000
  steps. The walk's feasibility check evaluates `big`, which holds, and fails at `fe`. No replay
  runs out of work, and the result names `fe` and no work budget;
* `twoEnsuresSuffix`: `loopEntry` whose callee has a free postcondition `fe` and the one the
  body breaks, labelled `fe_1`, which ends like a label call elimination generates. The result
  names the clause `fe_1`. -/

/-- `pointCheck` with a definition from the uninterpreted `h` after the call. -/
private def pointCheckUnevaluated :=
#strata
program Core;
function g (y : int) : int requires y != 0; { y }
function h (y : int) : int;
procedure F(a : int, out r : int) spec { free ensures [fe]: int.gt(r, 0); } { r := a; };
procedure P(x : int) {
  var r : int := 0; call F(x, out r);
  var u : int := h(x);
  var j : int := 0; while (int.lt(j, 1)) { j := int.add(j, 1); }
  var z : int := g(if (int.gt(r, 0) && j == 1) then 1 else 0);
};
#end

/-- `loopEntry` with the costly assumption `big` before the call. -/
private def loopEntryCostly :=
#strata
program Core;
rec function fib (k : int) : int
  decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(a : int, out r : int) spec { free ensures [fe]: int.gt(r, 0); } { r := a; };
procedure P(x : int, n : int) {
  assume [nn]: n == 40; assume [big]: int.ge(fib(n), 0);
  var r : int := 0; call F(x, out r);
  var j : int := 0; while (int.lt(j, 1)) { j := int.add(j, 1); }
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.gt(r, 0) && j == 1 { i := int.add(i, 1); }
};
#end

/-- `loopEntry` with the assumption `big`, which holds, after the call. -/
private def costlyAfter :=
#strata
program Core;
rec function fib (k : int) : int
  decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(a : int, out r : int) spec { free ensures [fe]: int.gt(r, 0); } { r := a; };
procedure P(x : int) {
  var r : int := 0; call F(x, out r);
  assume [big]: int.ge(fib(9), 0);
  var j : int := 0; while (int.lt(j, 1)) { j := int.add(j, 1); }
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.gt(r, 0) && j == 1 { i := int.add(i, 1); }
};
#end

/-- `loopEntry` whose callee breaks the free postcondition `fe_1`, next to `fe`. -/
private def twoEnsuresSuffix :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free ensures [fe]: int.ge(r, int.sub(a, 1)); free ensures [fe_1]: int.gt(r, 0); }
{ r := a; };
procedure P(x : int) {
  var r : int := 0; call F(x, out r);
  var j : int := 0; while (int.lt(j, 1)) { j := int.add(j, 1); }
  var i : int := 0;
  while (int.lt(i, 1)) invariant int.gt(r, 0) && j == 1 { i := int.add(i, 1); }
};
#end

/--
info: Core.VCGenMode.symbolic: init_calls_g_0: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
Core.VCGenMode.wp: init_calls_g_0: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval notPassing pointCheckUnevaluated

/--
info: Core.VCGenMode.symbolic: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: the replay ran out of its work budget (5833 steps), and its replay stops at the assumption 'fe', which the counterexample breaks)
Core.VCGenMode.wp: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: the replay ran out of its work budget (4666 steps), and its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval notPassing loopEntryCostly 70000

/--
info: Core.VCGenMode.symbolic: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
Core.VCGenMode.wp: insertLoopInvAssert_invariant_loop_3_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval notPassing costlyAfter 50000

/--
info: Core.VCGenMode.symbolic: insertLoopInvAssert_invariant_loop_4_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: its replay stops at the assumption 'fe_1', which the counterexample breaks)
Core.VCGenMode.wp: insertLoopInvAssert_invariant_loop_4_0: ❓ unknown (pass on 1 path, unknown on 1 path): entry (counterexample not confirmed: its replay stops at the assumption 'fe_1', which the counterexample breaks)
-/
#guard_msgs in
#eval notPassing twoEnsuresSuffix

/-! The work of the walk's feasibility check (`PathFeasibleBWIfAt`), on a trace (most recent
event first) of a cheap false assumption `fe` behind a costly false one `big`, whose condition
`0 + 1 + … + 1 < 0` has 3,000 additions: from 100,000 steps the check fails at `fe` and names it
for the one step its condition takes, while evaluating `big` alone takes 9,004 steps. So the
check names the most recent failing assumption and pays for no older one. The stop of a step
that ends with an error after an assumption (`lastAssumeStop`) evaluates it within at most
`lastAssumeStopCap` (1,000) steps and the work left, and consumes none of that work: `big` does
not finish within the cap, so it names no assumption even from 100,000 steps of work, although its
condition is false, while `fe` is named within one step. A replay whose stop hook reported `big`
false (`replayAssumptionStop`) names `big` without evaluating it; after any other error it
evaluates `big` under the cap, and when that names no assumption and the error says that an
expression does not evaluate to a value, it gives `cannotEvaluateExpr`, which ranks below every
other stop when the reasons of two levels combine (`UnconfirmedReason.above`). -/

open _root_.Core _root_.Imperative _root_.Lambda in
/-- The assumption labelled `l` with the condition `e`, at the empty store. -/
private def assumeEv (l : String) (e : _root_.Core.Expression.Expr) :
    _root_.Imperative.IEvent _root_.Core.Expression :=
  .assume { factory := Core.Factory, store := fun _ => none, label := l, expr := e,
            metadata := .empty }

open _root_.Core _root_.Lambda in
/-- `0 + 1 + … + 1`, with `n` additions. -/
private def sumOnes : Nat → _root_.Core.Expression.Expr
  | 0 => .intConst coreLoc 0
  | n + 1 =>
    LExpr.mkApp coreLoc (.op coreLoc ⟨"Int.Add", ()⟩ (some (.arrow .int (.arrow .int .int))))
    [sumOnes n, .intConst coreLoc 1]

open _root_.Core _root_.Lambda in
/-- The costly false assumption `big`: `sumOnes 3000 < 0`. -/
private def bigEv : _root_.Imperative.IEvent _root_.Core.Expression :=
  assumeEv "big" (LExpr.mkApp coreLoc
    (.op coreLoc ⟨"Int.Lt", ()⟩ (some (.arrow .int (.arrow .int .bool))))
    [sumOnes 3000, .intConst coreLoc 0])

open _root_.Imperative in
/-- The cheap false assumption `fe`. -/
private def feEv : _root_.Imperative.IEvent _root_.Core.Expression := assumeEv "fe" HasBool.ff

/-- info: some (false, 99999, some ("fe", some false)) -/
#guard_msgs in
#eval Imperative.Calls.PathFeasibleBWIfAt true 100000 [feEv, bigEv] 100000

#guard Core.lastAssumeStopCap = 1000

#guard (Core.lastAssumeStop 100000 [bigEv] 100000).isNone

/-- info: some (Imperative.CexLift.UnconfirmedReason.stopsAt "fe") -/
#guard_msgs in
#eval Core.lastAssumeStop 100000 [feEv, bigEv] 1

/-- info: some (Imperative.CexLift.UnconfirmedReason.stopsAt "big") -/
#guard_msgs in
#eval Core.replayAssumptionStop 100000 (.assumptionFalseUnderReplay "big") [bigEv]

#guard Core.replayAssumptionStop 100000 .expressionWasNotBoolean [bigEv] =
  some .cannotEvaluateExpr

/-! A structured replay (`replayAssumptionStop`) and a CFG rerun (`CFGSourceReplay.whyNot`)
classify the stops that say an expression cannot be evaluated alike. -/
#guard [Imperative.StopReason.expressionDidNotEvaluate, .expressionWasNotBoolean,
    .illTypedValue].all fun s =>
  Core.replayAssumptionStop 100000 s [] == some .cannotEvaluateExpr &&
  Core.CFGSourceReplay.whyNot (.assert Core.CFGSourceReplay.noTarget false) (some s) none
    false false == (.cannotEvaluateExpr, none)

#guard Core.replayAssumptionStop 100000 .outOfWork [feEv] = none

#guard Core.replayAssumptionStop 100000 (.assumptionFalseUnderReplay "l") [] =
  some (.stopsAt "l")

#guard Core.replayAssumptionStop 100000 .expressionDidNotEvaluate [] =
  some .cannotEvaluateExpr

#guard Core.replayAssumptionStop 100000 .expressionDidNotEvaluate [feEv] = some (.stopsAt "fe")

#guard Core.replayAssumptionStop 100000 .illTypedValue [] = some .cannotEvaluateExpr

#guard [_root_.Imperative.StopReason.replayFuelExhausted, .oracleExhausted, .callDepthExceeded].all
  (Core.replayAssumptionStop 100000 · [] == none)

open _root_.Imperative.CexLift in
#guard UnconfirmedReason.cannotEvaluateExpr.above (.stopsAt "l") = .stopsAt "l"

open _root_.Imperative.CexLift in
#guard (UnconfirmedReason.stopsAt "l").above .cannotEvaluateExpr = .stopsAt "l"

open _root_.Imperative.CexLift in
#guard (UnconfirmedReason.outOfWorkAnd .cannotEvaluateExpr).above (.stopsAt "l") =
  .outOfWorkAnd (.stopsAt "l")

open _root_.Imperative.CexLift in
#guard UnconfirmedReason.ofStop (some .cannotEvaluateExpr) 0 = .outOfWorkAnd .cannotEvaluateExpr

/-- info: some (some ("big", some false), 90996) -/
#guard_msgs in
#eval Imperative.Calls.failingAssumeW 100000 [bigEv] 100000

/-! ## A callee with a CFG body

The guard wraps only structured bodies. A replay that calls a callee with a CFG body and a
contract is not confirmed (`VCResult.contractDemotion?`): the guard leaves such callees out
(`guardedReplay`), so the replay of `freeEnsuresCFG`'s counterexample `x == 0` stops at the
call (`contractGuardHolds` is `false`). The default orders
refuse a CFG body before any phase removes a procedure (`assertNoCFGBodies`), but an order that
runs a procedure filter after call elimination and `assertNoCFGBodies` after it verifies `P`
with the source's CFG callee still in the replay's procedure table (`viaFilter`): there
the failure of `a1` is reached only through the CFG callee `F`, and it is `❓ unknown`. In
`freeEnsuresCFGNeg` the replay itself stops at the false assumption of `F`'s free
postcondition, and the result names it. In `keptEnsuresCFG` the counterexample keeps `F`'s
contract, so the replay reaches the failure, and the guard's refusal of the CFG callee is the
reason. -/

/-- `freeEnsures` with the callee's body a CFG. -/
private def freeEnsuresCFG :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free ensures [fe]: int.gt(r, 0); }
cfg entry {
  entry: {
    r := a;
    return;
  }
};
procedure P(x : int)
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

open _root_.Core _root_.Imperative in
/-- Whether the claim `x == 0` at the top of `P`'s body holds under the guard. -/
private def cfgGuard : Bool :=
  match Strata.strataProgramToCore freeEnsuresCFG.program with
  | .error _ => true
  | .ok prog =>
    let π := prog.findProcByString?
    let body := match (π "P").map (·.body) with
      | some (.structured ss _) => ss
      | _ => []
    let md := (ObligationIds.stmtsObls body).find? (·.label == "a1") |>.elim .empty (·.md)
    let store : RStore Expression := fun n =>
      if n.name == "x" then some (.intConst coreLoc 0) else none
    let c : CexA Expression Command :=
      { cfg := .stmts body (.ofStore store Core.Factory), oracle := [] }
    let t : Target := .assert { label := "a1", md := md }
    contractGuardHolds π t 1000 c

/-- info: false -/
#guard_msgs in
#eval cfgGuard

/-- `freeEnsuresCFG` with `P` requiring `x ≤ 0`, so that the replay of every counterexample
fails `a1` through the callee's body. -/
private def freeEnsuresCFGNeg :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free ensures [fe]: int.gt(r, 0); }
cfg entry {
  entry: {
    r := a;
    return;
  }
};
procedure P(x : int)
spec { requires [px]: int.le(x, 0); }
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

/-- The order `--procedures P --phases` spells as the default one with a second procedure filter
    after call elimination and `assertNoCFGBodies` after that filter. -/
private def viaFilterOrder (o : Core.VerifyOptions) : List Core.PipelinePhase :=
  ((Core.corePipelinePhases o).filter (·.phase.name != "assertNoCFGBodies")).flatMap fun p =>
    if p.phase.name == "callElim" then
      [p, Core.filterProceduresCexLink (Core.filterProceduresPipelinePhase ["P"]),
       Core.unchangedLabelCexLink (Core.ProgramFact.assertPhase .noCFGBodies)]
    else [p]

/-- The verdict of `a1` and the reason it is not confirmed, under `--cel-mode gating` with
    `viaFilterOrder`, each VC generator. -/
private def viaFilter (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let o := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, proceduresToVerify := some ["P"] }
    let rs ← Core.verify pgm (options := o)
      (pipeline := (Core.ValidatedPipeline.ofList (viaFilterOrder o)).toOption)
    for r in rs do
      if r.obligation.label == "a1" then
        IO.println s!"{if v == .wp then "wp" else "sym"}: {r.formatOutcome} \
          ({r.liftDemotion.getD ""})"

/--
info: sym: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks) (its replay stops at the assumption 'fe', which the counterexample breaks)
wp: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe', which the counterexample breaks) (its replay stops at the assumption 'fe', which the counterexample breaks)
-/
#guard_msgs in
#eval viaFilter freeEnsuresCFGNeg

/-- A CFG callee that keeps its free postcondition `r == a`, and a caller whose `a1` fails for
    `x ≤ 0`: the replay reaches the failure, and the guard, which leaves the CFG callee out,
    refuses it. -/
private def keptEnsuresCFG :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free ensures [fe]: r == a; }
cfg entry {
  entry: {
    r := a;
    return;
  }
};
procedure P(x : int)
spec { requires [px]: int.le(x, 0); }
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

/--
info: sym: ❓ unknown (counterexample not confirmed: the replay runs a call outside its callee's contract or a CFG-bodied callee, or meets a contract condition it cannot evaluate) (the replay runs a call outside its callee's contract or a CFG-bodied callee, or meets a contract condition it cannot evaluate)
wp: ❓ unknown (counterexample not confirmed: the replay runs a call outside its callee's contract or a CFG-bodied callee, or meets a contract condition it cannot evaluate) (the replay runs a call outside its callee's contract or a CFG-bodied callee, or meets a contract condition it cannot evaluate)
-/
#guard_msgs in
#eval viaFilter keptEnsuresCFG

/-! ## Where the target sits, and contracts of two clauses

Each program below is `innerTarget` changed in one place, so that the guard confirms its failure
only if it turns off every statement of the activation entered with a precondition false, gates
on every precondition and assumes every postcondition:
* `iteArm`: the assertion in an arm of an `if`;
* `loopBody`: the assertion in the body of a loop;
* `coverTarget`: a cover in place of the assertion, satisfiable only inside `R(-1)`;
* `twoRequires`: two preconditions, of which only the second is false at the inner call;
* `twoEnsures`: a callee with two free postconditions whose body breaks only the second;
* `offCallPre`: the precondition check of a call that `R(-1)` makes, which holds at every call
  made in an activation entered with the precondition true;
* `unevaluated`: a contract condition with a quantifier, which the guard cannot evaluate (no
  reason is given).

Each target is `❓ unknown` under `gating`, under both VC generators:
`offCallPre`'s check is its program's only check that does not pass. -/

/-- `innerTarget` with its assertion in an arm of an `if`. -/
private def iteArm :=
#strata
program Core;
procedure R(n : int)
spec { requires [rp]: int.ge(n, 0); }
{
  if (n == 0) { call R(int.sub(0, 1)); } else { }
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  if (int.ge(i, 0)) { check [a1]: int.ge(n, 0) && i == 1; } else { }
};
#end

/-- `innerTarget` with its assertion in the body of a loop. -/
private def loopBody :=
#strata
program Core;
procedure R(n : int)
spec { requires [rp]: int.ge(n, 0); }
{
  if (n == 0) { call R(int.sub(0, 1)); } else { }
  var i : int := 0;
  while (int.lt(i, 1)) { check [a1]: int.ge(n, 0) && i == 0; i := int.add(i, 1); }
};
#end

/-- A cover satisfiable only inside the activation `R(-1)`. -/
private def coverTarget :=
#strata
program Core;
procedure R(n : int)
spec { requires [rp]: int.ge(n, 0); }
{
  if (n == 0) { call R(int.sub(0, 1)); } else { }
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  cover [a1]: int.lt(n, 0) || i == 5;
};
#end

/-- `innerTarget` with two preconditions, of which `R(-1)` breaks only the second. -/
private def twoRequires :=
#strata
program Core;
procedure R(n : int)
spec { requires [rp1]: int.le(n, 100); requires [rp2]: int.ge(n, 0); }
{
  if (n == 0) { call R(int.sub(0, 1)); } else { }
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.ge(n, 0) && i == 1;
};
#end

/-- `freeEnsures` with a second free postcondition before the one the body breaks. -/
private def twoEnsures :=
#strata
program Core;
procedure F(a : int, out r : int)
spec { free ensures [fe1]: int.le(r, r); free ensures [fe2]: int.gt(r, 0); }
{
  r := a;
};
procedure P(x : int)
{
  var r : int := 0;
  call F(x, out r);
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  check [a1]: int.gt(r, 0) && i == 1;
};
#end

/-- A call `g(n + 1)` in every activation entered with `n ≥ 0`, whose precondition check fails
    only in `R(-1)`. -/
private def offCallPre :=
#strata
program Core;
procedure g(y : int) spec { requires [gpre]: int.gt(y, 0); } { };
procedure R(n : int) spec { free requires [rp]: int.ge(n, 0); }
{
  if (n == 0) { call R(int.sub(0, 1)); } else { }
  var i : int := 0;
  while (int.lt(i, 1)) { i := int.add(i, 1); }
  call g(int.add(int.sub(2, i), n));
};
#end

/-- A call that keeps a contract whose condition has a quantifier. -/
private def unevaluated :=
#strata
program Core;
procedure F(a : int) spec { free requires [fr]: forall i : int :: int.le(i, i); } { };
procedure P(x : int) { call F(x); check [a1]: int.gt(x, 0); };
#end

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval a1 iteArm

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval a1 loopBody

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval a1 coverTarget

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval a1 twoRequires

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe2', which the counterexample breaks)
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: its replay stops at the assumption 'fe2', which the counterexample breaks)
-/
#guard_msgs in
#eval a1 twoEnsures

/--
info: Core.VCGenMode.symbolic: $__callElimAssert_gpre_3: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: $__callElimAssert_gpre_3: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval notPassing offCallPre

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: its replay cannot evaluate the assumption 'fr')
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: its replay cannot evaluate the assumption 'fr')
-/
#guard_msgs in
#eval a1 unevaluated

/-- An assertion after a call that has nothing to do with the callee's precondition. Call
    elimination assumes the precondition after checking it, so the model of `a1` keeps it, and
    the replay confirms the failure. -/
private def independentAfterCall :=
#strata
program Core;
procedure callee(y : int) spec { requires [cpre]: int.lt(0, y); } { };
procedure P(y : int, z : int) { call callee(y); check [a1]: int.lt(0, z); };
#end

/--
info: Core.VCGenMode.symbolic: ❌ fail
Core.VCGenMode.wp: ❌ fail
-/
#guard_msgs in
#eval a1 independentAfterCall

/-- A non-free precondition that fails, next to a free one: call elimination assumes the free
    precondition at the call, so the model of `npre`'s check keeps it, and the replay confirms
    the failure. -/
private def freeAndCheckedPre :=
#strata
program Core;
procedure F(x : int) spec { free requires [fpre]: int.gt(x, 0); requires [npre]: int.gt(x, 5); } { };
procedure Main(y : int) { call F(y); };
#end

/--
info: Core.VCGenMode.symbolic: $__callElimAssert_npre_2: ❌ fail
Core.VCGenMode.wp: $__callElimAssert_npre_2: ❌ fail
-/
#guard_msgs in
#eval notPassing freeAndCheckedPre

end Strata.CounterexampleContractGuardTest
