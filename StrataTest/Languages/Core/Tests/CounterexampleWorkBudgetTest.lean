/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # The work budget of the VC check and the lift's replays

`liftWorkBudget` is the total work of the lift of one counterexample, in steps: one step per
interpreter step and the evaluator's steps on each expression it evaluates, each callee's body
run at its call and each loop iteration run. Each linked phase whose back-link replays for the
target of this lift (`PipelinePhase.replaysAt`), and the lift's own stage, get an equal share of
it: with `k` such phases, `liftWorkBudget / (k + 1)`. The runs of the lift's own stage (its VC
check, its replay of the source program and the checks after it) run in sequence within its one
share, each from what the one before left: `k` reads no share and no model, so the verifier
knows it before the back end runs (`VerifyOptions.liftStageCounts`). A run that
runs out stops there and supports no claim; the result is `❓ unknown`, with the budget as the
reason (`the replay ran out of its work budget`, with the share of the stage whose replay ran
out).
Every run of this file but `wide`'s, `fib20`'s, `fib21`'s, `ufBranch`'s and the budget sweep's
(`runBudgetSweep`) sets the budget (`VerifyOptions.liftWorkBudget`) to 35,000 steps (`testBudget`),
under which `fib(9)` fits in every share and `fib(10)` does not (at the default of 7,000,000
steps, `fib(20)` fits and `fib(21)` does not under `wp` and `symbolic`). Nothing is given up
before a replay runs:
* `fib12`, `fib16`: the definition `r := fib(j)`, which the evaluator unfolds into exponentially
  many calls at a small depth, before a failing assertion. Each replay stops at its share, so
  both report the same reason, although `fib(16)`'s evaluation needs about 7 times
  `fib(12)`'s work;
* `fib9`: the same definition with `j == 9`, whose replays fit in their shares: `❌ fail`;
  `fib10`, with `j == 10`: the lift's own stage fits in its share, but a phase's replay runs
  out of the phase's share and loses the claim: `❓ unknown`, with the budget and that share as
  the reason;
* `fib20`, `fib21`: the same definition with `j == 20` or `j == 21`, at the default budget
  (`Core.defaultLiftWorkBudget`). `fib20`'s replays fit in their shares: `❌ fail`. `fib21`'s
  extraction replay fits, but a phase's replay runs out of the phase's share (777,777 steps under
  `symbolic`, 583,333 under `wp`): `❓ unknown`, with the budget as the reason;
* `callee`: `fib(n)` in the body of a callee `G` called with `n == 16`, whose call the
  verification condition replaces by a havoc of its output, so that only the replay runs it;
* `loop`: `fib(j)` in a loop body, for `j` from 1 to 16, which the replay runs at every
  iteration;
* `wide`: one failing assertion after 600 assumptions over 600 inputs and 600 definitions that
  sum them, whose replay runs within the default budget (`Core.defaultLiftWorkBudget`):
  `❌ fail`, under `--vcgen symexec` too, where the search for the counterexample's path
  (`PcTrie.pickW`) completes the model with the path's definitions once;
* `tail`: a failing assertion followed by a definition that nests an inline function 12 times
  over an input the obligation does not read. The replay stops at the failing assertion, so it
  does not evaluate the definition, whose evaluation over the unbound input builds terms that
  grow fivefold at each nesting: `❌ fail`, in a fraction of a second;
* `heapRead`: the in-out input `h`, which the obligation does not read, rebuilt from its own
  field, then read by a function, before a failing assertion. The replay starts from the
  default of each input the counterexample leaves out, so `h` is a value and the run is short:
  `❌ fail`;
* `unitDefault`: three covers and a failing assertion over the input `c`, which the
  counterexample of `t` leaves out; one cover nests an inline function 12 times over `c`. The
  replay evaluates no condition of a cover that is not its target, and neither does the count:
  `❌ fail`;
* `mapSelfRead`: the in-out map `g`, which the counterexample leaves out, updated from its own
  entry (`g[2] := g[0]`) before a cover reads it. `g` gets its default, the constant map of `0`,
  so the assigned value is a value: the replay reaches the cover and satisfies it, `c` `✅ pass`.
  `a` reads `g` from the counterexample: `❓ unknown`. Both in a fraction of a second;
* `callSelfRead`: the omitted map `g` passed updated from its own entry to a callee whose
  formal is also named `g` and whose body reads it. `g` gets its default, so the argument is a
  value and the replay confirms the failure within the budget: `❌ fail`;
* `callSelfReadSeq`: the same with a map of sequences. `g` gets its default, the constant map
  of the empty sequence, so the replay confirms the failure: `❌ fail`. A map of a declared type
  has no default: the replay has no value for it and stops before the call. No self-reading
  input reaches the work budget: one with a default is a value, and one without stops the
  replay first;
* `coverFib`: a cover that holds, then `fib(12)`. The replay stops at the reached cover, and so
  does the count: `c` is `✅ pass` with and without the lift;
* `coverIte`, `assertIte`: `coverFib` with its cover, or a failing assertion, in the then branch
  of an `if *`. The replay of the target's counterexample takes that branch and stops at the
  target: `c` is `✅ pass` and `a` `❌ fail` with and without the lift;
* `coverElse`, `coverLoop`: `coverFib` with its cover in the else branch of an `if *`, or in the
  body of a `while *`. The replay stops at the target there too. `coverElse`'s `c` is `✅ pass`
  with and without the lift. `coverLoop`'s `c` is `✅ pass` with the lift; without it, its
  model is on a path through loop elimination's over-approximation, so it is `❓ unknown`;
* `callPre`: a call whose callee's precondition fails, then `fib(12)`. The replay stops at the
  failing precondition: the call's check of `qp` is `❌ fail` with and without the lift;
* `fibAsserts`: eight assertions comparing the input `x` with `fib(6) + k`, `k` from 0 to 7,
  each failing for its own `x`. The replay of the source procedure evaluates only the target's
  condition: all eight are `❌ fail` with and without the lift, under both VC generators;
* `otherBranch`: `fib(12)` computed and checked (`u`) only when `x > 0`, and `t` failing only
  when `x <= 0`. The replay of `t`'s counterexample runs the source's `else` branch, which does
  not compute `fib(12)`: `❌ fail` under every VC generator, per path and merged;
* `perPath`: eight paths to one assertion, each failing it, under the path explorer
  (`--vcgen symexec`) per path (one result for each path, each lifted) and merged: `❌ fail`;
* `ufBranch`: `fib(8)`, then a branch on the uninterpreted `g(x)` before a failing assertion,
  under `--vcgen wp`. The replay cannot evaluate `g(x)`, so its lift confirms nothing and the
  obligation is checked once more with `g(x)` probed (`VCResult.probeRequery`). At a total
  budget of 19,000 steps the probed lift runs out of its share and is not reported; the
  reported result takes its reason: `❓ unknown`, with the budget. At 19,250 steps the probed
  lift confirms the failure: `❌ fail`;
* `ufFib`, `ufAssume`, `ufBranch` across total budgets from 2,000 to 7,000,000 steps under
  `wp`, `symbolic` and `symexec` (merged and per path): `fib(8)`, then a branch on the
  uninterpreted `g(x)` (`ufAssume` assumes `g(x) > 0` first) before a failing assertion. A
  `❓ unknown` without a reason at a budget below one that gives `❌ fail` would be a step that
  ran out of its work without saying so: there is none. Where a replay ran out of its work
  budget and a replay stopped (`stopsAt`, `noBackLink`), at any levels, the reason names both
  (`UnconfirmedReason.above`, `liftReason`), so neither hides the other; the same holds across
  the paths of a line (`brStop`, `VCResult.merge`) and for a probed lift's work budget. Merged,
  `ufFib`'s and `callEns`'s obligation programs define `y` after the branch as the merged value
  `if g(x) > r then 1 else 2`, which the replay cannot evaluate to a value: a replay that does
  not run out of its work stops there, before the check, `❓ unknown` with that stop as the
  reason (`UnconfirmedReason.cannotEvaluateExpr`, `replayAssumptionStop`; `callEnsMergedRun`).

A lift across to a CFG body under `--vcgen symexec` reruns the CFG body within the share of the
phase that builds it (`CFGSourceReplay.decideAtW`), at the same 35,000-step total budget:
* `cfgFib`: a CFG body that defines `r := fib(12)`, checks it in `a`, then fails `t` for
  `x <= 0`, per path and merged. The rerun for `a` runs out of its share: `❓ unknown` with
  the budget, the share of its stage, as the reason. So does the rerun for `t`: its obligation
  does not evaluate `fib(12)`, but the rerun runs from the entry block, which does. Both are
  `❌ fail` under `--cel-mode off`;
* `cfgBranchFib`: a CFG body that branches on `fib(12) > 0`, joins, then fails `t` for
  `x <= 0`, merged: the rerun for `t` runs out of its share: `❓ unknown` with the budget as the
  reason, and `❌ fail` under `--cel-mode off`;
* `cfgUfCall`: a CFG body that defines `y := g(x)` with `g` uninterpreted, calls `H`, whose body
  breaks its free postcondition `h_lt`, then fails `t`, per path and merged, at the total budgets
  50, 200, 1,000 and 35,000 steps: the reason is the work budget at 50 steps, the work budget and
  `cannotEvaluateExpr` at 200 and 1,000 steps, and `cannotEvaluateExpr` at 35,000 steps. At
  every budget the reason is the CFG rerun's own: a probed lift's reason does not take the place
  of a CFG lift's (`VCResult.yieldGenericStop`), and a probed lift whose reason is the work budget
  alone adds only that budget (`VCResult.probedReasons`). -/

namespace Strata.CounterexampleWorkBudgetTest

open _root_.Core _root_.Imperative _root_.Lambda

/-- The total work budget every run of this file but `wide`'s, `fib20`'s, `fib21`'s,
    `ufBranch`'s and the budget sweep's sets (`VerifyOptions.liftWorkBudget`), in steps. -/
private def testBudget : Nat := 35000

/-! The linked phases of the default orders: 22 under `wp`, 19 under `symbolic` and `symexec`, 18
under `usp`. The VC check of a model of the obligation labelled `t` starts from the share of its
lift's own stage (`VerifyOptions.vcCheckWork`): with `k = 11`, 35,000 / 12 = 2,916 steps. Options
without stage counts (`VerifyOptions.liftStageCounts`), those of a back end built before the
verifier runs the pipeline, and a label the counts miss give the share of a lift that replays
at every linked phase of the default order: 35,000 / 23 = 1,521 steps under `wp`, 35,000 / 20 =
1,750 under `symbolic`. -/

#guard (coreLinkedPhases VerifyOptions.default).length = 22
#guard (coreLinkedPhases { VerifyOptions.default with vcgen := .symbolic }).length = 19
#guard (coreLinkedPhases { VerifyOptions.default with vcgen := .symexec .always }).length = 19
#guard (coreLinkedPhases { VerifyOptions.default with vcgen := .usp }).length = 18

/-- The stage counts of a run whose lift of `t` replays at 11 linked phases. -/
private def tCounts : Thunk (Std.HashMap String (Thunk Nat)) :=
  Thunk.pure ((∅ : Std.HashMap String (Thunk Nat)).insert "t" (Thunk.pure 11))

#guard ({ VerifyOptions.default with
  liftWorkBudget := testBudget, liftStageCounts := some tCounts }.vcCheckWork "t").steps = 2916
#guard ({ VerifyOptions.default with
  liftWorkBudget := testBudget, liftStageCounts := some tCounts }.vcCheckWork "u").steps = 1521
#guard ({ VerifyOptions.default with liftWorkBudget := testBudget }.vcCheckWork "t").steps = 1521
#guard ({ VerifyOptions.default with
  vcgen := .symbolic, liftWorkBudget := testBudget }.vcCheckWork "t").steps = 1750

/-! The linked phases that do not replay at an assertion of a procedure the phase left unchanged
(`ReplaysAt.test` is `false`) under `wp`: the phases whose back-link replays only a
unit the phase changed (`unchangedLabelCexLink`), and the phases whose back-link replays only
at a target other than an assertion (`headOnlyCexLink`): monomorphization, simplification and
the VC-generation tail after its first phase, and `stringsToSmt`. -/

#guard ((coreLinkedPhases VerifyOptions.default).filter fun p =>
    !(p.replaysAt Program.init Program.init).test (.assert { label := "t", md := default })
      (some "P")).map (·.phase.name) = ["desugarAsserts", "eraseAscriptions", "assertNoCFGBodies",
    "seqTotalize",
    "monomorphizeFunctions", "simplify", "betaReduce", "contextualRewrite", "lambdaLift",
    "separateVarNames", "stringsToSmt"]

/-- `fib(12)` computed before a failing assertion. -/
private def fib12 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 12;
  var r : int := fib(j);
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(16)` computed before a failing assertion. -/
private def fib16 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 16;
  var r : int := fib(j);
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(9)` computed before a failing assertion. -/
private def fib9 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 9;
  var r : int := fib(j);
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(10)` computed before a failing assertion. -/
private def fib10 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 10;
  var r : int := fib(j);
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(20)` computed before a failing assertion. -/
private def fib20 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 20;
  var r : int := fib(j);
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(21)` computed before a failing assertion. -/
private def fib21 :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure F(x : int, j : int) {
  assume [jj]: j == 21;
  var r : int := fib(j);
  check [t]: int.gt(x, 0);
};
#end

/-- The number of linked phases the lift of each assertion's counterexample in `p` replays at
    (`replayingLinkCount`), under the VC generator `vcgen`, with the assertion's label. -/
private def liftCounts (p : StrataDDM.Program) (vcgen : VCGenMode) :
    IO (List (String × Nat)) := do
  let options := { VerifyOptions.quiet with vcgen }
  let program ← IO.ofExcept (Strata.strataProgramToCore p Inhabited.default)
  let (tc, linked) := splitAfterTypeCheck (corePipelinePhases options)
  let r ← (do
    let (tcProg, tcState, _, _, _, _) ← runTransformsRecording false program tc
    let (pk, _, records, _, _, _) ← runTransformsRecording true tcProg linked
      (initState := tcState)
    pure (pk, records)).toBaseIO
  let (pk, records) ← match r with
    | .ok x => pure x
    | .error e => throw (IO.userError s!"{e}")
  let links := (records.map (@PhaseRecord.link ⟨0⟩)).zip (records.map (·.replaysAt))
  let obls ← IO.ofExcept (ObligationExtraction.extractLinkedObligations pk)
  return obls.toList.map fun (obl, link) =>
    (obl.label, replayingLinkCount (.assert { label := obl.label, md := obl.metadata })
      (some link.procName) links)

/-! The lift of `t` in `fib10` replays at 11 of the 21 linked phases under `wp`, and at 8 of the
18 under `symbolic`: each of them and the lift's own stage get 35,000 / 12 = 2,916 steps under
`wp` and 35,000 / 9 = 3,888 under `symbolic`. The obligations of `fib`'s termination replay at
16 under `wp` and at 13 under `symbolic`, where monomorphization and simplification replay
too. Under `usp` and `uwp` the lift of `t` replays at 9 of the 17 linked phases, and the
termination obligations at 14: the passive VC phase and the phase after it, which reads the
model off the obligation's `init`s (`passiveModelCexLink`), each replay at every target. -/

/--
info: [(fib_terminates_0, 17), (fib_terminates_1, 17), (fib_terminates_2, 17), (fib_terminates_3, 17), (t, 11)]
[(fib_terminates_0, 14), (fib_terminates_1, 14), (fib_terminates_2, 14), (fib_terminates_3, 14), (t, 8)]
[(fib_terminates_0, 15), (fib_terminates_1, 15), (fib_terminates_2, 15), (fib_terminates_3, 15), (t, 9)]
[(fib_terminates_0, 15), (fib_terminates_1, 15), (fib_terminates_2, 15), (fib_terminates_3, 15), (t, 9)]
-/
#guard_msgs in
#eval do
  IO.println (← liftCounts fib10 .wp)
  IO.println (← liftCounts fib10 .symbolic)
  IO.println (← liftCounts fib10 .usp)
  IO.println (← liftCounts fib10 .uwp)

/-- `fib(16)` computed by a callee from its argument before a failing assertion. -/
private def callee :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure G(n : int, out r : int) { r := fib(n); };
procedure P(x : int) {
  var r : int := 0;
  call G(16, out r);
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(j)` computed in a loop for `j` from 1 to 16 before a failing assertion. -/
private def loop :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int) {
  var j : int := 0;
  while (int.lt(j, 16)) { j := int.add(j, 1); var r : int := fib(j); }
  check [t]: int.gt(x, 0);
};
#end

/-- A failing assertion, then `dup` nested 12 times over the input `c`, which the obligation does
    not read. -/
private def tail :=
#strata
program Core;
inline function dup (v : int) : int
{ if int.gt(v, 0) then int.add(v, v) else int.sub(v, v) }
procedure P(x : int, c : int) {
  check [t]: int.gt(x, 0);
  var d : int := dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(c))))))))))));
};
#end

/-- The in-out input `h` rebuilt from its field and read by `rd` before a failing assertion. -/
private def heapRead :=
#strata
program Core;
datatype H { MkH(d : int) };
function rd (h : H) : int { H..d!(h) }
procedure P(inout h : H, x : int) {
  h := MkH(H..d!(h));
  var v : int := rd(h);
  check [t]: x != 7;
};
#end

/-- Covers over the input `c`, one nesting `dup` 12 times, before a failing assertion. -/
private def unitDefault :=
#strata
program Core;
inline function dup (v : int) : int
{ if int.gt(v, 0) then int.add(v, v) else int.sub(v, v) }
procedure P(x : int, c : int) {
  cover [cv]: int.gt(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(dup(c)))))))))))), 0);
  var d : int := int.add(c, 1);
  cover [cv2]: int.gt(d, 0);
  cover [cv3]: int.lt(d, 5);
  check [t]: int.gt(x, 0);
};
#end

/-- The omitted map `g` updated from its own entry, then read by a cover. -/
private def mapSelfRead :=
#strata
program Core;
procedure P(inout g : Map int int) {
  check [a]: int.le(g[5], 1);
  g[2] := g[0];
  cover [c]: int.le(g[1], 1);
};
#end

/-- The omitted map `g` passed updated from its own entry to a formal named `g` that the callee
    reads, before a failing assertion. -/
private def callSelfRead :=
#strata
program Core;
procedure F(g : Map int int, out y : int) { y := g[1]; };
procedure P(inout g : Map int int, x : int) {
  var y : int := 0;
  call F(g[2 := g[0]], out y);
  check [t]: x != 7;
};
#end

/-- A cover that holds, then `fib(12)`. -/
private def coverFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 12;
  cover [c]: int.gt(x, 0);
  var r : int := fib(j);
};
#end

/-- `coverFib` with its cover in the then branch of an `if *`. -/
private def coverIte :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 12;
  if * { cover [c]: int.gt(x, 0); } else { }
  var r : int := fib(j);
};
#end

/-- `coverFib` with its cover in the else branch of an `if *`. -/
private def coverElse :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 12;
  if * { } else { cover [c]: int.gt(x, 0); }
  var r : int := fib(j);
};
#end

/-- `coverFib` with its cover in the body of a `while *`. -/
private def coverLoop :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 12;
  while * { cover [c]: int.gt(x, 0); }
  var r : int := fib(j);
};
#end

/-- A failing assertion in the then branch of an `if *`, then `fib(12)`. -/
private def assertIte :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 12;
  if * { check [a]: int.lt(x, 0); } else { }
  var r : int := fib(j);
};
#end

/-- A call whose callee's precondition fails, then `fib(12)`. -/
private def callPre :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure Q(y : int) spec { requires [qp]: int.gt(y, 0); } { };
procedure P(x : int, j : int) {
  assume [jj]: j == 12;
  call Q(x);
  var r : int := fib(j);
};
#end

/-- Eight assertions comparing `x` with `fib(6) + k`. -/
private def fibAsserts :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int) {
  check [a0]: x != int.add(fib(6), 0);
  check [a1]: x != int.add(fib(6), 1);
  check [a2]: x != int.add(fib(6), 2);
  check [a3]: x != int.add(fib(6), 3);
  check [a4]: x != int.add(fib(6), 4);
  check [a5]: x != int.add(fib(6), 5);
  check [a6]: x != int.add(fib(6), 6);
  check [a7]: x != int.add(fib(6), 7);
};
#end

/-- `fib(12)` computed and checked only when `x > 0`, before an assertion that fails only when
    `x <= 0`. -/
private def otherBranch :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int) {
  assume [jj]: j == 12;
  var r : int := 0;
  if (int.gt(x, 0)) { r := fib(j); check [u]: int.ge(r, 0); } else { r := 0; }
  check [t]: int.gt(x, 0);
};
#end

/-- `callSelfRead` with a map of sequences, whose default is the constant map of the empty
    sequence. -/
private def callSelfReadSeq :=
#strata
program Core;
procedure F(g : Map int (Sequence int), out y : Sequence int) { y := g[1]; };
procedure P(inout g : Map int (Sequence int), x : int) {
  var y : Sequence int;
  call F(g[2 := g[0]], out y);
  check [t]: x != 7;
};
#end

/-- The free variable named `n`, annotated `int`. -/
private def iv (n : String) : Expression.Expr := .read coreLoc n (some .int)

/-- The integer operator `op`, of type `int → int → τ`, applied to `a` and `b`. -/
private def iop (op : String) (τ : Lambda.LMonoTy) (a b : Expression.Expr) : Expression.Expr :=
  .app coreLoc (.app coreLoc (.op coreLoc op (some (.arrow .int (.arrow .int τ)))) a) b

/-- A procedure with inputs `x0 … x599`, the assumptions `xi >= 0`, the definitions
    `s0 := x0` and `si := s(i-1) + xi`, and the failing assertion `s599 > 7`. -/
private def wide : Core.Program :=
  let n := 600
  let x (i : Nat) := iv s!"x{i}"
  let s (i : Nat) := iv s!"s{i}"
  { decls := [.proc
      { header := { name := "P", typeArgs := [],
                    inputs := (List.range n).map fun i => (⟨s!"x{i}", ()⟩, .int), outputs := [] },
        spec := { preconditions := [], postconditions := [] },
        body := .structured ((List.range n).map (fun i => Statement.assume s!"a{i}"
            (iop "Int.Ge" .bool (x i) (.intConst coreLoc 0)) .empty) ++
          (List.range n).map (fun i => Statement.init ⟨s!"s{i}", ()⟩ (.forAll [] .int)
            (.det (if i == 0 then x 0 else iop "Int.Add" .int (s (i - 1)) (x i))) .empty) ++
          [Statement.check "t" (iop "Int.Gt" .bool (s (n - 1)) (.intConst coreLoc 7)) .empty])
          false } .empty] }

/-- The verdict of `t` under `--cel-mode gating`, with the reason the lift gives for not
    confirming it, under each VC generator of `modes`, at the budget `budget`. -/
private def run (verify : VerifyOptions → IO VCResults) (budget : Nat := testBudget)
    (modes : List Core.VCGenMode := [.symbolic, .wp]) : IO Unit := do
  for v in modes do
    let opts := { VerifyOptions.quiet with
      vcgen := v, celMode := .gating, liftWorkBudget := budget }
    for r in ← verify opts do
      if r.obligation.label == "t" then
        IO.println s!"{repr v}: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3888 steps)) (some (the replay ran out of its work budget (3888 steps)))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps)) (some (the replay ran out of its work budget (2916 steps)))
-/
#guard_msgs in
#eval run fun opts => Core.verify fib12 (options := opts)

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3888 steps)) (some (the replay ran out of its work budget (3888 steps)))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps)) (some (the replay ran out of its work budget (2916 steps)))
-/
#guard_msgs in
#eval run fun opts => Core.verify fib16 (options := opts)

/-- The verdict of `t` in `p` under `--cel-mode gating --vcgen wp`. -/
private def verdictWP (p : StrataDDM.Program) : IO String := do
  let rs ← Core.verify p (options := { VerifyOptions.quiet with
    vcgen := .wp, celMode := .gating, liftWorkBudget := testBudget })
  return (rs.toList.find? (·.obligation.label == "t")).elim "" (·.formatOutcome)

/-- `fib12` and `fib16` report the same budget reason: each of their replays stops at the same
    share, although `fib(16)` is about 7 times `fib(12)`'s work. -/
private def fib16Bounded : IO Unit := do
  IO.println s!"fib12: {← verdictWP fib12}\nfib16: {← verdictWP fib16}"

/--
info: fib12: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps))
fib16: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps))
-/
#guard_msgs in
#eval fib16Bounded

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify fib9 (options := opts)

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3888 steps)) (some (the replay ran out of its work budget (3888 steps)))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps)) (some (the replay ran out of its work budget (2916 steps)))
-/
#guard_msgs in
#eval run fun opts => Core.verify fib10 (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run (fun opts => Core.verify fib20 (options := opts)) Core.defaultLiftWorkBudget

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (777777 steps)) (some (the replay ran out of its work budget (777777 steps)))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (583333 steps)) (some (the replay ran out of its work budget (583333 steps)))
-/
#guard_msgs in
#eval run (fun opts => Core.verify fib21 (options := opts)) Core.defaultLiftWorkBudget

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3888 steps)) (some (the replay ran out of its work budget (3888 steps)))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps)) (some (the replay ran out of its work budget (2916 steps)))
-/
#guard_msgs in
#eval run fun opts => Core.verify callee (options := opts)

/--
info: Core.VCGenMode.symbolic: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3888 steps)) (some (the replay ran out of its work budget (3888 steps)))
Core.VCGenMode.wp: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps)) (some (the replay ran out of its work budget (2916 steps)))
-/
#guard_msgs in
#eval run fun opts => Core.verify loop (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.always): ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.never): ❌ fail none
-/
#guard_msgs in
#eval run (fun opts => IO.FS.withTempDir fun dir => do
  match ← (_root_.Core.verify wide dir opts).toBaseIO with
  | .ok rs => pure rs
  | .error e => throw (IO.userError (toString e.message))) Core.defaultLiftWorkBudget
  [.symbolic, .wp, .symexec .always, .symexec .never]

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify tail (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify heapRead (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify unitDefault (options := opts)

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.never): ❌ fail (fail on 1 path, pass on 1 path) none
Core.VCGenMode.symexec (Core.MergeMode.always): ❌ fail none
-/
#guard_msgs in
#eval run (fun opts => Core.verify otherBranch (options := opts)) testBudget
  [.symbolic, .wp, .symexec .never, .symexec .always]

/-- Eight paths to one assertion, each failing it: three choices of `c`, each adding or
    subtracting one from `s`, before `big`. -/
private def perPath :=
#strata
program Core;
procedure P(out s : int) {
  var c : int;
  s := 0;
  havoc c;
  if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c;
  if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c;
  if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  check [big]: s == 12345;
};
#end

/-- The verdict of `big` in `perPath` under `--cel-mode gating`, with the reason the lift gives
    for not confirming it, under the path explorer (`--vcgen symexec`) per path and merged. -/
private def runPerPath : IO Unit := do
  for v in [Core.VCGenMode.symexec .never, .symexec .always] do
    let opts := { VerifyOptions.quiet with
      vcgen := v, celMode := .gating, liftWorkBudget := testBudget }
    for r in ← Core.verify perPath (options := opts) do
      IO.println s!"{repr v}: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symexec (Core.MergeMode.never): ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.always): ❌ fail none
-/
#guard_msgs in
#eval runPerPath

/-- The verdict of every check of `mapSelfRead` under `--cel-mode gating`, each VC generator. -/
private def runMapSelfRead : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let opts := { VerifyOptions.quiet with
      vcgen := v, celMode := .gating, liftWorkBudget := testBudget }
    for r in ← Core.verify mapSelfRead (options := opts) do
      IO.println s!"{repr v}: {r.obligation.label}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic: a: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.symbolic: c: ✅ pass
Core.VCGenMode.wp: a: ❓ unknown (counterexample not confirmed)
Core.VCGenMode.wp: c: ✅ pass
-/
#guard_msgs in
#eval runMapSelfRead

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify callSelfRead (options := opts)

/-- The verdict of every check of `p` labeled with one of `labels`, under `--cel-mode off` and
    `--cel-mode gating`, each VC generator. -/
private def runModes (p : StrataDDM.Program) (labels : List String) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    for m in [Core.CELMode.off, .gating] do
      let opts := { VerifyOptions.quiet with
        vcgen := v, celMode := m, liftWorkBudget := testBudget }
      for r in ← Core.verify p (options := opts) do
        if labels.contains r.obligation.label then
          IO.println s!"{repr v} {repr m}: {r.obligation.label}: {r.formatOutcome}"

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ✅ pass
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverFib ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ✅ pass
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverIte ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ✅ pass
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverElse ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: c: ❓ unknown
Core.VCGenMode.symbolic Core.CELMode.gating: c: ✅ pass
Core.VCGenMode.wp Core.CELMode.off: c: ❓ unknown
Core.VCGenMode.wp Core.CELMode.gating: c: ✅ pass
-/
#guard_msgs in
#eval runModes coverLoop ["c"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: a: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a: ❌ fail
-/
#guard_msgs in
#eval runModes assertIte ["a"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: $__callElimAssert_qp_1: ❌ fail
-/
#guard_msgs in
#eval runModes callPre ["$__callElimAssert_qp_1"]

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: a0: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a1: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a2: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a3: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a4: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a5: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a6: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.off: a7: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a0: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a1: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a2: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a3: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a4: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a5: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a6: ❌ fail
Core.VCGenMode.symbolic Core.CELMode.gating: a7: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a0: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a1: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a2: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a3: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a4: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a5: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a6: ❌ fail
Core.VCGenMode.wp Core.CELMode.off: a7: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a0: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a1: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a2: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a3: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a4: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a5: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a6: ❌ fail
Core.VCGenMode.wp Core.CELMode.gating: a7: ❌ fail
-/
#guard_msgs in
#eval runModes fibAsserts ((List.range 8).map (s!"a{·}"))

/-- A CFG body: `fib(12)` defined and checked by `a`, then `t`, which fails for `x <= 0`. -/
private def cfgFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int, out r : int)
cfg entry {
  entry: { assume [jj]: j == 12; r := fib(j); check [a]: int.gt(r, x); goto done; }
  done: { check [t]: int.gt(x, 0); return; }
};
#end

/-- The verdicts of `a` and `t` in `cfgFib` under `--vcgen symexec`, per path and merged, under
    `--cel-mode off` and `--cel-mode gating`, with the reason the lift gives for not confirming
    them. -/
private def runCFGFib : IO Unit := do
  for v in [Core.VCGenMode.symexec .never, .symexec .always] do
    for m in [Core.CELMode.off, .gating] do
      let opts := { VerifyOptions.quiet with
        vcgen := v, celMode := m, liftWorkBudget := testBudget }
      for r in ← Core.verify cfgFib (options := opts) do
        if ["a", "t"].contains r.obligation.label then
          IO.println s!"{repr v} {repr m}: {r.obligation.label}: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.off: a: ❓ unknown none
Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.off: t: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.gating: a: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2333 steps)) (some (the replay ran out of its work budget (2333 steps)))
Core.VCGenMode.symexec (Core.MergeMode.never) Core.CELMode.gating: t: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2333 steps)) (some (the replay ran out of its work budget (2333 steps)))
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.off: a: ❓ unknown none
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.off: t: ❌ fail none
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.gating: a: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2333 steps)) (some (the replay ran out of its work budget (2333 steps)))
Core.VCGenMode.symexec (Core.MergeMode.always) Core.CELMode.gating: t: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2333 steps)) (some (the replay ran out of its work budget (2333 steps)))
-/
#guard_msgs in
#eval runCFGFib

private def cfgBranchFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure P(x : int, j : int)
cfg entry {
  entry: { assume [jj]: j == 12; branch (int.gt(fib(j), 0)) goto l else goto r; }
  l: { goto done; }
  r: { goto done; }
  done: { check [t]: int.gt(x, 0); return; }
};
#end

/-- The verdict of `t` in `cfgBranchFib` under `--vcgen symexec`, merged, under `--cel-mode off`
    and `--cel-mode gating`, with the reason the lift gives for not confirming it. -/
private def runCFGBranchFib : IO Unit := do
  for m in [Core.CELMode.off, .gating] do
    let opts := { VerifyOptions.quiet with
      vcgen := .symexec .always, celMode := m, liftWorkBudget := testBudget }
    for r in ← Core.verify cfgBranchFib (options := opts) do
      if r.obligation.label == "t" then
        IO.println s!"{repr m}: t: {r.formatOutcome} {r.liftDemotion}"

/--
info: Core.CELMode.off: t: ❌ fail none
Core.CELMode.gating: t: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2333 steps)) (some (the replay ran out of its work budget (2333 steps)))
-/
#guard_msgs in
#eval runCFGBranchFib

/-- A CFG body: `y := g(x)` with `g` uninterpreted, then a call to `H`, whose body breaks its free
    postcondition `h_lt`, then `t`, which fails. -/
private def cfgUfCall :=
#strata
program Core;
function g (k : int) : int;
procedure H(a : int, out r : int)
spec { free ensures [h_lt]: int.lt(r, 10); }
{ r := 20; };
procedure F(x : int, out y : int, out r : int)
cfg entry {
  entry: { y := g(x); call H(x, out r); goto done; }
  done: { check [t]: int.gt(int.add(x, y), 0); return; }
};
#end

/-- The verdict of `t` in `cfgUfCall` under `--cel-mode gating --vcgen symexec`, per path and
    merged, at the total budgets 50, 200, 1,000 and 35,000 steps, with the reason the lift gives
    for not confirming it. -/
private def runCFGUfCall : IO Unit := do
  for v in [Core.VCGenMode.symexec .never, .symexec .always] do
    for b in [50, 200, 1000, 35000] do
      let opts := { VerifyOptions.quiet with vcgen := v, celMode := .gating, liftWorkBudget := b }
      for r in ← Core.verify cfgUfCall (options := opts) do
        if r.obligation.label == "t" then
          IO.println s!"{repr v} {b}: {r.formatOutcome} {repr r.liftUnconfirmed}"

/--
info: Core.VCGenMode.symexec (Core.MergeMode.never) 50: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
Core.VCGenMode.symexec (Core.MergeMode.never) 200: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (13 steps), and its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.outOfWorkAnd (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr))
Core.VCGenMode.symexec (Core.MergeMode.never) 1000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (66 steps), and its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.outOfWorkAnd (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr))
Core.VCGenMode.symexec (Core.MergeMode.never) 35000: ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr)
Core.VCGenMode.symexec (Core.MergeMode.always) 50: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
Core.VCGenMode.symexec (Core.MergeMode.always) 200: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (13 steps), and its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.outOfWorkAnd (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr))
Core.VCGenMode.symexec (Core.MergeMode.always) 1000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (66 steps), and its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.outOfWorkAnd (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr))
Core.VCGenMode.symexec (Core.MergeMode.always) 35000: ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr)
-/
#guard_msgs in
#eval runCFGUfCall

/--
info: Core.VCGenMode.symbolic: ❌ fail none
Core.VCGenMode.wp: ❌ fail none
-/
#guard_msgs in
#eval run fun opts => Core.verify callSelfReadSeq (options := opts)

/-- `fib(8)`, then a branch on the uninterpreted `g(x)`, before a failing assertion. -/
private def ufBranch :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
function g(k : int) : bool;
procedure F(x : int, j : int) {
  assume [jj]: j == 8;
  var r : int := fib(j);
  var y : int := 0;
  if (g(x)) { y := 1; } else { y := 2; }
  check [t]: int.gt(y, 1);
};
#end

/-- The verdict of `t` in `ufBranch` under `--cel-mode gating --vcgen wp` at the total budgets
    19,000 and 19,250 steps. -/
private def runUfBranch : IO Unit := do
  for b in [19000, 19250] do
    let opts := { VerifyOptions.quiet with vcgen := .wp, celMode := .gating, liftWorkBudget := b }
    for r in ← Core.verify ufBranch (options := opts) do
      if r.obligation.label == "t" then
        IO.println s!"{b}: {r.formatOutcome}"

/--
info: 19000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (1583 steps), and its replay cannot evaluate an expression it reaches)
19250: ❌ fail
-/
#guard_msgs in
#eval runUfBranch

/-- `fib(8)`, then a branch on the uninterpreted `g(x)` compared with it, before an assertion
    on `x` that fails. -/
private def ufFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
function g(k : int) : int;
procedure F(x : int, j : int) {
  assume [jj]: j == 8;
  var r : int := fib(j);
  var y : int := 0;
  if (int.gt(g(x), r)) { y := 1; } else { y := 2; }
  check [t]: int.gt(x, 0);
};
#end

/-- `ufFib` with the assumption `g(x) > 0` before the branch. -/
private def ufAssume :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
function g(k : int) : int;
procedure F(x : int, j : int) {
  assume [jj]: j == 8;
  var r : int := fib(j);
  assume [ga]: int.gt(g(x), 0);
  var y : int := 0;
  if (int.gt(g(x), r)) { y := 1; } else { y := 2; }
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(14)`, then a call whose callee's body breaks its free postcondition `g_lt_10`, then
    `fib(14)` again, before a failing assertion: every replay that gets past the call stops at
    `g_lt_10`. -/
private def stopFib :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure H(a : int, out r : int)
spec { free ensures [g_lt_10]: int.lt(r, 10); }
{ r := 20; };
procedure F(x : int) {
  var u : int := fib(14);
  var r : int := 0;
  call H(x, out r);
  var v : int := fib(14);
  check [t]: int.lt(r, 5);
};
#end

/-- A call of `G(8)`, which computes `fib(8)` with the postcondition `r == fib(n)`, then a branch
    on the uninterpreted `g(x)` compared with its result, before an assertion on `x` that fails. -/
private def callEns :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
function g(k : int) : int;
procedure G(n : int, out r : int)
spec { ensures [en]: r == fib(n); }
{ r := fib(n); };
procedure F(x : int) {
  var r : int := 0;
  call G(8, out r);
  var y : int := 0;
  if (int.gt(g(x), r)) { y := 1; } else { y := 2; }
  check [t]: int.gt(x, 0);
};
#end

/-- `fib(8)`, then a branch on the uninterpreted `g(x)` whose one side calls a callee whose body
    breaks its free postcondition `h_lt`, before a failing assertion: per path, the path through
    the call stops at `h_lt` while the other path's lift runs out of its work budget. -/
private def brStop :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
function g(k : int) : int;
procedure H(a : int, out r : int)
spec { free ensures [h_lt]: int.lt(r, 10); }
{ r := 20; };
procedure F(x : int) {
  var u : int := fib(8);
  var r : int := 0;
  if (int.gt(g(x), 0)) { call H(x, out r); } else { r := fib(8); }
  check [t]: int.gt(x, 0);
};
#end

/-- For each program and VC generator, the results of `t` at total budgets from 2,000 to
    7,000,000 steps (35,000 to 7,000,000 for `callEns`, 600,000 to 7,000,000 for `stopFib`,
    20,000 to 7,000,000 for `brStop`):
    how many are `❌ fail`, how many `❓ unknown` with a reason (a stop, `stops at`, or the work
    budget and a stop), how many `❓ unknown` without one (`counterexample not confirmed` alone);
    how many `❓ unknown` at a budget below one that gives `❌ fail` do not name the work budget,
    which would hide the shortfall; how many give the work budget alone at a budget above one
    whose reason names a stop, which would hide the stop, the more specific hint; how many name
    a stop alone at a budget below one that gives `❌ fail`, where more budget helps; and how many
    name a stop for the shown model that the reason of that model's own lift
    (`VCResult.liftUnconfirmed`) does not name, a stop not of that model (a stop of the probed
    model is labelled `with the probed model`). None of the last four may be nonzero. -/
private def runBudgetSweep : IO Unit := do
  let modes : List (String × VCGenMode) :=
    [("wp", .wp), ("symbolic", .symbolic), ("symexec merged", .symexec .always),
     ("symexec per path", .symexec .never)]
  let small := [2000, 4000, 8000, 14000, 20000, 30000, 7000000]
  for (name, p, budgets) in [("ufFib", ufFib, small), ("ufAssume", ufAssume, small),
      ("ufBranch", ufBranch, small), ("callEns", callEns, [35000, 36000, 36500, 7000000]),
      ("stopFib", stopFib, [600000, 900000, 1000000, 7000000]),
      ("brStop", brStop, [20000, 22000, 7000000])] do
    for (mn, v) in modes do
      let mut verdicts : Array (Nat × String × Bool) := #[]
      for b in budgets do
        let opts := { VerifyOptions.quiet with vcgen := v, celMode := .gating, liftWorkBudget := b }
        for r in ← Core.verify p (options := opts) do
          if r.obligation.label == "t" then
            let s := r.formatOutcome
            let has (t : String) := (s.splitOn t).length > 1
            -- The text before the probed model's label speaks of the shown model.
            let own := (s.splitOn "with the probed model").headD s
            let ownStop := (own.splitOn "stops at").length > 1
            let budget := has "work budget"
            let k := if s.startsWith "❌" then "fail"
              else if has "(counterexample not confirmed)" then "bare"
              else if budget && has "stops at" then "both"
              else if has "stops at" then "stop"
              else if budget then "budget"
              else "why"
            -- A stop named for the shown model is one its own lift's reason names.
            let backed := !ownStop || match r.liftUnconfirmed.bind (·.stop?) with
              | some (.stopsAt l) => (own.splitOn s!"'{l}'").length > 1
              | _ => false
            verdicts := verdicts.push (b, k, backed)
      let count k := (verdicts.filter (·.2.1 == k)).size
      let unbudgeted := verdicts.filter fun (b, k, _) =>
        k != "fail" && k != "budget" && k != "both" &&
          verdicts.any fun (b', k', _) => b' > b && k' == "fail"
      let hidden := verdicts.filter fun (b, k, _) =>
        k == "budget" && verdicts.any fun (b', k', _) => b' < b && (k' == "stop" || k' == "both")
      let stopBelowFail := verdicts.filter fun (b, k, _) =>
        k == "stop" && verdicts.any fun (b', k', _) => b' > b && k' == "fail"
      let unbacked := verdicts.filter fun (_, _, ok) => !ok
      IO.println s!"{name}, {mn}: {count "fail"} ❌, \
        {count "why" + count "stop" + count "budget" + count "both"} ❓ with a reason \
        ({count "stop"} a stop, {count "both"} the budget and a stop), \
        {count "bare"} ❓ without one, {unbudgeted.size} ❓ below a ❌ without the budget, \
        {hidden.size} budget above a stop, {stopBelowFail.size} stops below a ❌, \
        {unbacked.size} stops the shown model's lift does not name"

/-! How the reasons of a lift combine (`UnconfirmedReason.above`, lower level first): the work
budget and a stop, from either level, are both kept, and `notGenuine` gives way to either. A
lift whose outcome stops at an assumption where another level ran out reports both
(`liftReason`). -/

#guard CexLift.UnconfirmedReason.above .outOfWork (.stopsAt "g_lt_10") =
  .outOfWorkAnd (.stopsAt "g_lt_10")
#guard CexLift.UnconfirmedReason.above (.stopsAt "g_lt_10") .outOfWork =
  .outOfWorkAnd (.stopsAt "g_lt_10")
#guard CexLift.UnconfirmedReason.above .outOfWork (.noBackLink "p") =
  .outOfWorkAnd (.noBackLink "p")
#guard CexLift.UnconfirmedReason.above .notGenuine .outOfWork = .outOfWork
#guard CexLift.UnconfirmedReason.above .outOfWork .notGenuine = .outOfWork
#guard CexLift.UnconfirmedReason.above (.stopsAt "a") (.stopsAt "b") = .stopsAt "a"
#guard CexLift.UnconfirmedReason.above (.outOfWorkAnd (.stopsAt "a")) (.stopsAt "b") =
  .outOfWorkAnd (.stopsAt "a")
#guard CexLift.UnconfirmedReason.above .notGenuine .notGenuine = .notGenuine
#guard liftReason (⟨[], .unconfirmed (.stopsAt "g_lt_10")⟩ : CexLift.Outcome Unit) true =
  .outOfWorkAnd (.stopsAt "g_lt_10")
#guard liftReason (⟨[], .unconfirmed (.stopsAt "g_lt_10")⟩ : CexLift.Outcome Unit) false =
  .stopsAt "g_lt_10"
#guard liftReason (⟨[], .unconfirmed .notGenuine⟩ : CexLift.Outcome Unit) true = .outOfWork
#guard liftReason (⟨[], .unconfirmed .notGenuine⟩ : CexLift.Outcome Unit) false = .notGenuine

/-! A replay that stops at an assumption and leaves no work reports both causes
(`UnconfirmedReason.ofStop`), and so do sliced pieces when one stops at an assumption and a later
one runs out (`concatSlicePieces`). -/

#guard CexLift.UnconfirmedReason.ofStop (some (.stopsAt "a")) 0 = .outOfWorkAnd (.stopsAt "a")
#guard CexLift.UnconfirmedReason.ofStop (some (.stopsAt "a")) 5 = .stopsAt "a"
#guard CexLift.UnconfirmedReason.ofStop none 0 = .outOfWork
#guard CexLift.UnconfirmedReason.ofStop none 5 = .notGenuine

/-- A slice of the empty program. -/
private def emptySlice : CexA Expression Command :=
  { cfg := .stmts [] (.ofStore (fun _ => none) Core.Factory), oracle := [] }

/-- A piece that confirms nothing and leaves no work, as one that runs out does. -/
private def ranOutPiece (_ : CexA Expression Command) (_ : Nat) : Option (SliceResult × Nat) :=
  some ({ slices := [], claim := none }, 0)

#guard (concatSlicePieces ranOutPiece [] (some (.stopsAt "s")) [emptySlice] 100).1.claim.reason =
  .outOfWorkAnd (.stopsAt "s")
#guard (concatSlicePieces ranOutPiece [] none [emptySlice] 100).1.claim.reason = .outOfWork
#guard (concatSlicePieces (fun _ w => some ({ slices := [], claim := none }, w)) []
  (some (.stopsAt "s")) [emptySlice] 100).1.claim.reason = .stopsAt "s"

/-! The text of a CFG rerun that confirms nothing (`cfgRerunText`): the stop the crossed outcome
names, with the work budget when a level ran out; else the rerun's own reason, after the work
budget; else the work budget. -/

/-- The text of a reason, the work budget written `B`. -/
private def toyText : CexLift.UnconfirmedReason → Option String
  | .outOfWork => some "B"
  | .stopsAt l => some s!"stops at {l}"
  | .outOfWorkAnd (.stopsAt l) => some s!"B, and stops at {l}"
  | _ => none

#guard cfgRerunText toyText (⟨[], .unconfirmed .notGenuine⟩ : CexLift.Outcome Unit) true
  (some "why") = some "B, and why"
#guard cfgRerunText toyText (⟨[], .unconfirmed .notGenuine⟩ : CexLift.Outcome Unit) false
  (some "why") = some "why"
#guard cfgRerunText toyText (⟨[], .unconfirmed (.stopsAt "a")⟩ : CexLift.Outcome Unit) true
  (some "why") = some "B, and stops at a"
#guard cfgRerunText toyText (⟨[], .unconfirmed .notGenuine⟩ : CexLift.Outcome Unit) true
  none = some "B"

/-- A call of `G(8)`, whose postcondition `en` the contract guard checks after the lift, before a
    failing assertion. -/
private def guardEns :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
procedure G(n : int, out r : int)
spec { ensures [en]: r == fib(n); }
{ r := fib(n); };
procedure F(x : int) {
  var r : int := 0;
  call G(8, out r);
  check [t]: int.gt(x, 0);
};
#end

/-- The outcome of `t` in `guardEns` under `--vcgen symbolic` at each total budget of `budgets`,
    with the reason the lift records (`VCResult.liftUnconfirmed`). -/
private def guardEnsRun (budgets : List Nat) : IO Unit := do
  for b in budgets do
    let opts := { VerifyOptions.quiet with
      vcgen := .symbolic, celMode := .gating, liftWorkBudget := b }
    for r in ← Core.verify guardEns (options := opts) do
      if r.obligation.label == "t" then
        IO.println s!"{b}: {r.formatOutcome} {repr r.liftUnconfirmed}"

/-! When the contract guard runs out, the lift records the work budget as its reason, whichever
check runs out (`VCResult.liftCheckedWithin`): from 35,150 to 35,300 steps the contract guard
runs out of the 3,855 to 3,872 steps the lift leaves. -/

/--
info: 35100: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3900 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
35125: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3902 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
35150: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3855 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
35200: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3861 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
35250: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3866 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
35300: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (3872 steps)) some (Imperative.CexLift.UnconfirmedReason.outOfWork)
35325: ❌ fail none
-/
#guard_msgs in
#eval guardEnsRun [35100, 35125, 35150, 35200, 35250, 35300, 35325]

/-- An assumption `ga` on the uninterpreted `g`, which the extraction's replay does not evaluate,
    before an assumption `big` whose VC check is costly. -/
private def gaBig :=
#strata
program Core;
rec function fib (k : int) : int
decreases k
{ if int.lt(k, 2) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2))) };
function g(k : int) : int;
procedure F(x : int, j : int) {
  assume [jj]: j == 14;
  assume [ga]: int.gt(g(x), 0);
  assume [big]: int.ge(fib(j), 0);
  check [t]: int.gt(x, 0);
};
#end

/-- The outcome of `t` in `gaBig` under `--vcgen wp` at each total budget of `budgets`, with the
    reason the lift records (`VCResult.liftUnconfirmed`). -/
private def gaBigRun (budgets : List Nat) : IO Unit := do
  for b in budgets do
    let opts := { VerifyOptions.quiet with
      vcgen := .wp, celMode := .gating, liftWorkBudget := b }
    for r in ← Core.verify gaBig (options := opts) do
      if r.obligation.label == "t" then
        IO.println s!"{b}: {r.formatOutcome} {repr r.liftUnconfirmed}"

/-! Until the VC check of `gaBig` fits the budget, the lift replays, and its replay stops at `ga`,
which it cannot evaluate at any budget; the text names the work budget first, then that stop,
whichever lift of the line ran out (`VCResult.merge.withBudgetOf`). -/

/--
info: 35000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (2916 steps), and its replay cannot evaluate the assumption 'ga') some (Imperative.CexLift.UnconfirmedReason.outOfWorkAnd (Imperative.CexLift.UnconfirmedReason.cannotEvaluate "ga"))
300000: ❓ unknown (counterexample not confirmed: the replay ran out of its work budget (25000 steps), and its replay cannot evaluate the assumption 'ga') some (Imperative.CexLift.UnconfirmedReason.outOfWorkAnd (Imperative.CexLift.UnconfirmedReason.cannotEvaluate "ga"))
1000000: ❌ fail none
-/
#guard_msgs in
#eval gaBigRun [35000, 300000, 1000000]

/-- The outcome of `t` in `callEns` under `--vcgen symexec` merged at each total budget of
    `budgets`, with the reason the lift records (`VCResult.liftUnconfirmed`). -/
private def callEnsMergedRun (budgets : List Nat) : IO Unit := do
  for b in budgets do
    let opts := { VerifyOptions.quiet with
      vcgen := .symexec .always, celMode := .gating, liftWorkBudget := b }
    for r in ← Core.verify callEns (options := opts) do
      if r.obligation.label == "t" then
        IO.println s!"{b}: {r.formatOutcome} {repr r.liftUnconfirmed}"

/--
info: 35000: ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr)
7000000: ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches) some (Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr)
-/
#guard_msgs in
#eval callEnsMergedRun [35000, 7000000]

/--
info: ufFib, wp: 0 ❌, 7 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufFib, symbolic: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufFib, symexec merged: 0 ❌, 7 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufFib, symexec per path: 2 ❌, 5 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufAssume, wp: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufAssume, symbolic: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufAssume, symexec merged: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufAssume, symexec per path: 2 ❌, 5 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufBranch, wp: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufBranch, symbolic: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufBranch, symexec merged: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
ufBranch, symexec per path: 3 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
callEns, wp: 0 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
callEns, symbolic: 2 ❌, 2 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
callEns, symexec merged: 0 ❌, 4 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
callEns, symexec per path: 3 ❌, 1 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
stopFib, wp: 0 ❌, 4 ❓ with a reason (3 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
stopFib, symbolic: 0 ❌, 4 ❓ with a reason (3 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
stopFib, symexec merged: 0 ❌, 4 ❓ with a reason (3 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
stopFib, symexec per path: 0 ❌, 4 ❓ with a reason (3 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
brStop, wp: 1 ❌, 2 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
brStop, symbolic: 1 ❌, 2 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
brStop, symexec merged: 1 ❌, 2 ❓ with a reason (0 a stop, 0 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
brStop, symexec per path: 1 ❌, 2 ❓ with a reason (0 a stop, 1 the budget and a stop), 0 ❓ without one, 0 ❓ below a ❌ without the budget, 0 budget above a stop, 0 stops below a ❌, 0 stops the shown model's lift does not name
-/
#guard_msgs in
#eval runBudgetSweep

end Strata.CounterexampleWorkBudgetTest
