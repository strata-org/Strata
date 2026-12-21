/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataTest.Languages.Core.Tests.IncrementalTestUtils
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

/-!
# `assume; assert` pairs under the incremental back end

The WP generator puts each assertion that follows an assumption in the then arm of an `if *`,
whose else arm holds the rest of the body. `IncrementalSolve.readProgram`, as the verifier calls it
(`readTrees`), folds such a then arm
into its parent, so the body is one chain and one session walks it on one solver. The goals the
unfolded tree's plan sends alone (here, all six) are reported as sent alone: a goal the walk
proves keeps the walked result, and one it does not is sent alone after the walk
(`WorkItem.reaskAlone`). So the results, models included, are those of `incremental := false`,
and one goal, the refuted `c4`, is sent alone.
-/

namespace Strata.IncrementalCombTest
open _root_.Core (VerifyOptions)
open Strata.IncrementalTestUtils

/-- Six `assume; assert` pairs; `c4` is refuted (`x = 1` satisfies every assumption). -/
def sixPairs : Program :=
#strata
program Core;
procedure P(x : int)
{
  assume [h0]: int.gt(x, 0);
  assume [h1]: int.gt(x, int.neg(1));
  check [c1]: int.gt(int.add(x, 1), 1);
  assume [h2]: int.gt(x, int.neg(2));
  check [c2]: int.gt(int.add(x, 2), 2);
  assume [h3]: int.gt(x, int.neg(3));
  check [c3]: int.gt(int.add(x, 3), 3);
  assume [h4]: int.gt(x, int.neg(4));
  check [c4]: int.gt(x, 4);
  assume [h5]: int.gt(x, int.neg(5));
  check [c5]: int.gt(int.add(x, 5), 5);
  assume [h6]: int.gt(x, int.neg(6));
  check [c6]: int.gt(int.add(x, 6), 6);
};
#end

/-- The results of `verify` on the incremental back end for `program` under `options`, after
    checking that they print as those of `incremental := false`, with the counters of the run.
    `verify` is given the options and the back end to use, `none` for the default one. -/
def walkedAgainstReference (program : _root_.Core.Program) (options : VerifyOptions)
    (verify : VerifyOptions → Option _root_.Core.CoreSMTSolver → IO _root_.Core.VCResults) :
    IO (_root_.Core.VCResults × _root_.Statistics) := do
  let reference ← verify { options with incremental := false } none
  let (solver, last) ← recordingIncremental options program
  let walked ← verify { options with incremental := true } (some solver)
  let shown (rs : _root_.Core.VCResults) := toString (Std.format rs)
  unless shown walked == shown reference do
    throw (IO.userError s!"incremental:\n{shown walked}\ndiffers from:\n{shown reference}")
  pure (walked, (← Call.get last).stats)

/-- The printed results on the incremental back end, with the counts its run reported, after
    checking that they equal the printed results of `incremental := false`. -/
def compare (p : Program) (options : VerifyOptions := VerifyOptions.models) : IO Unit := do
  let (walked, s) ← walkedAgainstReference (← coreOf p) options fun options solver =>
    Core.verify p (options := options) (solver := solver)
  IO.println s!"sent alone: {s.get "incremental.sentAlone"}, \
    checks: {s.get "incremental.worker0.checks"}, contexts: {s.get "incremental.worker0.contexts"}"
  IO.println (toString (Std.format walked))

/--
info: sent alone: 1, checks: 6, contexts: 1

Obligation: c1
Property: assert
Result: ✅ pass

Obligation: c2
Property: assert
Result: ✅ pass

Obligation: c3
Property: assert
Result: ✅ pass

Obligation: c4
Property: assert
Result: ❌ fail
Model:
(x@0, 1)

Obligation: c5
Property: assert
Result: ✅ pass

Obligation: c6
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval compare sixPairs

/-- A refuted assertion followed by an assumption of `false`. The assumption is on the path of
    `c2` only, so `c1` (refuted by the evaluator) fails, as it does without the session. -/
def falseAfterRefuted : Program :=
#strata
program Core;
procedure P(x : int)
{
  assume true;
  check [c1]: false;
  assume [h2]: false;
  check [c2]: true;
};
#end

/--
info:

Obligation c1: failed!

Result obtained during evaluation.
sent alone: 1, checks: 0, contexts: 1

Obligation: c1
Property: assert
Result: ❌ fail

Obligation: c2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval compare falseAfterRefuted

/-- `falseAfterRefuted` with a first check only the solver refutes: `c1` is asked before `h2`
    reaches the solver, so it still reads fail. -/
def falseAfterSolverRefuted : Program :=
#strata
program Core;
procedure P(x : int)
{
  assume true;
  check [c1]: int.gt(x, 0);
  assume [h2]: false;
  check [c2]: true;
};
#end

/--
info: sent alone: 1, checks: 1, contexts: 1

Obligation: c1
Property: assert
Result: ❌ fail
Model:
(x@0, 0)

Obligation: c2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval compare falseAfterSolverRefuted

/-! ### A goal's own recursive definition does not reach the goals after it

`bad` does not terminate and is marked `unverified`, so no termination check of it is run, and its
definitional axioms are contradictory: `c1`, whose own expression brings them in, passes from
them. The fold puts `c2` on the session that checked `c1`, but `c2`'s own obligation does not hold
those axioms, and a solver that held them would prove the false `c2`. The solver is started again
after a goal whose own query brought in a recursive definition the path does not hold
(`Session.resetAfter`), as for sibling lemmas, so `c2` fails, as with `incremental := false`.
When an assumption on the path mentions `bad`, the obligations of `c1` and `c2` hold its axioms,
and both pass both ways. The solver is still started again after each goal: a path's function
definitions reach the goal's query only (`snapshotObligation`), not the path's context, so the
restart condition counts `bad` as each goal's own. -/

/-- The program `p` with every recursive function marked `unverified`. -/
def withUnverified (p : Program) : IO _root_.Core.Program := do
  let program ← match Strata.strataProgramToCore p with
    | .ok program => pure program
    | .error e => throw (IO.userError s!"{e}")
  pure { program with decls := program.decls.map fun
    | .recFuncBlock fs md =>
      .recFuncBlock (fs.map fun f => { f with attr := f.attr.push .unverified }) md
    | d => d }

/-- `compare` for a Core program, with the count of restarts after a recursive definition. -/
def compareCore (program : _root_.Core.Program) : IO Unit := do
  let verify (options : VerifyOptions) (solver : Option _root_.Core.CoreSMTSolver) :
      IO _root_.Core.VCResults := do
    match ← (Strata.Core.verifyProgram program options (solver := solver)).toBaseIO with
    | .ok rs => pure rs
    | .error e => throw (IO.userError e)
  let (walked, s) ← walkedAgainstReference program VerifyOptions.models verify
  IO.println s!"sent alone: {s.get "incremental.sentAlone"}, \
    checks: {s.get "incremental.worker0.checks"}, \
    recursive restarts: {s.get "incremental.recursiveResets"}"
  IO.println (toString (Std.format walked))

def recursiveInGoal : Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function bad (@[cases] n : MyNat) : int
{ if MyNat..isZero(n) then 0 else int.add(bad(n), 1) };
procedure P(m : MyNat, y : int)
{
  assume [h1]: int.lt(0, y);
  check [c1]: int.lt(bad(m), bad(m));
  assume [h2]: int.lt(1, y);
  check [c2]: int.lt(y, 0);
};
#end

/--
info: sent alone: 1, checks: 2, recursive restarts: 1

Obligation: c1
Property: assert
Result: ✅ pass

Obligation: c2
Property: assert
Result: ❌ fail
Model:
(y@1, 2)
-/
#guard_msgs in
#eval do compareCore (← withUnverified recursiveInGoal)

/-- `recursiveInGoal` with `bad` in the first assumption, so the path holds its axioms. -/
def recursiveOnPath : Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function bad (@[cases] n : MyNat) : int
{ if MyNat..isZero(n) then 0 else int.add(bad(n), 1) };
procedure P(m : MyNat, y : int)
{
  assume [h1]: int.lt(bad(m), y);
  check [c1]: int.lt(y, 1);
  assume [h2]: int.lt(1, y);
  check [c2]: int.lt(y, 0);
};
#end

/--
info: sent alone: 0, checks: 2, recursive restarts: 2

Obligation: c1
Property: assert
Result: ✅ pass

Obligation: c2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval do compareCore (← withUnverified recursiveOnPath)

/-! ### Stopping at the first error

Under `stopOnFirstError` the program is read without folding then arms
(`IncrementalSolve.readTrees`), so the run is planned and stopped as before folding: every goal
of a comb is a session sent alone, and no goal is walked and then re-sent. `k1` is a `cover`
that is unreachable, so it fails and stops the run: `c2` and `c3` are not checked, as with
`incremental := false`. -/

def stopAtKeptCover : Program :=
#strata
program Core;
procedure P(x : int)
{
  assume [h1]: int.gt(x, 0);
  cover [k1]: int.lt(x, 0);
  assume [h2]: int.gt(x, 1);
  check [c2]: int.gt(x, 0);
  assume [h3]: int.gt(x, 2);
  check [c3]: int.gt(x, 5);
};
#end

/--
info: sent alone: 1, checks: 0, contexts: 0

Obligation: k1
Property: cover
Result: ❌ fail

Obligation: c2
Property: assert
Result: ❓ not checked: the run stopped after k1

Obligation: c3
Property: assert
Result: ❓ not checked: the run stopped after k1
-/
#guard_msgs in
#eval compare stopAtKeptCover { VerifyOptions.models with stopOnFirstError := true }

/-- The kept failing `cover` after a proved assertion: the run stops at `k2`, so `c3` and `c4`
    are not checked. -/
def stopAtLaterKeptCover : Program :=
#strata
program Core;
procedure P(x : int)
{
  assume int.gt(x, 0);
  check int.ge(x, 0);
  assume int.gt(x, 1);
  cover [k2]: int.lt(x, 0);
  assume int.gt(x, 2);
  check [c3]: int.gt(x, 0);
  assume int.gt(x, 3);
  check [c4]: int.gt(x, 9);
};
#end

/--
info: sent alone: 2, checks: 0, contexts: 0

Obligation: assert_0
Property: assert
Result: ✅ pass

Obligation: k2
Property: cover
Result: ❌ fail

Obligation: c3
Property: assert
Result: ❓ not checked: the run stopped after k2

Obligation: c4
Property: assert
Result: ❓ not checked: the run stopped after k2
-/
#guard_msgs in
#eval compare stopAtLaterKeptCover { VerifyOptions.models with stopOnFirstError := true }

/-! ### Dropped trigger groups of goals re-sent alone

Each refuted assertion carries a trigger group the encoder drops (`{ f(a) }` misses `b`). Both
are walked and then sent alone, and each group is counted once, by the result reported: the
count equals that of the per-obligation back end. -/

def refutedWithDroppedGroups : Program :=
#strata
program Core;
function f (x : int) : int;
function g (x : int, y : int) : int;
procedure P(x : int)
{
  assume [h1]: int.gt(x, 0);
  check [c1]: forall a : int, b : int :: { f(a) } int.gt(g(a, b), f(a));
  assume [h2]: int.gt(x, 1);
  check [c2]: forall a : int, b : int :: { f(a) } int.lt(g(a, b), f(a));
};
#end

/-- The dropped-trigger-group statistic of `p` on the per-obligation back end and on the
    incremental one, with how many goals the incremental one sent alone, after checking that
    the two report the same results. -/
def droppedBoth (p : Program) (options : VerifyOptions := VerifyOptions.models) : IO Unit := do
  let program ← coreOf p
  let key := s!"{_root_.Core.Evaluator.Stats.smtDroppedTriggerGroups}"
  let (_, walked) ← walkedAgainstReference program options fun options solver =>
    Core.verify p (options := options) (solver := solver)
  let perObligation ← IO.FS.withTempDir fun dir => do
    let counter ← IO.mkRef 0
    let pctx ← (Strata.Pipeline.PipelineContext.create (outputMode := .quiet) : BaseIO _)
    let (solver, last) ← recording (_root_.Core.mkDefaultCoreSMTSolver
      { options with incremental := false } counter dir (pctx := pctx))
    let _ ← Core.verify p (options := { options with incremental := false })
      (solver := some solver)
    pure (← Call.get last).stats
  IO.println s!"per-obligation: {perObligation.get key}, incremental: {walked.get key}, \
    sent alone: {walked.get "incremental.sentAlone"}"

/-- info: per-obligation: 2, incremental: 2, sent alone: 2 -/
#guard_msgs in
#eval droppedBoth refutedWithDroppedGroups

/-- info: per-obligation: 2, incremental: 2, sent alone: 2 -/
#guard_msgs in
#eval droppedBoth refutedWithDroppedGroups { VerifyOptions.models with parallelWorkers := 4 }

/-! ### Goals re-sent alone, with several workers

With four workers, the goals the walk does not prove are sent alone by the workers that have no
session to walk, each as soon as the walk has left it unproved. Every assertion below is
refuted, so all four are sent alone, and the results are those of `incremental := false` with
four workers. -/

def failingPairs : Program :=
#strata
program Core;
procedure P(x : int)
{
  assume [h1]: int.gt(x, 1);
  check [c1]: int.gt(x, 6);
  assume [h2]: int.gt(x, 2);
  check [c2]: int.gt(x, 7);
  assume [h3]: int.gt(x, 3);
  check [c3]: int.gt(x, 8);
  assume [h4]: int.gt(x, 4);
  check [c4]: int.gt(x, 9);
};
#end

/--
info: sent alone: 4, checks: 4, contexts: 1

Obligation: c1
Property: assert
Result: ❌ fail
Model:
(x@0, 2)

Obligation: c2
Property: assert
Result: ❌ fail
Model:
(x@0, 3)

Obligation: c3
Property: assert
Result: ❌ fail
Model:
(x@0, 4)

Obligation: c4
Property: assert
Result: ❌ fail
Model:
(x@0, 5)
-/
#guard_msgs in
#eval compare failingPairs { VerifyOptions.models with parallelWorkers := 4 }

/-! ### Stopping at the first error, with several workers

With four workers, the per-obligation back end starts its first four goals together, so each
of them reports its own result even when one of them stops the run, and only the goals no worker
took before the stop read as not checked. Without folding, the incremental back end's four
workers take the sessions sent alone the same way. -/

/-- Stopping at the first error with four workers. -/
def stopWith4 : VerifyOptions :=
  { VerifyOptions.models with stopOnFirstError := true, parallelWorkers := 4 }

/-- `stopAtKeptCover` with four workers: `k1` fails and stops the run, but `c2` and `c3` were
    started with it, so each reports its own result. -/
def coverFirst : Program := stopAtKeptCover

/--
info: sent alone: 3, checks: 0, contexts: 0

Obligation: k1
Property: cover
Result: ❌ fail

Obligation: c2
Property: assert
Result: ✅ pass

Obligation: c3
Property: assert
Result: ❌ fail
Model:
(x@0, 3)
-/
#guard_msgs in
#eval compare coverFirst stopWith4

/-- A refuted assertion, then an unreachable `cover`, then a proved assertion. With four workers
    all three are started together and report their own results, and the run stops after `c1`,
    the first goal that fails. -/
def failThenCover : Program :=
#strata
program Core;
procedure P(x : int)
{
  assume [h1]: int.gt(x, 0);
  check [c1]: int.gt(x, 5);
  assume [h2]: int.gt(x, 1);
  cover [k2]: int.lt(x, 0);
  assume [h3]: int.gt(x, 2);
  check [c3]: int.gt(x, 0);
};
#end

/--
info: sent alone: 3, checks: 0, contexts: 0

Obligation: c1
Property: assert
Result: ❌ fail
Model:
(x@0, 1)

Obligation: k2
Property: cover
Result: ❌ fail

Obligation: c3
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval compare failThenCover stopWith4

-- With one worker, the run stops after `c1` and sends nothing after it.
/--
info: sent alone: 1, checks: 0, contexts: 0

Obligation: c1
Property: assert
Result: ❌ fail
Model:
(x@0, 1)

Obligation: k2
Property: cover
Result: ❓ not checked: the run stopped after c1

Obligation: c3
Property: assert
Result: ❓ not checked: the run stopped after c1
-/
#guard_msgs in
#eval compare failThenCover { VerifyOptions.models with stopOnFirstError := true }

/-- Four refuted assertions, then two that carry a trigger group the encoder drops. With four
    workers the first four are started together and each stops the run, so `c5` and `c6` are not
    checked. The per-obligation back end encodes every goal before it dispatches any, so it counts
    the groups of `c5` and `c6`; the incremental one, which sends each goal alone when it takes
    it, encodes neither, as before folding. With one worker, neither encodes a goal after `c1`. -/
def dropSixD : Program :=
#strata
program Core;
function f (x : int) : int;
function g (x : int, y : int) : int;
procedure P(x : int)
{
  assume [h1]: int.gt(x, 1);
  check [c1]: int.gt(x, 6);
  assume [h2]: int.gt(x, 2);
  check [c2]: int.gt(x, 7);
  assume [h3]: int.gt(x, 3);
  check [c3]: int.gt(x, 8);
  assume [h4]: int.gt(x, 4);
  check [c4]: int.gt(x, 9);
  assume [h5]: int.gt(x, 5);
  check [c5]: forall a : int, b : int :: { f(a) } int.gt(g(a, b), f(a));
  assume [h6]: int.gt(x, 6);
  check [c6]: forall a : int, b : int :: { f(a) } int.lt(g(a, b), f(a));
};
#end

/-- info: per-obligation: 2, incremental: 0, sent alone: 4 -/
#guard_msgs in
#eval droppedBoth dropSixD stopWith4

/-- info: per-obligation: 0, incremental: 0, sent alone: 1 -/
#guard_msgs in
#eval droppedBoth dropSixD { VerifyOptions.models with stopOnFirstError := true }

/-! ### Stopping at the first error, with a comb before another procedure

`Q` is a comb whose checks all hold and `P` holds one refuted check. Under `stopOnFirstError`
every goal is a session sent alone in plan order, so the results equal those of
`incremental := false`, with one worker and with four, whichever procedure comes first. -/

def combThenFail : Program :=
#strata
program Core;
procedure Q(x : int)
{
  assume [h1]: int.gt(x, 0);
  check [q1]: int.gt(x, 0);
  assume [h2]: int.gt(x, 1);
  check [q2]: int.gt(x, 1);
  assume [h3]: int.gt(x, 2);
  check [q3]: int.gt(x, 2);
};
procedure P(y : int)
{
  check [p1]: int.gt(y, 5);
};
#end

/-- `combThenFail` with `P` first. -/
def failThenComb : Program :=
#strata
program Core;
procedure P(y : int)
{
  check [p1]: int.gt(y, 5);
};
procedure Q(x : int)
{
  assume [h1]: int.gt(x, 0);
  check [q1]: int.gt(x, 0);
  assume [h2]: int.gt(x, 1);
  check [q2]: int.gt(x, 1);
  assume [h3]: int.gt(x, 2);
  check [q3]: int.gt(x, 2);
};
#end

/--
info: sent alone: 4, checks: 0, contexts: 0

Obligation: q1
Property: assert
Result: ✅ pass

Obligation: q2
Property: assert
Result: ✅ pass

Obligation: q3
Property: assert
Result: ✅ pass

Obligation: p1
Property: assert
Result: ❌ fail
Model:
(y@0, 0)
-/
#guard_msgs in
#eval compare combThenFail { VerifyOptions.models with stopOnFirstError := true }

/--
info: sent alone: 4, checks: 0, contexts: 0

Obligation: q1
Property: assert
Result: ✅ pass

Obligation: q2
Property: assert
Result: ✅ pass

Obligation: q3
Property: assert
Result: ✅ pass

Obligation: p1
Property: assert
Result: ❌ fail
Model:
(y@0, 0)
-/
#guard_msgs in
#eval compare combThenFail stopWith4

/--
info: sent alone: 4, checks: 0, contexts: 0

Obligation: p1
Property: assert
Result: ❌ fail
Model:
(y@0, 0)

Obligation: q1
Property: assert
Result: ✅ pass

Obligation: q2
Property: assert
Result: ✅ pass

Obligation: q3
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval compare failThenComb stopWith4

/--
info: sent alone: 0, checks: 1, contexts: 1

Obligation: p1
Property: assert
Result: ❌ fail
Model:
(y@0, 0)

Obligation: q1
Property: assert
Result: ❓ not checked: the run stopped after p1

Obligation: q2
Property: assert
Result: ❓ not checked: the run stopped after p1

Obligation: q3
Property: assert
Result: ❓ not checked: the run stopped after p1
-/
#guard_msgs in
#eval compare failThenComb { VerifyOptions.models with stopOnFirstError := true }

/-- A branch whose then arm holds a false assumption, then an else arm with a cover after a
    later assumption. Walking from the then arm to the else arm, the session's trail must be
    reset to the else arm's levels: with a stale trail, the reachable cover `b3` would read as
    failed. -/
def branchThenCover : Program :=
#strata
program Core;
procedure P(x : int)
{
  if * {
    assume [h]: false;
    check [a1]: int.gt(x, 3);
    check [a2]: int.gt(x, 4);
  } else {
    assume [g]: int.gt(x, 1);
    check [b1]: int.gt(x, 0);
    check [b2]: int.gt(x, int.neg(1));
    assume [k]: int.gt(x, 2);
    cover [b3]: int.gt(x, 9);
    check [b4]: int.gt(x, 1);
  }
};
#end

/--
info: sent alone: 0, checks: 3, contexts: 3

Obligation: a1
Property: assert
Result: ✅ pass

Obligation: a2
Property: assert
Result: ✅ pass

Obligation: b1
Property: assert
Result: ✅ pass

Obligation: b2
Property: assert
Result: ✅ pass

Obligation: b3
Property: cover
Result: ✅ pass
Model:
(x@0, 10) ($__ndelim_ite$_0@1, false)

Obligation: b4
Property: assert
Result: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval compare branchThenCover

end Strata.IncrementalCombTest
