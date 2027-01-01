/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section

---------------------------------------------------------------------
namespace Strata

/-! These tests pin how the symbolic evaluator (`--vcgen symbolic`) merges and splits paths,
so every run sets `vcgen := .symbolic`. -/

private def symQuiet : Core.VerifyOptions := { Core.VerifyOptions.quiet with vcgen := .symbolic }
private def symDefault : Core.VerifyOptions :=
  { Core.VerifyOptions.default with vcgen := .symbolic }

/-- Extract evaluator statistics from a program without running the solver. -/
private def getEvalStats (program : StrataDDM.Program)
    (options : Core.VerifyOptions := .quiet) : IO (Statistics × Nat) := do
  let (coreProgram, _) := Core.getProgram program
  let coreProgram ← IO.ofExcept (Core.typeCheck options coreProgram)
  match Core.buildEnv options coreProgram Core.Factory with
  | .error _ => return ({}, 0)
  | .ok (E, declStats) =>
    match Core.Program.eval E with
    | .error _ => return ({}, 0)
    | .ok (envs, evalStats) =>
      let numObligations := envs.foldl (fun acc e => acc + e.deferred.size) 0
      let stats := declStats.merge evalStats
      return (stats, numObligations)

private def statsLine (stats : Statistics) (numObs : Nat) : String :=
  let merged := stats.get s!"{Core.Evaluator.Stats.processIteBranches_merged}"
  let diverged := stats.get s!"{Core.Evaluator.Stats.processIteBranches_diverged}"
  let stmtMerged := stats.get s!"{Core.Evaluator.Stats.betweenStmt_capMerged}"
  s!"merged={merged} diverged={diverged} stmtMerged={stmtMerged} obligations={numObs}"

---------------------------------------------------------------------
-- issue419TestPgm
---------------------------------------------------------------------

def issue419TestPgm :=
#strata
program Core;
procedure first(x : int, out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  body: {
    if (int.lt(x, 0)) { r := int.sub(0, x); exit body; }
    r := x;
    exit body;
  }
};

procedure second() { check [a]: true; };
#end

-- No cap: two separate `post` VCs, one per path.
-- `second`'s obligation is checked once. `first`'s `post` is checked
-- on two paths, and its results are reported on one line (`groupByOrigin`).

/--
info: [Strata.Core] Type checking succeeded.


VCs:
Label: post
Property: assert
Assumptions:
<label_ite_cond_true: int.lt(x, 0)>: int.lt(x@1, 0)
Obligation:
int.ge(int.sub(0, x@1), 0)

Label: post
Property: assert
Assumptions:
<label_ite_cond_false: !(int.lt(x, 0))>: if int.lt(x@1, 0) then false else true
Obligation:
int.ge(x@1, 0)

Label: a
Property: assert
Obligation:
true

---
info:
Obligation: post
Property: assert
Result: ✅ pass

Obligation: a
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify issue419TestPgm (options := symDefault)

/--
info: merged=0 diverged=1 stmtMerged=0 obligations=3
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats issue419TestPgm
  IO.println (statsLine stats numObs)

-- Cap 1: two paths merged into one `post` VC with an ITE obligation.
/--
info: [Strata.Core] Type checking succeeded.


VCs:
Label: post
Property: assert
Assumptions:
<label_ite_cond_true: int.lt(x, 0)>: if int.lt(x@1, 0) then int.lt(x@1, 0) else true
<label_ite_cond_false: !(int.lt(x, 0))>: if if int.lt(x@1, 0) then false else true then if int.lt(x@1, 0) then false else true else true
Obligation:
int.ge(if int.lt(x@1, 0) then int.sub(0, x@1) else x@1, 0)

Label: a
Property: assert
Obligation:
true

---
info:
Obligation: post
Property: assert
Result: ✅ pass

Obligation: a
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify issue419TestPgm
  (options := { symDefault with pathCap := some 1 })

/--
info: merged=0 diverged=1 stmtMerged=1 obligations=2
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats issue419TestPgm
    (options := { symQuiet with pathCap := some 1 })
  IO.println (statsLine stats numObs)

-- Cap 4: under cap, same as no cap.
/--
info: merged=0 diverged=1 stmtMerged=0 obligations=3
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats issue419TestPgm
    (options := { symQuiet with pathCap := some 4 })
  IO.println (statsLine stats numObs)

---------------------------------------------------------------------
-- sequentialExitItePgm
---------------------------------------------------------------------

-- Each ITE has one branch that exits the enclosing block, so
-- paths grow linearly even without the cap.
def sequentialExitItePgm :=
#strata
program Core;


procedure p(c1 : bool, c2 : bool, c3 : bool, c4 : bool, out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  done: {
    if (c1) { r := 1; exit done; }
    if (c2) { r := 2; exit done; }
    if (c3) { r := 3; exit done; }
    if (c4) { r := 4; exit done; }
    r := 5;
  }
};
#end

/--
info:
Obligation: post
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify sequentialExitItePgm (options := symQuiet)
/--
info: merged=0 diverged=4 stmtMerged=0 obligations=5
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats sequentialExitItePgm
  IO.println (statsLine stats numObs)

-- Cap 1: between-statement merge keeps fallthrough to 1 path.
/--
info:
Obligation: post
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify sequentialExitItePgm
  (options := { symQuiet with pathCap := some 1 })

/--
info: merged=0 diverged=4 stmtMerged=1 obligations=1
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats sequentialExitItePgm
    (options := { symQuiet with pathCap := some 1 })
  IO.println (statsLine stats numObs)

---------------------------------------------------------------------
-- exponentialItePgm
---------------------------------------------------------------------

-- Each ITE has both branches continuing (exit from the inner block), so
-- paths double at each ITE: 2^4 = 16 without cap.
def exponentialItePgm :=
#strata
program Core;
procedure p(c1 : bool, c2 : bool, c3 : bool, c4 : bool, out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  b1: { if (c1) { r := 1; exit b1; } r := 2; }
  b2: { if (c2) { r := int.add(r, 10); exit b2; } r := int.add(r, 20); }
  b3: { if (c3) { r := int.add(r, 100); exit b3; } r := int.add(r, 200); }
  b4: { if (c4) { r := int.add(r, 1000); exit b4; } r := int.add(r, 2000); }
};
#end

/--
info: merged=0 diverged=15 stmtMerged=0 obligations=16
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats exponentialItePgm
  IO.println (statsLine stats numObs)

-- Cap 1: 4 statement merges, 1 obligation.
/--
info: merged=0 diverged=4 stmtMerged=4 obligations=1
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats exponentialItePgm
    (options := { symQuiet with pathCap := some 1 })
  IO.println (statsLine stats numObs)

-- Cap 2: batch processes both paths through each block, merges to 2.
/--
info: merged=0 diverged=7 stmtMerged=3 obligations=2
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats exponentialItePgm
    (options := { symQuiet with pathCap := some 2 })
  IO.println (statsLine stats numObs)

---------------------------------------------------------------------
-- nestedItePgm
---------------------------------------------------------------------

-- Outer ITEs whose branches contain inner ITEs with exits. Each outer branch
-- produces 2 results, so the outer ITE produces 4 (not 2). Two such outer ITEs
-- give 4×4 = 16.
def nestedItePgm :=
#strata
program Core;
procedure p(c1 : bool, c2 : bool, x : bool, y : bool, out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  b1: {
    if (c1) {
      inner1: { if (x) { r := 1; exit inner1; } r := 2; }
    } else {
      inner2: { if (y) { r := 3; exit inner2; } r := 4; }
    }
  }
  b2: {
    if (c2) {
      inner3: { if (x) { r := int.add(r, 10); exit inner3; } r := int.add(r, 20); }
    } else {
      inner4: { if (y) { r := int.add(r, 30); exit inner4; } r := int.add(r, 40); }
    }
  }
};
#end

/--
info: merged=0 diverged=15 stmtMerged=0 obligations=16
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats nestedItePgm
  IO.println (statsLine stats numObs)

-- Cap 1:
/--
info: merged=2 diverged=4 stmtMerged=4 obligations=1
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats nestedItePgm
    (options := { symQuiet with pathCap := some 1 })
  IO.println (statsLine stats numObs)

---------------------------------------------------------------------
-- sameExitCapPgm
---------------------------------------------------------------------

-- Both branches exit to the same label.
def sameExitCapPgm :=
#strata
program Core;
procedure p(c1 : bool, out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  done: {
    if (c1) { r := 1; exit done; } else { r := 2; exit done; }
  }
};
#end

/--
info:
Obligation: post
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify sameExitCapPgm (options := symQuiet)

/--
info: merged=0 diverged=1 stmtMerged=0 obligations=2
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats sameExitCapPgm
  IO.println (statsLine stats numObs)

/--
info: merged=0 diverged=1 stmtMerged=1 obligations=1
-/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats sameExitCapPgm
    (options := { symQuiet with pathCap := some 1 })
  IO.println (statsLine stats numObs)

/-- The then arm of `c` holds a split on `d` that exits `outer` on one side, and the else arm of `c`
    sets `r := -1`. `--path-cap` merges the paths of the split on `d` before those of the split
    on `c`, so `post` fails at every cap. -/
def exitInNestedThenPgm :=
#strata
program Core;
procedure p(c : bool, d : bool, e : bool, out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  r := 1;
  outer: {
    if (c) {
      if (d) { exit outer; }
      r := 5;
    } else { r := int.sub(0, 1); }
  }
};
#end

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenPgm
  (options := { symQuiet with pathCap := some 1 })

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenPgm
  (options := { symQuiet with pathCap := some 2 })

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenPgm
  (options := { symQuiet with pathCap := some 3 })

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenPgm
  (options := symQuiet)

/-- `exitInNestedThenPgm` followed, inside `outer`, by a split whose arms are equal. `post` fails
    at every cap. -/
def exitInNestedThenThenIfPgm :=
#strata
program Core;
procedure p(c : bool, d : bool, e : bool, out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  r := 1;
  outer: {
    if (c) {
      if (d) { exit outer; }
      r := 5;
    } else { r := int.sub(0, 1); }
    if (e) { r := r; } else { r := r; }
  }
};
#end

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenThenIfPgm
  (options := { symQuiet with pathCap := some 1 })

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenThenIfPgm
  (options := { symQuiet with pathCap := some 2 })

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenThenIfPgm
  (options := { symQuiet with pathCap := some 3 })

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenThenIfPgm
  (options := symQuiet)

/-- `exitInNestedThenThenIfPgm` followed by two more equal-armed splits and an assertion, instead
    of a postcondition. The assertion fails at every cap. -/
def exitInNestedThenAssertPgm :=
#strata
program Core;
procedure p(c : bool, d : bool, e : bool, out r : int)
{
  r := 1;
  outer: {
    if (c) {
      if (d) { exit outer; }
      r := 5;
    } else { r := int.sub(0, 1); }
    if (e) { r := r; } else { r := r; }
  }
  if (e) { r := r; } else { r := r; }
  if (e) { r := r; } else { r := r; }
  assert [a]: int.ge(r, 0);
};
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenAssertPgm
  (options := { symQuiet with pathCap := some 2 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenAssertPgm
  (options := { symQuiet with pathCap := some 3 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify exitInNestedThenAssertPgm
  (options := symQuiet)

/-- Two blocks, each shaped like `exitInNestedThenPgm`, then two splits with equal arms and an
    assertion, instead of a postcondition. The assertion fails at every cap. -/
def twoNestedExitBlocksAssertPgm :=
#strata
program Core;
procedure p(c : bool, d : bool, e : bool, out r : int)
{
  r := 1;
  outer1: {
    if (c) {
      if (d) { exit outer1; }
      r := 5;
    } else { r := int.sub(0, 1); }
  }
  outer2: {
    if (c) {
      if (d) { exit outer2; }
      r := 5;
    } else { r := int.sub(0, 1); }
  }
  if (e) { r := r; } else { r := r; }
  if (e) { r := r; } else { r := r; }
  assert [a]: int.ge(r, 0);
};
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify twoNestedExitBlocksAssertPgm
  (options := { symQuiet with pathCap := some 2 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify twoNestedExitBlocksAssertPgm
  (options := { symQuiet with pathCap := some 3 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify twoNestedExitBlocksAssertPgm
  (options := symQuiet)

/-- The then arm of `c` exits `outer` on two splits, `d` and `e`. The assertion after a split with
    equal arms fails at every cap. -/
def twoExitsPgm :=
#strata
program Core;
procedure p(c : bool, d : bool, e : bool, g : bool, out r : int)
{
  r := 1;
  outer: {
    if (c) {
      if (d) { exit outer; }
      if (e) { exit outer; }
      r := 5;
    } else { r := int.sub(0, 1); }
  }
  if (g) { r := r; } else { r := r; }
  assert [a]: int.ge(r, 0);
};
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify twoExitsPgm
  (options := { symQuiet with pathCap := some 2 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify twoExitsPgm
  (options := { symQuiet with pathCap := some 3 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify twoExitsPgm
  (options := symQuiet)

/-- A merging `if` on `e` after an unmerged split on `d` in the then arm of `c`. The assertion
    fails at every cap. -/
def plainIfResetPgm :=
#strata
program Core;
procedure p(c : bool, d : bool, e : bool, out r : int)
{
  r := 1;
  if (c) {
    b: { if (d) { exit b; } }
    if (e) { r := r; } else { r := r; }
  } else { r := int.sub(0, 1); }
  assert [a]: int.ge(r, 0);
};
#end

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify plainIfResetPgm
  (options := { symQuiet with pathCap := some 1 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify plainIfResetPgm
  (options := { symQuiet with pathCap := some 2 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify plainIfResetPgm
  (options := { symQuiet with pathCap := some 3 })

/--
info:
Obligation: a
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify plainIfResetPgm
  (options := symQuiet)

/-- The `cover` after the join of `exitInNestedThenPgm` is reachable (`c = false`) at every cap. -/
def coverAfterNestedExitPgm :=
#strata
program Core;
procedure p(c : bool, d : bool, e : bool, out r : int)
{
  r := 1;
  outer: {
    if (c) {
      if (d) { exit outer; }
      r := 5;
    } else { r := int.sub(0, 1); }
  }
  if (e) { r := r; } else { r := r; }
  cover [k]: int.lt(r, 0);
};
#end

/--
info:
Obligation: k
Property: cover
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify coverAfterNestedExitPgm
  (options := { symQuiet with pathCap := some 1 })

/--
info:
Obligation: k
Property: cover
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify coverAfterNestedExitPgm
  (options := { symQuiet with pathCap := some 2 })

/--
info:
Obligation: k
Property: cover
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify coverAfterNestedExitPgm
  (options := symQuiet)

/-- Four blocks, each holding a split on `d` nested in the then arm of a split on `c`, with an
    `exit` of the block on one side, and an assertion after each block. -/
def repeatedNestedExitPgm :=
#strata
program Core;
procedure p(c1 : bool, d1 : bool, c2 : bool, d2 : bool, c3 : bool, d3 : bool, c4 : bool, d4 : bool,
            out r : int)
spec { ensures [post]: (int.ge(r, 0)); }
{
  r := 0;
  o1: { if (c1) { if (d1) { r := int.add(r, 1); exit o1; } r := int.add(r, 2); } else { r := int.add(r, 3); } }
  assert [a1]: int.ge(r, 0);
  o2: { if (c2) { if (d2) { r := int.add(r, 1); exit o2; } r := int.add(r, 2); } else { r := int.add(r, 3); } }
  assert [a2]: int.ge(r, 0);
  o3: { if (c3) { if (d3) { r := int.add(r, 1); exit o3; } r := int.add(r, 2); } else { r := int.add(r, 3); } }
  assert [a3]: int.ge(r, 0);
  o4: { if (c4) { if (d4) { r := int.add(r, 1); exit o4; } r := int.add(r, 2); } else { r := int.add(r, 3); } }
  assert [a4]: int.ge(r, 0);
};
#end

/-- info: merged=0 diverged=80 stmtMerged=0 obligations=201 -/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats repeatedNestedExitPgm
  IO.println (statsLine stats numObs)

/-- info: merged=0 diverged=8 stmtMerged=8 obligations=5 -/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats repeatedNestedExitPgm
    (options := { symQuiet with pathCap := some 1 })
  IO.println (statsLine stats numObs)

---------------------------------------------------------------------
-- buggyPgm — negative soundness test
---------------------------------------------------------------------

-- The else branch sets `r := 0`, violating `ensures (r > 0)`.
-- This must fail both without and with `--path-cap <n>`, confirming
-- that merging paths does not weaken VCs.
def buggyPgm :=
#strata
program Core;
procedure buggy(c1 : bool, out r : int)
spec { ensures [post]: (int.gt(r, 0)); }
{
  done: {
    if (c1) { r := 1; exit done; }
    r := 0;
  }
};
#end

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify buggyPgm (options := symQuiet)

/-- info: merged=0 diverged=1 stmtMerged=0 obligations=2 -/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats buggyPgm (options := .quiet)
  IO.println (statsLine stats numObs)

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify buggyPgm
  (options := { symQuiet with pathCap := some 1 })

/-- info: merged=0 diverged=1 stmtMerged=1 obligations=1 -/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats buggyPgm
    (options := { symQuiet with pathCap := some 1 })
  IO.println (statsLine stats numObs)

/--
info:
Obligation: post
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify buggyPgm
  (options := { symQuiet with pathCap := some 5 })

/-- info: merged=0 diverged=1 stmtMerged=0 obligations=2 -/
#guard_msgs in
#eval do
  let (stats, numObs) ← getEvalStats buggyPgm
    (options := { symQuiet with pathCap := some 5 })
  IO.println (statsLine stats numObs)

---------------------------------------------------------------------
-- Dead-branch obligation tests
--
-- When an ITE condition is a concrete `true` or `false`, one branch is
-- unreachable. The evaluator must still generate obligations for any
-- `assert` or `cover` commands in the dead branch. Obligations are in program
-- order on the first path: a dead `then` branch's before the live `else`
-- branch's, a dead `else` branch's after the live `then` branch's.
---------------------------------------------------------------------

def concreteTrueDeadElse :=
#strata
program Core;
procedure p() {
  if (true) {
    check [live_then]: true;
  } else {
    check [dead_else]: true;
  }
};
#end

/--
info:
Obligation: live_then
Property: assert
Result: ✅ pass

Obligation: dead_else
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify concreteTrueDeadElse (options := symQuiet)

def concreteFalseDeadThen :=
#strata
program Core;
procedure p() {
  if (false) {
    check [dead_then]: true;
  } else {
    check [live_else]: true;
  }
};
#end

/--
info:
Obligation: dead_then
Property: assert
Result: ✅ pass

Obligation: live_else
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify concreteFalseDeadThen (options := symQuiet)

def concreteFalseDeadThenCover :=
#strata
program Core;
procedure p() {
  if (false) {
    cover [dead_cover]: true;
  } else {
    check [live_else]: true;
  }
};
#end

/--
info:
Obligation: dead_cover
Property: cover
Result: ❌ fail

Obligation: live_else
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify concreteFalseDeadThenCover (options := symQuiet)

def programOrderConcreteFalse :=
#strata
program Core;
procedure p() {
  check [pre]: true;
  if (false) {
    check [dead_then]: true;
  } else {
    check [live_else]: true;
  }
  check [post]: true;
};
#end

/--
info:
Obligation: pre
Property: assert
Result: ✅ pass

Obligation: dead_then
Property: assert
Result: ✅ pass

Obligation: live_else
Property: assert
Result: ✅ pass

Obligation: post
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify programOrderConcreteFalse (options := symQuiet)

-- Unreachable annotation test: with full check level, dead-branch asserts carry
-- `(❗unreachable in this context)` and dead-branch covers fail with the same annotation.
-- Within a dead branch, covers are emitted before asserts (collectDeadBranchDeferred
-- calls createUnreachableCoverObligations ++ createUnreachableAssertObligations).
def deadBranchAnnotations :=
#strata
program Core;
procedure p() {
  if (true) {
  } else {
    check [dead_assert]: true;
    cover  [dead_cover]:  true;
  }
};
#end

/--
info:
Obligation: dead_cover
Property: cover
Result: ❌ fail (❗unreachable in this context)

Obligation: dead_assert
Property: assert
Result: ✅ pass (❗unreachable in this context)
-/
#guard_msgs in
#eval Core.verify deadBranchAnnotations
        (options := { symDefault with verbose := .quiet, checkLevel := .full })

---------------------------------------------------------------------
-- No-duplication tests
--
-- When a concrete ITE's live branch contains a symbolic ITE with an exit
-- (producing multiple paths via processIteBranches), mergeResults unions
-- all paths' deferred obligations. Pre-ITE and dead-branch obligations
-- must appear exactly once — they are attached only to the first result.
---------------------------------------------------------------------

def noDupConcreteTrue :=
#strata
program Core;
procedure p(x : bool) {
  check [pre]: true;
  if (true) {
    done: {
      if (x) {
        check [then_path]: true;
        exit done;
      } else {
        check [else_path]: true;
      }
    }
  } else {
    check [dead_else]: true;
  }
  check [post]: true;
};
#end

/--
info:
Obligation: pre
Property: assert
Result: ✅ pass

Obligation: then_path
Property: assert
Result: ✅ pass

Obligation: dead_else
Property: assert
Result: ✅ pass

Obligation: post
Property: assert
Result: ✅ pass

Obligation: else_path
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify noDupConcreteTrue (options := symQuiet)

def noDupConcreteFalse :=
#strata
program Core;
procedure q(x : bool) {
  check [pre]: true;
  if (false) {
    check [dead_then]: true;
  } else {
    done: {
      if (x) {
        check [then_path]: true;
        exit done;
      } else {
        check [else_path]: true;
      }
    }
  }
  check [post]: true;
};
#end

/--
info:
Obligation: pre
Property: assert
Result: ✅ pass

Obligation: dead_then
Property: assert
Result: ✅ pass

Obligation: then_path
Property: assert
Result: ✅ pass

Obligation: post
Property: assert
Result: ✅ pass

Obligation: else_path
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify noDupConcreteFalse (options := symQuiet)

---------------------------------------------------------------------
/-! ## Test: scope of the live arm of an `if` whose guard folds to a literal

When the guard of an `if` evaluates to `true` or `false`, the symbolic
evaluator runs only the live arm. Variables declared in that arm are local to
it, so a later declaration of the same name in the enclosing block is a fresh
declaration, and every path that reaches a later assertion yields a VC for it.
-/


/-- On the path `d <= 0` the block declares `z` in the arm of `if (true)` and
again after it; `b` fails on that path (for example `c = 0`). -/
private def foldedArmThenRedeclare : StrataDDM.Program :=
#strata
program Core;
procedure P(c : int, d : int, out x : int)
{
  L: {
    if (int.gt(d, 0)) { assume [f]: false; exit L; } else { }
    if (true) { var z : int; } else { }
    var z : int;
  }
  check [b]: int.ge(c, 2);
};
#end

/--
info: [Strata.Core] Type checking succeeded.


VCs:
Label: b
Property: assert
Assumptions:
<label_ite_cond_true: int.gt(d, 0)>: int.gt(d@1, 0)
f: false
Obligation:
int.ge(c@1, 2)

Label: b
Property: assert
Assumptions:
<label_ite_cond_false: !(int.gt(d, 0))>: if int.gt(d@1, 0) then false else true
Obligation:
int.ge(c@1, 2)

---
info:
Obligation: b
Property: assert
Result: ❌ fail
Model:
(c@1, 0) (d@1, 0)
-/
#guard_msgs in
#eval Core.verify foldedArmThenRedeclare (options := symDefault)

/-- An assertion after the second declaration of `z`, on the path `d <= 0`. -/
private def foldedArmAssertAfterRedeclare : StrataDDM.Program :=
#strata
program Core;
procedure P(c : int, d : int, out x : int)
{
  L: {
    if (int.gt(d, 0)) { assume [f]: false; exit L; } else { }
    if (true) { var z : int; } else { }
    var z : int;
    check [a]: int.ge(c, 3);
  }
  check [b]: int.ge(c, 2);
};
#end

/--
info: [Strata.Core] Type checking succeeded.


VCs:
Label: b
Property: assert
Assumptions:
<label_ite_cond_true: int.gt(d, 0)>: int.gt(d@1, 0)
f: false
Obligation:
int.ge(c@1, 2)

Label: a
Property: assert
Assumptions:
<label_ite_cond_false: !(int.gt(d, 0))>: if int.gt(d@1, 0) then false else true
Obligation:
int.ge(c@1, 3)

Label: b
Property: assert
Assumptions:
<label_ite_cond_false: !(int.gt(d, 0))>: if int.gt(d@1, 0) then false else true
Obligation:
int.ge(c@1, 2)

---
info:
Obligation: b
Property: assert
Result: ❌ fail
Model:
(d@1, 0) (c@1, 0) 

Obligation: a
Property: assert
Result: ❌ fail
Model:
(c@1, 0) (d@1, 0)
-/
#guard_msgs in
#eval Core.verify foldedArmAssertAfterRedeclare (options := symDefault)

/-- Single path: the live arm of `if (true)` and of `if (false)` declares a
variable that is declared again after the `if`. -/
private def foldedArmSinglePath : StrataDDM.Program :=
#strata
program Core;
procedure P(out x : int)
{
  if (true) { var y : int; } else { }
  var y : int;
  if (false) { } else { var w : int; }
  var w : int;
  assume [p]: int.gt(y, w);
  check [yw]: int.ge(y, w);
};
#end

/--
info: [Strata.Core] Type checking succeeded.


VCs:
Label: yw
Property: assert
Assumptions:
p: int.gt(y@2, w@2)
Obligation:
int.ge(y@2, w@2)

---
info:
Obligation: yw
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify foldedArmSinglePath (options := symDefault)

/-- Guards `1 == 1` and `c == c`. -/
private def foldedArmEqGuards : StrataDDM.Program :=
#strata
program Core;
procedure P(c : int, out x : int)
{
  if (1 == 1) { var y : int; } else { }
  var y : int;
  if (c == c) { var w : int; } else { }
  var w : int;
  assume [p]: int.gt(y, w);
  check [yw]: int.ge(y, w);
};
#end

/--
info: [Strata.Core] Type checking succeeded.


VCs:
Label: yw
Property: assert
Assumptions:
p: int.gt(y@2, w@2)
Obligation:
int.ge(y@2, w@2)

---
info:
Obligation: yw
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify foldedArmEqGuards (options := symDefault)

/-- The live arm of `if (true)` exits the block `L`: the arm's scope is popped
on the exiting path too, so `L` pops its own scope and `w` is declared again
afterwards without error. -/
private def foldedArmExit : StrataDDM.Program :=
#strata
program Core;
procedure P(out x : int)
{
  L: { var w : int; if (true) { exit L; } else { } }
  var w : int;
  check [w0]: int.ge(w, w);
};
#end

/--
info: [Strata.Core] Type checking succeeded.


VCs:
Label: w0
Property: assert
Obligation:
int.ge(w@2, w@2)

---
info:
Obligation: w0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify foldedArmExit (options := symDefault)

---------------------------------------------------------------------

end Strata

end
