/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Core.Tests.ExplorerClientTestSupport
import StrataDDM.Integration.Lean.HashCommands

/-! # The path explorer's client interface (`ExplorerClient`, `exploreWith`)

What a client is told at each step (`StepInfo`) and merge, where branch regions end (`left`),
and what `exploreWith` returns: the paths that ended and the obligations with their client
state. Each program is Core source, translated and type-checked as the verifier does before VC
generation (`procOf`).
-/

meta section

namespace ExplorerClientTest

open Core Core.SymExec Lambda Imperative SymExecTestSupport ExplorerClientTestSupport

/-! ## The running example -/

/--
info: path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  new $__syms_2
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  left 0
  end: r = 0
path 1 finished
  entry: x = $__symx_0, r = $__symr_1
  new $__syms_2
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  left 0
  end: r = $__syms_2
-/
#guard_msgs in
#eval printLogs (runWith example1 logger)

/--
info: path 3 finished
  entry: x = $__symx_0, r = $__symr_1
  new $__syms_2
  merge on int.gt($__symx_0, 0), define $__symr_3 := if int.gt($__symx_0, 0) then $__syms_2 else 0
    then: fork int.gt($__symx_0, 0): then (region 0; writes r), left 0
    else: fork int.gt($__symx_0, 0): else (region 0; writes r), left 0
  end: r = $__symr_3
-/
#guard_msgs in
#eval printLogs (runWith example1 logger .always)

-- The final symbol counter: the two formals and the `havoc`.
#guard (runWith example1 logger).map (·.next) == some 3

/-! ## A client does not change the tree

A client that watches every step gives the same tree and obligations as no client. -/

/-- Nested `if`s on `x`; the inner `if` of the else-branch repeats the outer guard. -/
private def nested := procOf <|
#strata
program Core;
procedure P(x : int, out r : int) {
  r := 0;
  if (int.gt(x, 0)) {
    if (int.gt(x, 5)) { r := 1; } else { r := 2; }
  } else {
    if (int.gt(x, 0)) { r := 3; } else { r := 4; }
  }
  assert [nonneg]: int.ge(r, 0);
};
#end

/-- A structured body whose then-branch exits the block early, with a postcondition. -/
private def early := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
spec { ensures [post]: int.gt(r, 6); }
{
  b: {
    if (int.gt(x, 0)) { r := 7; exit b; }
    r := 5;
  }
};
#end

/-- A CFG diamond: a branch on `x` whose two blocks meet at `done`. -/
private def diamond := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto b; }
  a: { r := 1; goto done; }
  b: { r := 2; goto done; }
  done: { assert [pos]: int.gt(r, 0); return; }
};
#end

/-- A CFG whose two forks share the merge block `done`. -/
private def sharedJoin := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { r := 0; branch (int.gt(x, 0)) goto a else goto done; }
  a: { branch (int.gt(x, 5)) goto b else goto done; }
  b: { r := 1; goto done; }
  done: { assert [nonneg]: int.ge(r, 0); return; }
};
#end

#guard [example1, nested, early, diamond, sharedJoin].all fun p =>
  [MergePolicy.never, .always].all fun pol =>
    (run p pol).map shape == (runWith p logger pol).map (shape ·.result)

/-! ## Branches -/

-- In the then-branch the inner `if` forks again (region 1), and its region ends before the
-- outer one's. In the else-branch the inner `if` repeats the outer guard, which the path
-- condition decides: one outcome, logged as `decided`.
/--
info: path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  decided int.gt($__symx_0, 0): else (region 2; writes r)
  left 2
  left 0
  end: r = 4
path 3 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  fork int.gt($__symx_0, 5): then (region 1; writes r)
  left 1
  left 0
  end: r = 1
path 4 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  fork int.gt($__symx_0, 5): else (region 1; writes r)
  left 1
  left 0
  end: r = 2
-/
#guard_msgs in
#eval printLogs (runWith nested logger)

/-- Inner guards the path condition decides on each side of the outer fork: each is logged as
    `decided`, with a region of its own. -/
private def decidedBoth := procOf <|
#strata
program Core;
procedure P(x : int, out r : int) {
  if (int.gt(x, 0)) {
    if (int.gt(x, 0)) { r := 1; } else { r := 2; }
  } else {
    if (int.gt(x, 0)) { r := 3; } else { r := 4; }
  }
};
#end
/--
info: path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  decided int.gt($__symx_0, 0): else (region 2; writes r)
  left 2
  left 0
  end: r = 4
path 1 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  decided int.gt($__symx_0, 0): then (region 1; writes r)
  left 1
  left 0
  end: r = 1
-/
#guard_msgs in
#eval printLogs (runWith decidedBoth logger)

/-- A literal guard: one outcome, logged as `decided`. -/
private def literal := procOf <|
#strata
program Core;
procedure P(x : int, out r : int) {
  if (int.gt(1, 0)) { r := 1; } else { r := 2; }
};
#end
/--
info: path 0 finished
  entry: x = $__symx_0, r = $__symr_1
  decided true: then (region 0; writes r)
  left 0
  end: r = 1
-/
#guard_msgs in
#eval printLogs (runWith literal logger)

-- A CFG diamond: one branch outcome per side at `entry`; the jumps `goto done` are no branch.
/--
info: path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  left 0
  end: r = 2
path 1 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  left 0
  end: r = 1
-/
#guard_msgs in
#eval printLogs (runWith diamond logger)

/-- A CFG whose second jump repeats the first one's guard: on each path the path condition
    decides it, so it is logged as `decided`, with the side the path condition gives. -/
private def cfgDecided := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto b; }
  a: { branch (int.gt(x, 0)) goto c else goto d; }
  b: { branch (int.gt(x, 0)) goto c else goto d; }
  c: { r := 1; goto done; }
  d: { r := 2; goto done; }
  done: { assert [pos]: int.gt(r, 0); return; }
};
#end

/--
info: path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  decided int.gt($__symx_0, 0): else (region 2; writes r)
  left 2 0
  end: r = 2
path 1 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  decided int.gt($__symx_0, 0): then (region 1; writes r)
  left 1 0
  end: r = 1
-/
#guard_msgs in
#eval printLogs (runWith cfgDecided logger)

/-- A CFG jump whose two targets are the same block: it still forks on its guard (the two paths'
    conditions differ), and it is logged as a fork like any other. -/
private def sameTargets := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto a; }
  a: { r := 1; return; }
};
#end

/--
info: path 1 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0)
  left 0
  end: r = 1
path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0)
  left 0
  end: r = 1
-/
#guard_msgs in
#eval printLogs (runWith sameTargets logger)

/-- A nondeterministic jump: it forks on the choice it makes, and is logged as a fork with a
    region like a branch on a condition. -/
private def nondetJump := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { goto a, b; }
  a: { r := 1; goto done; }
  b: { r := 2; goto done; }
  done: { assert [pos]: int.gt(r, 0); return; }
};
#end

/--
info: path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  new $__sym2
  fork $__sym2: else (region 0; writes r)
  left 0
  end: r = 2
path 1 finished
  entry: x = $__symx_0, r = $__symr_1
  new $__sym2
  fork $__sym2: then (region 0; writes r)
  left 0
  end: r = 1
-/
#guard_msgs in
#eval printLogs (runWith nondetJump logger)

/-- The structured shape, except that at a fork each side's path condition gets one more entry,
    `extra: true`, after the guard: a fork without the shape merging needs. -/
private def extraAtFork : ProcBodyShape {} (StmtConfig {}) :=
  { structuredShape {} with
    step := fun fuel c cfg st =>
      let outs := (structuredShape {}).step fuel c cfg st
      if outs.length == 2 then
        outs.map fun (o, st') => (o, { st' with pc := ("extra", Core.true, #[]) :: st'.pc })
      else outs }

-- At such a fork no join opens: the branch is still logged as a fork, but the two paths do
-- not merge, even under `merged`.
/--
info: path 1 finished
  new $__syms_2
  fork int.gt($__sx_0, 0): then (region 0; writes r)
  left 0
path 2 finished
  new $__syms_2
  fork int.gt($__sx_0, 0): else (region 0; writes r)
  left 0
-/
#guard_msgs in
#eval printLogs <| example1.bind fun p => match p.body with
  | .structured ss _ =>
    letI := symLang {}
    let σ := (IStore.ofStore (fun _ => none)).update (⟨"x", ()⟩ : CoreIdent)
      (mkSym "$__s" 0 .int "x") |>.update (⟨"r", ()⟩ : CoreIdent) (mkSym "$__s" 1 .int "r")
    let env : IEnv Expression := { store := σ, factory := Core.Factory }
    some (exploreWith extraAtFork 10000
      { cfg := .stmts ss env, st := { next := 2 }, node := 0, budget := 1000, client := #[] }
      logger (MergePolicy.ofMode .always))
  | _ => none

/-! ## Where a branch's region ends (`left`) -/

-- An `exit` past the join: the exiting path leaves the fork's branches at the end of block `b`.
/--
info: path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  left 0
  end: r = 5
path 1 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  left 0
  end: r = 7
-/
#guard_msgs in
#eval printLogs (runWith early logger)

-- Two joins at the same block: under `merged`, two merges in a row; under `per-path`, none.
/--
info: path 6 finished
  entry: x = $__symx_0, r = $__symr_1
  merge on int.gt($__symx_0, 0), define $__symr_3 := if int.gt($__symx_0, 0) then $__symr_2 else 0
    then: fork int.gt($__symx_0, 0): then (region 0; writes r), merge on int.gt($__symx_0, 5), define $__symr_2 := if int.gt($__symx_0, 5) then 1 else 0,   then: fork int.gt($__symx_0, 5): then (region 1; writes r), left 1 0,   else: fork int.gt($__symx_0, 5): else (region 1; writes r), left 1 0
    else: fork int.gt($__symx_0, 0): else (region 0; writes r), left 0
  end: r = $__symr_3
-/
#guard_msgs in
#eval printLogs (runWith sharedJoin logger .always)
/--
info: path 3 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  fork int.gt($__symx_0, 5): then (region 1; writes r)
  left 1 0
  end: r = 1
path 4 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  fork int.gt($__symx_0, 5): else (region 1; writes r)
  left 1 0
  end: r = 0
path 2 finished
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  left 0
  end: r = 0
-/
#guard_msgs in
#eval printLogs (runWith sharedJoin logger)
#guard ((runWith sharedJoin logger .always).map (·.result.merges),
  (runWith sharedJoin logger).map (·.result.merges)) == (some 2, some 0)

/-! ## Ended paths -/

-- The ended stores: `r` is `s`'s symbol or `0` per path, and under `merged` the symbol that names
-- the merged value (`nameJoinValues`).
/-- info: [0, $__syms_2] -/
#guard_msgs in
#eval IO.println (endValues (runWith example1 .unit) "r")
/-- info: [$__symr_3] -/
#guard_msgs in
#eval IO.println (endValues (runWith example1 .unit .always) "r")
-- The join symbol's definition: the merged value.
/-- info: [[$__symr_3 := if int.gt($__symx_0, 0) then $__syms_2 else 0]] -/
#guard_msgs in
#eval IO.println (endJoinDefs (runWith example1 .unit .always))
-- `bigAssign`: the step that names a large value tells its definition; an equal value assigned
-- again reuses the symbol and defines nothing.
/--
info: path 0 finished
  entry: x = $__symx_0, r = $__symr_1, q = $__symq_2
  define $__symr_3 := int.add(int.add(int.add(int.add(int.add(int.add(int.add($__symx_0, 1), 2), 3), 4), 5), 6), 7)
  end: r = $__symr_3, q = $__symr_3
-/
#guard_msgs in
#eval printLogs (runWith bigAssign logger)
-- Under `merged`, `sharedJoin`'s two joins nest: the outer symbol's definition names the inner
-- one, and a merge keeps the inner definition unguarded.
/--
info: [[$__symr_2 := if int.gt($__symx_0, 5) then 1 else 0, $__symr_3 := if int.gt($__symx_0, 0) then $__symr_2 else 0]]
-/
#guard_msgs in
#eval IO.println (endJoinDefs (runWith sharedJoin .unit .always))


/-! ## A region ends at the first point every path from the branch reaches, not where its
    branches merge -/

-- `mergeInRegion`: `g`'s region ends at `X`, past the merge block `J`.
/--
info: path 3 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2
  fork $__symg_0: else (region 0; writes y)
  fork $__symh_1: then (region 1; writes y)
  left 1 0
  end: y = 1
path 1 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2
  fork $__symg_0: then (region 0; writes y)
  left 0
  end: y = 1
path 4 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2
  fork $__symg_0: else (region 0; writes y)
  fork $__symh_1: else (region 1; writes y)
  left 1 0
  end: y = 0
-/
#guard_msgs in
#eval printLogs (runWith mergeInRegion logger)

-- `chainedBranches`: each branch tells what its region writes, a decided one included: where
-- `x` is `1`, the branch on `x == 0` tells `writes y`, from the side not taken.
/--
info: path 2 finished
  entry: s = $__syms_0, x = $__symx_1, y = $__symy_2, z = $__symz_3
  fork $__syms_0: else (region 0; writes x)
  left 0
  decided true: then (region 1; writes y)
  left 1
  decided false: else (region 2; writes z)
  left 2
  end: x = 0, y = 1, z = 0
path 1 finished
  entry: s = $__syms_0, x = $__symx_1, y = $__symy_2, z = $__symz_3
  fork $__syms_0: then (region 0; writes x)
  left 0
  decided false: else (region 3; writes y)
  left 3
  decided true: then (region 4; writes z)
  left 4
  end: x = 1, y = 0, z = 1
-/
#guard_msgs in
#eval printLogs (runWith chainedBranches logger)

-- `raiseCheck`: `g`'s region ends at `C`, since its other side assumes `false`.
/--
info: path 1 infeasible noRaise
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2, w = $__symw_3
  fork $__symg_0: then (region 0)
  end: y = 0
path 3 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2, w = $__symw_3
  fork $__symg_0: else (region 0)
  left 0
  fork $__symh_1: then (region 1; writes y)
  left 1
  end: y = 2
path 4 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2, w = $__symw_3
  fork $__symg_0: else (region 0)
  left 0
  fork $__symh_1: else (region 1; writes y)
  left 1
  end: y = 1
-/
#guard_msgs in
#eval printLogs (runWith raiseCheck logger)

-- `exitInRegion`: `g`'s region ends at the end of `b`.
/--
info: path 3 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2
  fork $__symg_0: then (region 0; writes y)
  fork $__symh_1: then (region 1; writes y)
  left 1 0
  end: y = 0
path 2 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2
  fork $__symg_0: else (region 0; writes y)
  left 0
  end: y = 1
path 4 finished
  entry: g = $__symg_0, h = $__symh_1, y = $__symy_2
  fork $__symg_0: then (region 0; writes y)
  fork $__symh_1: else (region 1; writes y)
  left 1 0
  end: y = 1
-/
#guard_msgs in
#eval printLogs (runWith exitInRegion logger)

-- `exitAfterIf`: `g`'s region ends at the end of `c`.
/--
info: path 3 finished
  entry: g = $__symg_0, h = $__symh_1, z = $__symz_2
  fork $__symg_0: then (region 0; writes z)
  fork $__symh_1: then (region 1; writes z)
  left 1 0
  end: z = 1
path 2 finished
  entry: g = $__symg_0, h = $__symh_1, z = $__symz_2
  fork $__symg_0: else (region 0; writes z)
  left 0
  end: z = 0
path 4 finished
  entry: g = $__symg_0, h = $__symh_1, z = $__symz_2
  fork $__symg_0: then (region 0; writes z)
  fork $__symh_1: else (region 1; writes z)
  left 1 0
  end: z = 0
-/
#guard_msgs in
#eval printLogs (runWith exitAfterIf logger)

-- `loopRegion`: each guard's region ends at the loop's exit, not at the end of the body.
/--
info: path 1 finished
  entry: g = $__symg_0, y = $__symy_1, z = $__symz_2
  fork $__symg_0: then (region 0; writes y b)
  decided false: else (region 1; writes y b)
  left 1
  left 0
  end: y = 1, z = 1
path 2 finished
  entry: g = $__symg_0, y = $__symy_1, z = $__symz_2
  fork $__symg_0: else (region 0; writes y b)
  left 0
  end: y = 0, z = 1
-/
#guard_msgs in
#eval printLogs (runWith loopRegion logger)

-- `exitLoop`: `s` exits the loop from inside its body, so its region ends at the end of `L`;
-- it writes the rest of the body and, through the loop statement after the body, `y`, though
-- no path from `s` runs the loop body again; `z := 1`, after `L`, is not among them.
/--
info: path 4 finished
  entry: g = $__symg_0, s = $__syms_1, x = $__symx_2, y = $__symy_3, z = $__symz_4
  fork $__symg_0: then (region 0; writes y x b t)
  fork $__syms_1: else (region 1; writes x b y t)
  new $__symx_5
  decided false: else (region 2; writes y x b t)
  left 2 1 0
  end: x = $__symx_5, y = 1, z = 1
path 3 finished
  entry: g = $__symg_0, s = $__syms_1, x = $__symx_2, y = $__symy_3, z = $__symz_4
  fork $__symg_0: then (region 0; writes y x b t)
  fork $__syms_1: then (region 1; writes x b y t)
  left 1 0
  end: x = 0, y = 1, z = 1
path 2 finished
  entry: g = $__symg_0, s = $__syms_1, x = $__symx_2, y = $__symy_3, z = $__symz_4
  fork $__symg_0: else (region 0; writes y x b t)
  left 0
  end: x = 0, y = 0, z = 1
-/
#guard_msgs in
#eval printLogs (runWith exitLoop logger)

-- `loopCFG`: the back edge from `L` reaches `H` before `H`'s region ends at `X`, so `H`'s own
-- `z := 1` is among the region's writes, and `X`'s `w := 1` is not.
/--
info: path 1 finished
  entry: g = $__symg_0, b = $__symb_1, y = $__symy_2, z = $__symz_3, w = $__symw_4
  fork $__symg_0: then (region 0; writes y b z)
  decided false: else (region 1; writes y b z)
  left 1 0
  end: b = false, y = 1, z = 1, w = 1
path 2 finished
  entry: g = $__symg_0, b = $__symb_1, y = $__symy_2, z = $__symz_3, w = $__symw_4
  fork $__symg_0: else (region 0; writes y b z)
  left 0
  end: b = $__symg_0, y = 0, z = 1, w = 1
-/
#guard_msgs in
#eval printLogs (runWith loopCFG logger)

-- `exitEndCFG`: `T` and `X` both return, and a run jumps from each `return` to one exit block
-- (`wrapCFG`), so `g`'s region ends there: each path leaves it on entering that block (`left 0`),
-- and the region writes what `T`, `E` and `X` write (`w` only `X` writes).
/--
info: path 2 finished
  entry: g = $__symg_0, y = $__symy_1, z = $__symz_2, w = $__symw_3
  fork $__symg_0: else (region 0; writes y z w)
  left 0
  end: y = 0, z = 1, w = 1
path 1 finished
  entry: g = $__symg_0, y = $__symy_1, z = $__symz_2, w = $__symw_3
  fork $__symg_0: then (region 0; writes y z w)
  left 0
  end: y = 1, z = 0, w = 0
-/
#guard_msgs in
#eval printLogs (runWith exitEndCFG logger)

-- `noRegionEndCFG`: both sides of `g` assume `false`, so neither reaches the exit, no block
-- post-dominates `B`, and its region has no end: no path lists it as left, and the region writes
-- what `T` and `E` write.
/--
info: path 1 infeasible noT
  entry: g = $__symg_0, y = $__symy_1, z = $__symz_2
  fork $__symg_0: then (region 0; writes y z)
  end: y = 1, z = 0
path 2 infeasible noE
  entry: g = $__symg_0, y = $__symy_1, z = $__symz_2
  fork $__symg_0: else (region 0; writes y z)
  end: y = 0, z = 1
-/
#guard_msgs in
#eval printLogs (runWith noRegionEndCFG logger)

/-! ## Obligations with their client state (`Explored.obls`) -/

/-- Each recorded obligation's label, node and index, and whether the tree holds an obligation
    with the same label and path-condition length at that node and index. -/
private def oblPlaces {σ : Type} (r : Explored σ) : List (String × Nat × Nat × Bool) :=
  r.obls.toList.map fun c =>
    (c.obl.label, c.node, c.index, (r.result.nodes[c.node]?.bind (·.obls[c.index]?)).any fun o =>
      o.label == c.obl.label && o.pc.length == c.obl.pc.length)

-- Every obligation of the tree is recorded once, at its place in the tree.
#guard [example1, nested, diamond, sharedJoin, mergeInRegion].all fun p =>
  [MergePolicy.never, .always].all fun pol =>
    ((runWith p logger pol).map fun r =>
      (oblPlaces r).all (·.2.2.2) && r.obls.size == r.result.obligations.length) == some true

/-- Each recorded obligation's label with the `logger` state recorded with it. -/
private def oblLogs (r : Option (Explored (Array String))) : List (String × List String) :=
  (r.map fun r => r.obls.toList.map fun c => (c.obl.label, c.client.toList)).getD []

-- An obligation carries the client state of its own path after the step that recorded it: each
-- `pos` obligation's log has its path's side of the fork, and under `merged` the merge.
/--
info: [(pos, [entry: x = $__symx_0, r = $__symr_1, fork int.gt($__symx_0, 0): else (region 0; writes r), left 0]), (pos, [entry: x = $__symx_0, r = $__symr_1, fork int.gt($__symx_0, 0): then (region 0; writes r), left 0])]
-/
#guard_msgs in
#eval IO.println (oblLogs (runWith diamond logger))
/--
info: [(pos, [entry: x = $__symx_0, r = $__symr_1, merge on int.gt($__symx_0, 0), define $__symr_2 := if int.gt($__symx_0, 0) then 1 else 2,   then: fork int.gt($__symx_0, 0): then (region 0; writes r), left 0,   else: fork int.gt($__symx_0, 0): else (region 0; writes r), left 0])]
-/
#guard_msgs in
#eval IO.println (oblLogs (runWith diamond logger .always))


/-! ## Start state -/

-- A run started from a given client state carries it from the first step.
#guard ((runWith literal logger (start? := some #["given"])).bind fun r =>
  r.ended[0]?.bind (·.client[0]?)) == some "given"

/-! ## Paths ended by a bound, and stopped paths -/

-- At the path limit, the paths still pending are recorded with status `overPathLimit`.
/--
info: path 3 overPathLimit
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  fork int.gt($__symx_0, 5): then (region 1; writes r)
  end: r = 0
path 4 overPathLimit
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): then (region 0; writes r)
  fork int.gt($__symx_0, 5): else (region 1; writes r)
  end: r = 0
path 2 overPathLimit
  entry: x = $__symx_0, r = $__symr_1
  fork int.gt($__symx_0, 0): else (region 0; writes r)
  end: r = 0
-/
#guard_msgs in
#eval printLogs (runWith nested logger (cfg := { maxPaths := some 2 }))

/-- A stopped path: `stopped?` is set, and its store is the one before the step. -/
private def callPgm := procOf (name := "P") <|
#strata
program Core;
procedure Q() { };
procedure P(x : int, out r : int) {
  r := 1;
  call Q();
};
#end
/--
info: path 0 stopped (run interrupted: call (eliminate calls first))
  entry: x = $__symx_0, r = $__symr_1
  stopped (run interrupted: call (eliminate calls first))
  end: r = 1
-/
#guard_msgs in
#eval printLogs (runWith callPgm logger)
#guard endValues (runWith callPgm logger) "r" == ["1"]

end ExplorerClientTest

end -- meta section
