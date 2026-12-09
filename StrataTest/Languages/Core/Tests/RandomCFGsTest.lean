/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import StrataTest.Languages.Core.Tests.RandomCFGs

/-! # The random CFG programs are well-typed, and have the shapes they are for

Every program of `generateCFG` places its declarations by the CFG type checker's rules, so
each must type-check; a program that does not is a bug in the generator or in the checker.
The tests check that on seeds 0 to 199, and count the shapes the generator exists to make:
blocks with several predecessors, bodies with several finishing blocks, and names declared in
two blocks. One test prints the program of seed 15, so that a change to the random stream,
on which the seed ranges of the tests that use this generator depend, shows here; another
checks that each shrinking step shortens the printed program. -/

meta section

namespace Core.RandomCFGsTest

open Core.RandomCFGs

/-- The CFG bodies of `p`. -/
def bodies (p : Program) : List DetCFG :=
  p.decls.filterMap fun
    | .proc q _ => match q.body with | .cfg g _ => some g | _ => none
    | _ => none

/-- Whether `g` declares some name in two blocks. -/
def twoDeclarers (g : DetCFG) : Bool :=
  let xs := g.blocks.flatMap fun (_, b) => b.cmds.filterMap fun
    | .cmd (.init x _ _ _) => some x.name
    | _ => none
  xs.eraseDups.length != xs.length

/-- The number of blocks of `g` with `k` or more distinct predecessors. -/
def blocksWithPreds (k : Nat) (g : DetCFG) : Nat :=
  let preds := g.predMap
  (g.blocks.filter fun (l, _) => (preds.getD l []).eraseDups.length ≥ k).length

/-- The number of blocks of `g` that end the procedure. -/
def finishes (g : DetCFG) : Nat :=
  (g.blocks.filter fun (_, b) => match b.transfer with | .finish _ => true | _ => false).length

/-- The counts of `survey`. -/
structure Counts where
  bodies : Nat := 0
  blocks : Nat := 0
  joins : Nat := 0
  wideJoins : Nat := 0
  manyFinishes : Nat := 0
  twoDeclarers : Nat := 0
  deriving Repr

/-- For seeds `first`, …, `first + count - 1`: the seeds whose program does not type-check,
    with the error; the number of bodies, of blocks, of joins (blocks with two or more
    predecessors), of blocks with three or more, of bodies with two or more finishing
    blocks, and of bodies that declare a name in two blocks. -/
def survey (first count : Nat) : List (Nat × String) × Counts := Id.run do
  let mut bad : List (Nat × String) := []
  let mut c : Counts := {}
  for seed in [first:first + count] do
    let p := generateCFG seed
    if let .error e := Core.typeCheck .quiet p then bad := bad ++ [(seed, e.message)]
    for g in bodies p do
      c := { c with bodies := c.bodies + 1, blocks := c.blocks + g.blocks.length,
                    joins := c.joins + blocksWithPreds 2 g, wideJoins := c.wideJoins + blocksWithPreds 3 g,
                    manyFinishes := c.manyFinishes + (if finishes g ≥ 2 then 1 else 0),
                    twoDeclarers := c.twoDeclarers + (if twoDeclarers g then 1 else 0) }
  return (bad, c)

/-! ## The tests

Seeds 0 to 199: every program type-checks. The shapes are bounded below, not pinned, so that
a change to the shared generator does not break these tests unless it loses them (except
the pinned program at the end). The generator makes 394 bodies, 1,598 blocks, 236 blocks
with two or more predecessors and 32 with three or more, 133 bodies with two or more
finishing blocks, and 26 bodies that declare a name in two blocks. -/

/-- info: [] -/
#guard_msgs in
#eval (survey 0 200).1

#guard
  let c := (survey 0 200).2
  c.bodies ≥ 300 && c.blocks ≥ 1200 && c.joins ≥ 150 && c.wideJoins ≥ 20 &&
    c.manyFinishes ≥ 90 && c.twoDeclarers ≥ 10

/-! Every block is reachable from the entry, as the generator promises: the CFG type checker
sees an unreachable block in isolation, so `survey` would not notice one. -/
#guard (List.range 200).all fun s =>
  (bodies (generateCFG s)).all fun g => g.reachableLabels.size == g.blocks.length

/-! Each shrinking step of `shrinksCFG` gives a program whose printed form is shorter, as the
shrinker of `EvalVerifyAgreementTest.lean` assumes; checked on seeds 0 to 49. -/
#guard (List.range 50).all fun s =>
  let p := generateCFG s
  (shrinksCFG p).all fun q =>
    (Strata.Core.formatProgram q).pretty.length < (Strata.Core.formatProgram p).pretty.length

/--
info: program Core;

procedure p0 (a : int, b : bool, c : int)
cfg B0 {
  B0: {
    assert [a0]: int.ge(int.neg(c), c);
    branch (!(!true)) goto B1 else goto B2;
  }
  B1: {
    assert [a1]: int.gt(int.mod(1, 2), int.sub(a, 2));
    var z : int;
    z := int.sub(if false then 2 else z, int.sub(z, a));
    branch (int.sub(3, c) == c) goto B2 else goto B2;
  }
  B2: {
    var w : bool := !(c == a) == int.le(c, a);
    return;
  }
};
-/
#guard_msgs in
#eval IO.println (Strata.Core.formatProgram (generateCFG 15))

end Core.RandomCFGsTest

end
