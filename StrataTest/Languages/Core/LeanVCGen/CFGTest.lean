/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.Env
import Strata.Languages.Core.Monadic.LeanVCGen.Driver
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands
import StrataTest.Languages.Core.LeanVCGen.Helpers

/-! # The Lean modes on call-free CFG procedures

Each test parses and type-checks a Core program with CFG bodies, runs the driver over the current
environment, and prints one line per assertion, as in `CompTest`. The programs are those of
`Examples/CFGSimple.core.st`, whose cut points are checked first (`cutsOf`):

- `Max`, an acyclic CFG, whose postconditions are valid;
- `CountUp`, a loop through the block `loop`, without an invariant: the block `loop` is a cut
  point with the invariant `True`, so the postcondition `y == n` is not provable and is unknown
  (under a heartbeat limit of 50000 thousands, so that the closers fail rather than time out);
- `CountUp` with `assert [inv]: int.le(y, n)` at the head of `loop`: that assertion is the cut
  point's invariant, checked on entry along both incoming paths, and the postcondition is valid;
  `certs` lists the axioms of its certificates;
- `CountUp` with the annotation `@[loopInvariant = (int.le(y, n))]` on `loop`, as the example
  writes it: the driver makes the invariant an `assert` at the head of `loop`, which is then the
  cut point's invariant, reported under the labels of the entry and maintenance checks the SMT
  pipelines make of it; every goal is valid.

`Max` and `CountUp` with its invariant, as an assertion and as an annotation, are also verified in
the `lean-step` mode, where the cut
points annotate the machine's iteration.
-/

namespace Core.Monadic.LeanVCGen.CFGTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- `Max(x, y) returns (m)`, an acyclic CFG computing the maximum. -/
def maxPgm : StrataDDM.Program :=
#strata
program Core;
procedure Max(x : int, y : int, out m : int)
spec {
  ensures (int.ge(m, x));
  ensures (int.ge(m, y));
  ensures (m == x || m == y);
}
cfg entry {
  entry: {
    branch (int.ge(x, y)) goto then_branch else goto else_branch;
  }
  then_branch: {
    m := x;
    goto done;
  }
  else_branch: {
    m := y;
    goto done;
  }
  done: {
    return;
  }
};
#end

/-- `maxPgm`, type-checked. -/
def max : Core.Program := tc maxPgm

/-- `CountUp(n) returns (y)`, a CFG loop through the block `loop`, without an invariant. -/
def countUpPgm : StrataDDM.Program :=
#strata
program Core;
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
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

/-- `countUpPgm`, type-checked. -/
def countUp : Core.Program := tc countUpPgm

/-- `CountUp` with the assertion `y ≤ n` at the head of the block `loop`. -/
def countUpInvPgm : StrataDDM.Program :=
#strata
program Core;
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  loop: {
    assert [inv]: int.le(y, n);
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

/-- `countUpInvPgm`, type-checked. -/
def countUpInv : Core.Program := tc countUpInvPgm

/-- `CountUp` as `Examples/CFGSimple.core.st` writes it: the block `loop` carries the invariant
`y ≤ n` as the annotation `@[loopInvariant = (int.le(y, n))]`. -/
def countUpAnnotPgm : StrataDDM.Program :=
#strata
program Core;
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  @[loopInvariant = (int.le(y, n))]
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

/-- `countUpAnnotPgm`, type-checked. -/
def countUpAnnot : Core.Program := tc countUpAnnotPgm

/-- The cut points of the body of procedure `q` of `p`. -/
def cutsOf (p : Core.Program) (q : String) : List String :=
  match (p.findProcByString? q).map (·.body) with
  | some (Imperative.Body.cfg g _) => Imperative.Monadic.cutPoints g
  | _ => []

#guard cutsOf max "Max" = []
#guard cutsOf countUp "CountUp" = ["loop"]

/--
info: Max_ensures_0: valid
Max_ensures_1: valid
Max_ensures_2: valid
-/
#guard_msgs in
#eval verdicts max

/-- A nondeterministic jump to two blocks that set `r` to `1` and `2`, as in `SymExecCFGTest`
    (`pickPgm`): `pick_pos` is valid and `pick_one` is not provable, as `--vcgen symexec` finds. -/
def pickPgm : StrataDDM.Program :=
#strata
program Core;
procedure Pick(x : int, out r : int)
spec { ensures [pick_pos]: int.gt(r, 0); ensures [pick_one]: r == 1; }
cfg entry {
  entry: { goto a, b; }
  a: { r := 1; goto done; }
  b: { r := 2; goto done; }
  done: { return; }
};
#end

/--
info: pick_pos: valid
pick_one: unknown (tactic)
-/
#guard_msgs in
#eval verdicts (tc pickPgm) { maxHeartbeats := 50000 }

/--
info: CountUp_ensures_1: unknown (tactic)
-/
#guard_msgs in
#eval verdicts countUp { maxHeartbeats := 50000 }

/--
info: inv: valid
CountUp_ensures_1: valid
-/
#guard_msgs in
#eval verdicts countUpInv

/--
info: inv for CountUp: [propext, Classical.choice, Quot.sound]
CountUp_ensures_1 for CountUp: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#eval certs countUpInv

/-! `CountUp` with the annotation: the driver makes the invariant an `assert` at the head of
`loop` (`withCfgInvariantAsserts`), the cut point's invariant, and reports it under the labels of
the entry and maintenance checks the SMT pipelines make of it (`cfgInvariants`). -/

#guard (cfgInvariants (match (countUpAnnot.findProcByString? "CountUp").map (·.body) with
  | some (Imperative.Body.cfg g _) => g
  | _ => { entry := "", blocks := [] })).map (fun c => (c.header, c.entry, c.maintain)) =
  [("loop", "$__cfgLoopElimAssert_entry_loop_0", ["$__cfgLoopElimAssert_maintain_loop_body_0"])]

/--
info: $__cfgLoopElimAssert_entry_loop_0: valid
$__cfgLoopElimAssert_maintain_loop_body_0: valid
CountUp_ensures_1: valid
-/
#guard_msgs in
#eval verdicts countUpAnnot

/-! The cross-check of the goal enumeration (`unlistedCheckGoals`): with no goals, the annotated
invariant of `CountUp` is a check without a goal, so it gets an undecided goal; with the goals the
driver lists, every check has one. -/

/-- info: [(loop_loopInvariant, the Lean verification modes list no goal for the loop invariant of block loop)] -/
#guard_msgs in
#eval IO.println ((unlistedCheckGoals countUpAnnot ["CountUp"] []).map fun g =>
  (g.label, match g.check with | .unsupported why => why | _ => ""))

#guard (unlistedCheckGoals countUpAnnot ["CountUp"] (reportedGoals countUpAnnot none)).isEmpty
#guard (unlistedCheckGoals countUpInv ["CountUp"] (reportedGoals countUpInv none)).isEmpty

/-! The same programs in the step mode, whose certificates the generator proves on the machine
with the cut points the driver computes. -/

/--
info: Max_ensures_0: valid
Max_ensures_1: valid
Max_ensures_2: valid
-/
#guard_msgs in
#eval verdicts max (mode := .step)

/--
info: inv: valid
CountUp_ensures_1: valid
-/
#guard_msgs in
#eval verdicts countUpInv (mode := .step)

/--
info: $__cfgLoopElimAssert_entry_loop_0: valid
$__cfgLoopElimAssert_maintain_loop_body_0: valid
CountUp_ensures_1: valid
-/
#guard_msgs in
#eval verdicts countUpAnnot (mode := .step)

/-! `cfgHasCycle` visits each block once: on `k` diamonds in sequence, where a search that does not
remember the blocks it finished takes `4 ^ k` steps, it decides 16 diamonds at once, and finds the
cycle a back edge from the last join block closes. -/

/-- `k` diamonds in sequence, from the block `j0`: the block `j i` branches to `t i` and `f i`,
which both go to `j (i + 1)`; the block `j k` goes to `last`, which returns or, when `back` holds,
branches back to `j0`. -/
def diamonds (k : Nat) (back : Bool) : Core.DetCFG :=
  let goto (lt lf : String) : Imperative.BasicBlock String Core.Command Core.Expression :=
    { cmds := [], transfer := .condGoto Imperative.HasBool.tt lt lf .empty }
  { entry := "j0"
    blocks := (List.range k).flatMap (fun i =>
        [(s!"j{i}", goto s!"t{i}" s!"f{i}"), (s!"t{i}", goto s!"j{i+1}" s!"j{i+1}"),
         (s!"f{i}", goto s!"j{i+1}" s!"j{i+1}")]) ++
      [(s!"j{k}", goto "last" "last"),
       ("last", if back then goto "j0" "j0" else { cmds := [], transfer := .finish .empty })] }

#guard !cfgHasCycle (diamonds 16 false)
#guard cfgHasCycle (diamonds 16 true)

end Core.Monadic.LeanVCGen.CFGTest
