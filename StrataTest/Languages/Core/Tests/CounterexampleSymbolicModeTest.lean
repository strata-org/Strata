/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples confirmed under `--vcgen symbolic` and `--vcgen symexec`

Under `celMode := .gating` a counterexample is confirmed (`❌ fail`) only when
replaying it fails the assertion it was found for; otherwise the result is
`❓ unknown`. Each case here is a real failure. `--vcgen symbolic` confirms the
first as `--vcgen wp` does; the cases under "Choices beside the path to the failure" it leaves
`❓ unknown`, and `--vcgen wp` confirms them. `--vcgen symexec` confirms every case, with paths
kept apart and merged ("Gating under symbolic execution"), and is compared with `--vcgen wp` on a
false lemma, a call site's precondition, a CFG body's failure (unconfirmed: a CFG body has no
unit to lift to) and a procedure check labelled like a lemma ("The kinds of target").
-/

meta section

namespace Strata.CounterexampleSymbolicModeTest

/-! ## Failure behind a nondeterministic choice

`chosen`'s local `c` is uninitialised, so `chosenBad` (`!c`) fails when `c` is
chosen `true`; the replay must make that choice to confirm the failure.
-/

/-- A failure reached only when the unconstrained local `c` is true. -/
private def nondetChoice :=
#strata
program Core;
procedure chosen()
{
  var c : bool;
  assert [chosenBad]: !c;
};
#end

/--
info:
Obligation: chosenBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify nondetChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: the same verdict under `--vcgen wp`.
/--
info:
Obligation: chosenBad
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify nondetChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Choices beside the path to the failure

Each failure is reached through a nondeterministic choice, with another choice in a
branch the run does not take or in a loop body.
-/

/-- `b` is false, so the `then` branch and its `havoc x` are not run; `afterBranch` fails
    when the later `c` is chosen `true`. -/
private def untakenBranchChoice :=
#strata
program Core;
procedure untakenBranch(b : bool)
spec { requires [notB]: !b; }
{
  var x : int := 0;
  if (b) { havoc x; }
  var c : bool;
  assert [afterBranch]: !c;
};
#end

-- Symbolic mode does not lift this counterexample; `--vcgen wp` does.
/--
info:
Obligation: afterBranch
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify untakenBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: `--vcgen wp` confirms the failure.
/--
info:
Obligation: afterBranch
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify untakenBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-- `b` is false, so the run takes the `else` branch, whose choice `y` makes `inElse` fail
    when `true`; the `then` branch's choice `x` is not made. -/
private def elseBranchChoice :=
#strata
program Core;
procedure elseBranch(b : bool)
spec { requires [notB]: !b; }
{
  if (b) { var x : int; } else { var y : bool; assert [inElse]: !y; }
};
#end

-- Symbolic mode does not lift this counterexample; `--vcgen wp` does.
/--
info:
Obligation: inElse
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify elseBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: `--vcgen wp` confirms the failure.
/--
info:
Obligation: inElse
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify elseBranchChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-- A loop body with an untaken `havoc x` before its choice `c`; `inLoop` fails when `c` is
    chosen `true`. -/
private def loopBodyChoice :=
#strata
program Core;
procedure loopBody(b : bool)
spec { requires [notB]: !b; }
{
  var i : int := 0;
  while (int.lt(i, 1))
    invariant int.le(0, i)
  {
    var x : int := 0;
    if (b) { havoc x; }
    var c : bool;
    assert [inLoop]: !c;
    i := int.add(i, 1);
  }
};
#end

-- Symbolic mode does not lift this counterexample; `--vcgen wp` does.
/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: inLoop
Property: assert
Result: ❓ unknown

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify loopBodyChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

-- Control: `--vcgen wp` confirms the failure.
/--
info:
Obligation: insertLoopInvAssert_entry_invariant_loop_0_0
Property: assert
Result: ✅ pass

Obligation: inLoop
Property: assert
Result: ❌ fail

Obligation: insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify loopBodyChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-- Two `havoc`s of output parameters; `a2` fails when `y` is chosen `2`. The obligation
    names only `y`'s choice, so the replay chooses the default value of `x`'s type for it. -/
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
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Procedures sharing a parameter name

Symbolic evaluation numbers the fresh names of a variable across the whole program: a lemma's
universal binder `x` takes `x@1`, then `P0`'s output `x` and its choice take `x@2` and
`x@3`, `P1`'s `x@4` and `x@5`. The replay of each procedure reads its own names. -/

/-- Each procedure's `havoc x` must be chosen equal to its input `i`, which is `5`, to fail
    its assertion. -/
private def sharedOutputName :=
#strata
program Core;
lemma [sq]: forall x : int :: int.ge(int.mul(x, x), 0);
procedure P0(i : int, out x : int)
spec { requires [r0]: i == 5; }
{
  havoc x;
  assert [a0]: x != i;
};
procedure P1(i : int, out x : int)
spec { requires [r1]: i == 5; }
{
  havoc x;
  assert [a1]: x != i;
};
procedure P2(i : int, out x : int)
spec { requires [r2]: i == 5; }
{
  havoc x;
  assert [a2]: x != i;
};
#end

/--
info:
Obligation: sq
Property: assert
Result: ✅ pass

Obligation: a0
Property: assert
Result: ❌ fail

Obligation: a1
Property: assert
Result: ❌ fail

Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify sharedOutputName
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/-! ## `old` of an in-out parameter

`P`'s assertion reads `old g`, the entry value of the in-out parameter `g`; the replay's entry
store binds `old g` to `g`'s entry value (`Core.symEvalWithOlds`), so both vcgens confirm the
failure. -/

/-- A failure reading `old g` of the in-out parameter `g`. -/
private def oldInout :=
#strata
program Core;
procedure P(inout g : int, out x : int)
{
  x := 0;
  g := int.add(g, 1);
  assert [a2]: g == int.add(old g, 0);
};
#end

/--
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify oldInout
  (options := { Core.VerifyOptions.quiet with vcgen := .symbolic, celMode := some .gating })

/--
info:
Obligation: a2
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify oldInout
  (options := { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating })

/-! ## Gating under symbolic execution

Symbolic execution (`--vcgen symexec`, `VCGenMode.symexec`) lifts a counterexample through its
back-link (`symExecCexLink`): the model gives the source procedure's parameters and the
choices of the explorer's path to the check, and the replay confirms it. Every failure of this
file is confirmed, with paths kept apart and merged. -/

/-- The outcome of each result of `pgm` under `--vcgen symexec` with merge mode `mode` and
    `celMode := .gating`. -/
private def symexecGating (pgm : StrataDDM.Program) (mode : Core.MergeMode) : IO Unit := do
  let rs ← Core.verify pgm
    (options := { Core.VerifyOptions.quiet with vcgen := .symexec mode, celMode := some .gating })
  for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/--
info: nondetChoice Core.MergeMode.never:
chosenBad: ❌ fail
nondetChoice Core.MergeMode.always:
chosenBad: ❌ fail
untakenBranchChoice Core.MergeMode.never:
afterBranch: ❌ fail (fail on 1 path, pass on 1 path)
untakenBranchChoice Core.MergeMode.always:
afterBranch: ❌ fail
elseBranchChoice Core.MergeMode.never:
inElse: ❌ fail
elseBranchChoice Core.MergeMode.always:
inElse: ❌ fail
loopBodyChoice Core.MergeMode.never:
insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass
inLoop: ❌ fail (fail on 1 path, pass on 1 path)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ✅ pass
loopBodyChoice Core.MergeMode.always:
insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass
inLoop: ❌ fail
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ✅ pass
unboundChoice Core.MergeMode.never:
a2: ❌ fail
unboundChoice Core.MergeMode.always:
a2: ❌ fail
sharedOutputName Core.MergeMode.never:
sq: ✅ pass
a0: ❌ fail
a1: ❌ fail
a2: ❌ fail
sharedOutputName Core.MergeMode.always:
sq: ✅ pass
a0: ❌ fail
a1: ❌ fail
a2: ❌ fail
oldInout Core.MergeMode.never:
a2: ❌ fail
oldInout Core.MergeMode.always:
a2: ❌ fail
-/
#guard_msgs in
#eval do
  for (n, p) in [("nondetChoice", nondetChoice), ("untakenBranchChoice", untakenBranchChoice),
      ("elseBranchChoice", elseBranchChoice), ("loopBodyChoice", loopBodyChoice),
      ("unboundChoice", unboundChoice), ("sharedOutputName", sharedOutputName),
      ("oldInout", oldInout)] do
    for m in [Core.MergeMode.never, .always] do
      IO.println s!"{n} {repr m}:"
      symexecGating p m

/-- Merged, the second `if`'s guard reads the value merged at the first join, a defined symbol
    the solver is not asked for; the seed computes it from its definition (`withDefValues`). -/
private def guardOnJoin :=
#strata
program Core;
procedure P(x : int, out r : int) {
  if (int.gt(x, 0)) { r := 1; } else { r := 2; }
  if (int.gt(r, 1)) { havoc r; } else { havoc r; }
  assert [a]: int.gt(r, 5);
};
#end

/--
info: a: ❌ fail
a: ❌ fail
-/
#guard_msgs in
#eval do
  for m in [Core.MergeMode.never, .always] do
    symexecGating guardOnJoin m

/-- `fx` fails for `x ≠ 0`, but only through `f`, which has an axiom and no body: replay reads
    `f`'s value from the solver's model of the probed query (`extendProbes`), so gating confirms
    the failure. -/
private def axiomOnlyFunction :=
#strata
program Core;
function f(x : int) : int;
axiom [f0]: f(0) == 1;
procedure P(x : int, out r : int) {
  assert [fx]: f(x) == 1;
};
#end

/--
info: fx: ❌ fail
fx: ❌ fail
-/
#guard_msgs in
#eval do
  for m in [Core.MergeMode.never, .always] do
    symexecGating axiomOnlyFunction m

/-! ### The kinds of target, against `--vcgen wp`

A false lemma, a call site's precondition, a failure in a CFG body, a procedure check labelled
like a false lemma and a false lemma labelled like a CFG body's check or a CFG procedure's
postcondition, under gating with
`--vcgen wp` and with `--vcgen symexec` per path, merged and merging above one path, and with
`--incremental`. A CFG body has no unit to lift a counterexample
to, so its failure is unconfirmed under symexec; `--vcgen wp` refuses a CFG body. -/

private def falseLemma :=
#strata
program Core;
lemma [l_false]: forall x : int :: int.gt(x, 0);
#end

private def callSitePre :=
#strata
program Core;
procedure g(y : int)
spec { requires [gpre]: int.gt(y, 0); }
{ };
procedure f(x : int)
{
  call g(x);
};
#end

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

/-- A procedure check labelled like a false lemma, which fails in loop elimination's
    over-approximation only (`i` is 10 after the loop): its counterexample is not confirmed,
    while the lemma's is: the check is not taken for the lemma's obligation, nor the lemma's
    for the check's. -/
private def lemmaNamedCheck :=
#strata
program Core;
lemma [L]: forall x : int :: int.gt(x, 0);
procedure P(out i : int) {
  i := 0;
  while (int.lt(i, 10)) invariant true { i := int.add(i, 1); }
  assert [L]: i == 10;
};
#end

/-- A false lemma labelled like a CFG body's check. -/
private def lemmaLikeCFGCheck :=
#strata
program Core;
lemma [pos]: forall x : int :: int.gt(x, 0);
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

/-- A false lemma labelled like a CFG procedure's postcondition. -/
private def lemmaLikeCFGPost :=
#strata
program Core;
lemma [Q]: forall x : int :: int.gt(x, 0);
procedure P(x : int, out y : int)
spec { ensures [Q]: int.gt(y, 0); }
cfg entry {
  entry: {
    y := 1;
    return;
  }
};
#end

/-- The outcome of each result of `pgm` under gating with `options`, or the error. -/
private def gatingWith (pgm : StrataDDM.Program) (options : Core.VerifyOptions) : IO Unit := do
  match ← (Core.verify pgm (options := { options with celMode := some .gating })).toBaseIO with
  | .ok rs => for r in rs do IO.println s!"  {r.obligation.label}: {r.formatOutcome}"
  | .error e => IO.println s!"  error: {e}"

/--
info: falseLemma, wp:
  l_false: ❌ fail
falseLemma, symexec per-path:
  l_false: ❌ fail
falseLemma, symexec merged:
  l_false: ❌ fail
falseLemma, symexec merge-above:1:
  l_false: ❌ fail
falseLemma, symexec incremental:
  l_false: ❌ fail
callSitePre, wp:
  $__callElimAssert_gpre_1: ❌ fail
callSitePre, symexec per-path:
  $__callElimAssert_gpre_1: ❌ fail
callSitePre, symexec merged:
  $__callElimAssert_gpre_1: ❌ fail
callSitePre, symexec merge-above:1:
  $__callElimAssert_gpre_1: ❌ fail
callSitePre, symexec incremental:
  $__callElimAssert_gpre_1: ❌ fail
cfgFailure, wp:
  error: ❌ Expected every procedure body to be structured, but found procedure P with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
cfgFailure, symexec per-path:
  pos: ❓ unknown (counterexample not confirmed)
cfgFailure, symexec merged:
  pos: ❓ unknown (counterexample not confirmed)
cfgFailure, symexec merge-above:1:
  pos: ❓ unknown (counterexample not confirmed)
cfgFailure, symexec incremental:
  pos: ❓ unknown (counterexample not confirmed)
lemmaNamedCheck, wp:
  L: ❌ fail
  insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ✅ pass
  L: ❓ unknown (counterexample not confirmed)
lemmaNamedCheck, symexec per-path:
  L: ❌ fail
  insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ✅ pass
  L: ❓ unknown (counterexample not confirmed)
lemmaNamedCheck, symexec merged:
  L: ❌ fail
  insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ✅ pass
  L: ❓ unknown (counterexample not confirmed)
lemmaNamedCheck, symexec merge-above:1:
  L: ❌ fail
  insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ✅ pass
  L: ❓ unknown (counterexample not confirmed)
lemmaNamedCheck, symexec incremental:
  L: ❌ fail
  insertLoopInvAssert_entry_invariant_loop_0_0: ✅ pass
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: ✅ pass
  L: ❓ unknown (counterexample not confirmed)
lemmaLikeCFGCheck, wp:
  error: ❌ Expected every procedure body to be structured, but found procedure P with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
lemmaLikeCFGCheck, symexec per-path:
  pos: ❌ fail
  pos: ❓ unknown (counterexample not confirmed)
lemmaLikeCFGCheck, symexec merged:
  pos: ❌ fail
  pos: ❓ unknown (counterexample not confirmed)
lemmaLikeCFGCheck, symexec merge-above:1:
  pos: ❌ fail
  pos: ❓ unknown (counterexample not confirmed)
lemmaLikeCFGCheck, symexec incremental:
  pos: ❌ fail
  pos: ❓ unknown (counterexample not confirmed)
lemmaLikeCFGPost, wp:
  error: ❌ Expected every procedure body to be structured, but found procedure P with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
lemmaLikeCFGPost, symexec per-path:
  Q: ❌ fail
  Q: ✅ pass
lemmaLikeCFGPost, symexec merged:
  Q: ❌ fail
  Q: ✅ pass
lemmaLikeCFGPost, symexec merge-above:1:
  Q: ❌ fail
  Q: ✅ pass
lemmaLikeCFGPost, symexec incremental:
  Q: ❌ fail
  Q: ✅ pass
-/
#guard_msgs in
#eval do
  for (n, p) in [("falseLemma", falseLemma), ("callSitePre", callSitePre),
      ("cfgFailure", cfgFailure), ("lemmaNamedCheck", lemmaNamedCheck),
      ("lemmaLikeCFGCheck", lemmaLikeCFGCheck), ("lemmaLikeCFGPost", lemmaLikeCFGPost)] do
    for (m, o) in [("wp", { Core.VerifyOptions.quiet with vcgen := .wp }),
        ("symexec per-path", { Core.VerifyOptions.quiet with vcgen := .symexec .never }),
        ("symexec merged", { Core.VerifyOptions.quiet with vcgen := .symexec .always }),
        ("symexec merge-above:1",
          { Core.VerifyOptions.quiet with vcgen := .symexec (.pathsAbove 1) }),
        ("symexec incremental",
          { Core.VerifyOptions.quiet with vcgen := .symexec .never, incremental := true })] do
      IO.println s!"{n}, {m}:"
      gatingWith p o

/-- Each result of `unboundChoice` under `--vcgen symexec` and `options`: its verdict and SARIF
    counterexample status, `unlifted` for a result the run does not lift (no reconstruction,
    and no deferred lift) and `none` for a lift that gives no counterexample. -/
private def symexecReport (options : Core.VerifyOptions) : IO Unit := do
  let rs ← Core.verify unboundChoice (options := { options with vcgen := .symexec .never })
  for r in rs do
    let lifted := !(r.reconstruction matches .pending _) || r.deferredLift.isSome
    IO.println s!"{r.obligation.label}: {r.formatOutcome}, SARIF \
      {if lifted then (r.sourceCounterexampleProperties.map Prod.fst).getD "none" else "unlifted"}"

-- Under `.off` the run lifts nothing; under `.advisory` it lifts (deferred, or as it reports with
-- SARIF output), and `a2`'s SARIF counterexample status is `genuine`.
/--
info: a2: ❌ fail, SARIF unlifted
a2: ❌ fail, SARIF genuine
a2: ❌ fail, SARIF genuine
-/
#guard_msgs in
#eval do
  symexecReport { Core.VerifyOptions.quiet with celMode := some .off }
  symexecReport { Core.VerifyOptions.quiet with celMode := some .advisory }
  symexecReport { Core.VerifyOptions.quiet with celMode := some .advisory, outputSarif := true }

/-! ### The seed and the replay

The seed gives the replay the model's values: `nonDefault` fails only away from the type
defaults. A model that describes a passing run (every requested variable 1000, from the discharge
`allThousand`) is not confirmed: the replay passes. Ten sequential joins, merged, are lifted in
time linear in the joins (each defined symbol's value is computed once, `withDefValues`). With
models shown, the checks also name each variable's symbol (`Obl.varsAt`), and the results are
the same. -/

private def nonDefault :=
#strata
program Core;
procedure P(x : int) {
  assert [x0]: x == 0;
};
#end

private def passingModel :=
#strata
program Core;
procedure P(x : int, out r : int) {
  var b : int;
  r := int.add(x, 1);
  assert [a]: int.gt(int.add(b, r), 100);
};
#end

private def tenJoins :=
#strata
program Core;
procedure P(out s : int) {
  var c : int;
  s := 0;
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  havoc c; if (int.gt(c, 0)) { s := int.add(s, 1); } else { s := int.sub(s, 1); }
  assert [big]: int.lt(s, 10);
};
#end

/-- A discharge that refutes every obligation with a model giving every requested variable
    1000. -/
private def allThousand : Core.MkDischargeFn := fun _ _ _ vars _ _ _ _ _ =>
  fun _ _ _ _ _ _ _ =>
    let model := vars.map fun (v, _) => (v, Strata.SMT.Term.prim (.int 1000))
    pure (.ok (.unknown, .sat model, Strata.SMT.EncoderState.init))

/-- The outcome of each result of `pgm` under gating with `options` and the discharge
    `allThousand`, or the error. -/
private def gatingThousand (pgm : StrataDDM.Program) (options : Core.VerifyOptions) :
    IO Unit := do
  match ← (Strata.Core.verifyProgram
      (TransM.run Inhabited.default (translateProgram pgm)).fst
      { options with celMode := some .gating, solver := "not-a-local-solver" }
      (mkDischarge := allThousand)).toBaseIO with
  | .ok rs => for r in rs do IO.println s!"  {r.obligation.label}: {r.formatOutcome}"
  | .error e => IO.println s!"  error: {e}"

/--
info: nonDefault, per-path:
  x0: ❌ fail
passingModel, per-path:
  a: ❓ unknown (counterexample not confirmed)
tenJoins, per-path:
  big: ❌ fail (fail on 1 path, pass on 1023 paths)
nonDefault, merged:
  x0: ❌ fail
passingModel, merged:
  a: ❓ unknown (counterexample not confirmed)
tenJoins, merged:
  big: ❌ fail
nonDefault, merged, models shown:
  x0: ❌ fail
passingModel, merged, models shown:
  a: ❓ unknown (counterexample not confirmed)
tenJoins, merged, models shown:
  big: ❌ fail
-/
#guard_msgs in
#eval do
  for (m, o) in [("per-path", { Core.VerifyOptions.quiet with vcgen := .symexec .never }),
      ("merged", { Core.VerifyOptions.quiet with vcgen := .symexec .always }),
      ("merged, models shown",
        { Core.VerifyOptions.quiet with vcgen := .symexec .always, verbose := .models })] do
    IO.println s!"nonDefault, {m}:"
    gatingWith nonDefault o
    IO.println s!"passingModel, {m}:"
    gatingThousand passingModel o
    IO.println s!"tenJoins, {m}:"
    gatingWith tenJoins o

/-! ### A lemma and a CFG procedure's postcondition with the same label

`lemma [Q]` and two CFG procedures with `ensures [Q]`: the postcondition holds on every run,
but fails once the loop is cut (`cfgLoopElim`, no invariant), so it is `❓ unknown` under gating;
the false lemma is confirmed. A target is a lemma's obligation only when a lemma with its label
and exactly its metadata is declared and one check of the explorer's output has its id
(`Core.symExecLemmaCheck?`). The same holds when the postconditions' metadata collide
(`collidePosts`) and when a postcondition's metadata holds an entry the explorer strips
(`oddPosts`); when the lemma's metadata collides with the postconditions' too, no target is
taken for the lemma (`collideAll`). -/

private def lemmaAndPosts :=
#strata
program Core;
lemma [Q]: forall x : int :: int.gt(x, 0);
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures [Q]: (y == n);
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
procedure CountUp2(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures [Q]: (y == n);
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

/-- `p` with the metadata of every postcondition set to `md`. -/
private def withPostMd (md : Imperative.MetaData _root_.Core.Expression) (p : _root_.Core.Program) :
    _root_.Core.Program :=
  { p with decls := p.decls.map fun d => match d with
    | .proc q pmd =>
      let posts := q.spec.postconditions.toList.map fun (l, c) => (l, { c with md := md })
      .proc { q with spec := { q.spec with postconditions := posts } } pmd
    | d => d }

/-- `p` with the metadata of every lemma set to `md`. -/
private def withLemmaMd (md : Imperative.MetaData _root_.Core.Expression) (p : _root_.Core.Program) :
    _root_.Core.Program :=
  { p with decls := p.decls.map fun d => match d with
    | .lemma l _ => .lemma l md
    | d => d }

/-- Metadata holding an entry that names a variable's model key (`PassiveVCGen.varAtPrefix`),
    which the explorer's input id drops (`symExecInputMd`). -/
private def varAtMd : Imperative.MetaData _root_.Core.Expression :=
  Imperative.MetaData.pushElem #[] (.label s!"{Imperative.PassiveVCGen.varAtPrefix}zz") (.msg "zz")

/-- The outcome of each result of `p` under gating with `options`, or the error. -/
private def gatingProgram (p : _root_.Core.Program) (options : Core.VerifyOptions) : IO Unit := do
  match ← (Strata.Core.verifyProgram p { options with celMode := some .gating }).toBaseIO with
  | .ok rs => for r in rs do IO.println s!"  {r.obligation.label}: {r.formatOutcome}"
  | .error e => IO.println s!"  error: {e}"

/--
info: source, per-path:
  Q: ❌ fail
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
source, merged:
  Q: ❌ fail
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
collidePosts, per-path:
  Q: ❌ fail
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
collidePosts, merged:
  Q: ❌ fail
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
oddPosts, per-path:
  Q: ❌ fail
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
oddPosts, merged:
  Q: ❌ fail
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
collideAll, per-path:
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
collideAll, merged:
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
  Q: ❓ unknown (counterexample not confirmed)
-/
#guard_msgs in
#eval do
  let p := (TransM.run Inhabited.default (translateProgram lemmaAndPosts)).fst
  for (n, q) in [("source", p), ("collidePosts", withPostMd #[] p),
      ("oddPosts", withLemmaMd #[] (withPostMd varAtMd p)),
      ("collideAll", withLemmaMd #[] (withPostMd #[] p))] do
    for (m, o) in [("per-path", { Core.VerifyOptions.quiet with vcgen := .symexec .never }),
        ("merged", { Core.VerifyOptions.quiet with vcgen := .symexec .always })] do
      IO.println s!"{n}, {m}:"
      gatingProgram q o

/-! Passive VC generation (`--vcgen usp`, `--vcgen uwp`) has no proved back-link: gating with it
is refused (`Core.celModeGatingNoBackLinkMessage`), and `.advisory` runs. -/

/--
error: ❌ --cel-mode gating cannot be used with --vcgen usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and passive VC generation has no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic, symexec or wp.
-/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .usp, celMode := some .gating })

/--
error: ❌ --cel-mode gating cannot be used with --vcgen usp or uwp: gating reports a failure only for a counterexample lifted back to the source program, and passive VC generation has no proved counterexample back-link, so every result would be reported unknown. Use --cel-mode advisory or off with these VC generators, or --cel-mode gating with --vcgen symbolic, symexec or wp.
-/
#guard_msgs in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .uwp, celMode := some .gating })

#guard_msgs (drop info) in
#eval Core.verify unboundChoice
  (options := { Core.VerifyOptions.quiet with vcgen := .usp, celMode := some .advisory })

end Strata.CounterexampleSymbolicModeTest

end
