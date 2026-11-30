/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import StrataDDM.Util.Format
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.ProgramType
meta import Strata.Languages.Core.Verifier
meta import Strata.Transform.CoreTransform
meta import Strata.Transform.ProcedureInlining
meta import StrataTest.Transform.CallFixtures
meta import StrataTest.Languages.Core.Tests.TestUtil

meta section

open Core
open Core.Transform
open Strata
open Core.TestUtil (translateWithMetaData)

/-! # Inlining a callee with a CFG body into a CFG body

The blocks of the callee are copied between the commands before the call and a block that holds
those after it, with every variable and label renamed apart; the callee's `finish` becomes a jump
to that block, and its declarations and its parameters are hoisted to a new entry block, so a
call inside a loop of the caller declares nothing in the loop. -/

private def cfgInlinePgm :=
#strata
program Core;
procedure Abs(x : int, out r : int)
cfg entry {
  entry: { branch (int.ge(x, 0)) goto pos else goto neg; }
  pos: { r := x; goto done; }
  neg: { r := int.sub(0, x); goto done; }
  done: { return; }
};
procedure Twice(x : int, out r : int)
cfg entry {
  entry: { var t : int; call Abs(x, out t); call Abs(t, out r); return; }
};
procedure Straight()
cfg entry {
  entry: {
    var a : int; var b : int;
    call Twice(int.sub(0, 3), out a); call Abs(int.sub(0, 4), out b);
    assert [a_is_3]: a == 3;
    assert [b_is_4]: b == 4;
    assert [a_is_4]: a == 4;
    return; }
};
procedure InLoop()
cfg entry {
  entry: { var i : int; var t : int; i := 0; goto head; }
  head: { branch (int.lt(i, 3)) goto body else goto done; }
  body: { call Abs(i, out t); assert [nonneg]: int.ge(t, 0); i := int.add(i, 1); goto head; }
  done: { return; }
};
procedure Ret(x : int, out r : int)
cfg entry {
  entry: { r := x; goto $return; }
  $return: { return; }
};
procedure CallRet()
cfg entry {
  entry: { var a : int; call Ret(5, out a); assert [ret5]: a == 5; return; }
};
procedure Leaf(x : int, out y : int)
spec {
  ensures [lp]: int.gt(y, x);
} opaque cfg entry {
  entry: { y := int.add(x, 1); assert [leaf_internal]: int.ge(x, 100); return; }
};
procedure UseLeaf(n : int)
cfg entry {
  entry: {
    var r : int;
    call Leaf(n, out r);
    assert [r_gt]: int.gt(r, n);
    assert [r_exact]: r == int.add(n, 1);
    return; }
};
procedure LeafInLoop()
cfg entry {
  entry: { var i : int; var t : int; i := 0; goto head; }
  head: { branch (int.lt(i, 3)) goto body else goto done; }
  body: { call Leaf(i, out t); assert [leaf_gt]: int.gt(t, i); i := int.add(i, 1); goto head; }
  done: { return; }
};
#end

/-- The results of verifying `t` after inlining every call, one line per check: its label and
    whether it was proved. -/
private def inlinedChecks (t : StrataDDM.SourcedProgram) : IO (List String) := do
  let pgm := translateWithMetaData t
  let opts : Core.VerifyOptions :=
    { Core.VerifyOptions.quiet with vcgen := .symexec .always }
  let tc ← match Strata.Core.typeCheck opts pgm with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"type check: {e}")
  let phase := procedureInliningPipelinePhase
    { doInline := fun _ _ _ => true, maxIters := some 10 }
  let inlined ← match Core.Transform.run tc (fun prog => do
      let (_, prog') ← phase.transform prog; return prog') with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"inlining: {e}")
  let rs ← EIO.toIO (fun s => IO.userError (toString s))
    (Core.verifyProgram inlined
      { opts with proceduresToVerify := some ["Straight", "InLoop", "CallRet", "UseLeaf", "LeafInLoop"] })
  return (rs.toList.map fun r =>
    s!"{r.obligation.label}: {if r.isSuccess then "proved" else "not proved"}")

/-! `Twice(-3)` is 3 and `Abs(-4)` is 4, so the false `a_is_4` is the only check not proved, and
the call in the loop of `InLoop` verifies, which it could not if the copy declared its variables
in the loop. A callee block labelled `$return` does not clash with the block that continues after
the call (`ret5`). An opaque callee is known by its contract alone: `r_gt` follows from it,
`r_exact` does not, and the assertion in its body is not a check of the caller; called in a loop, its contract declares
nothing in the loop (`leaf_gt`). -/

#guard_msgs (drop info) in
#eval do
  let r ← inlinedChecks cfgInlinePgm
  unless r == ["a_is_3: proved", "b_is_4: proved", "a_is_4: not proved", "nonneg: proved",
      "ret5: proved", "r_gt: proved", "r_exact: not proved", "leaf_gt: proved"] do
    throw (IO.userError s!"unexpected results {r}")
