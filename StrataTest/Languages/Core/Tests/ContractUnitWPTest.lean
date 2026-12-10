/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier
import StrataTest.Util.TimeBound
import StrataTest.Languages.Core.Tests.CounterexampleTestUtils

/-! # Contract-wrapped units, end to end

The unit a counterexample is replayed on for a procedure is its contract-wrapped body
(`WPObl.procPassive`), which asserts the postconditions, so in `--vcgen wp` a failing
postcondition's counterexample is claimed at the source procedure. In the default mode
the counterexample is lifted through symbolic evaluation by replaying the procedure from
the obligation program's store read back onto the procedure's names
(`symEvalSeedStore`); here that replay confirms the failure, so the counterexample is also
claimed at the source procedure. -/

namespace Strata.ContractUnitWPTest

/-- A procedure whose postcondition `r_gt` fails. -/
def postFailPgm :=
#strata
program Core;

procedure P(x : int, out r : int)
spec {
  requires [x_pos]: (int.gt(x, 0));
  ensures [r_gt]: (int.gt(r, x));
}
{
  r := x;
};

#end

/-- Print each obligation of `rs` with whether it is proved and whether its reconstructed
    outcome has a claim. -/
private def printResults (rs : Core.VCResults) : IO Unit :=
  for r in rs do
    let claim := match r.reconstruction with
      | .reconstructed o => if o.claim.isSome then "top-level claim" else "no claim"
      | .reconstructedCFG _ => "CFG outcome"
      | .pending _ => "pending"
    IO.println s!"{r.obligation.label}: {if r.isSuccess then "proved" else "not proved"}, {claim}"

/-- Verify `pgm` with `opts` and print its results with `printResults`. -/
private def report (pgm : StrataDDM.Program) (opts : Core.VerifyOptions) : IO Unit := do
  printResults (← Core.verify pgm
    (options := Core.CexTestUtils.recordingReconstruction opts))

/-- info: r_gt: not proved, top-level claim -/
#guard_msgs in
#eval report postFailPgm { Core.VerifyOptions.quiet with vcgen := .wp }

/-- info: r_gt: not proved, top-level claim -/
#guard_msgs in
#eval report postFailPgm { Core.VerifyOptions.quiet with vcgen := .symbolic }

/-! Two procedures holding an assertion with the same label: the lift is at the procedure
the obligation comes from (`B`, whose assertion fails), not at the first procedure holding
the label (`A`, whose assertion holds). -/

/-- Two procedures with an assertion labelled `L`: it holds in `A` and fails in `B`. -/
def dupLabelPgm :=
#strata
program Core;

procedure A(x : int)
{
  assert [L]: (int.ge(x, x));
};

procedure B(x : int)
{
  assert [L]: (int.gt(x, x));
};

#end

/--
info: L: proved, no claim
L: not proved, top-level claim
-/
#guard_msgs in
#eval report dupLabelPgm { Core.VerifyOptions.quiet with vcgen := .wp }

/-! In the default mode the obligation program merges every procedure into one named
after the first, so the lift finds the obligation's procedure as the one whose unit holds
the obligation's label and metadata: `B`, where the replay confirms the failure. -/

/--
info: L: proved, no claim
L: not proved, top-level claim
-/
#guard_msgs in
#eval report dupLabelPgm { Core.VerifyOptions.quiet with vcgen := .symbolic }

/-! A failing assertion that reads 24 inputs: with `--vcgen wp` its counterexample is
lifted within 10 s. -/

/-- A procedure whose assertion `wide` reads the sum of its 24 inputs and fails. -/
def widePgm :=
#strata
program Core;

procedure W(
    y0 : int, y1 : int, y2 : int, y3 : int, y4 : int, y5 : int, y6 : int, y7 : int,
    y8 : int, y9 : int, y10 : int, y11 : int, y12 : int, y13 : int, y14 : int, y15 : int,
    y16 : int, y17 : int, y18 : int, y19 : int, y20 : int, y21 : int, y22 : int, y23 : int)
{
  var s : int := y0;
  s := int.add(s, y1);
  s := int.add(s, y2);
  s := int.add(s, y3);
  s := int.add(s, y4);
  s := int.add(s, y5);
  s := int.add(s, y6);
  s := int.add(s, y7);
  s := int.add(s, y8);
  s := int.add(s, y9);
  s := int.add(s, y10);
  s := int.add(s, y11);
  s := int.add(s, y12);
  s := int.add(s, y13);
  s := int.add(s, y14);
  s := int.add(s, y15);
  s := int.add(s, y16);
  s := int.add(s, y17);
  s := int.add(s, y18);
  s := int.add(s, y19);
  s := int.add(s, y20);
  s := int.add(s, y21);
  s := int.add(s, y22);
  s := int.add(s, y23);
  assert [wide]: (int.lt(s, 0));
};

#end

/-- info: wide: not proved, top-level claim -/
#guard_msgs in
#eval do
  match ← StrataTest.TimeBound.withinMsIO 10000
      (Core.verify widePgm
        (options := { Core.VerifyOptions.quiet with
          vcgen := .wp, outputSarif := true, celMode := .advisory })) with
  | some rs => printResults rs
  | none => IO.println "not finished within 10 s"

end Strata.ContractUnitWPTest
