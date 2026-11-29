/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Which phases replay a counterexample of a program without calls or loops

On a program without calls or loops, a failing assertion is replayed twice: once by the
VC-generation tail at the input of its first phase (`vcTailBuild` with replay: symbolic
evaluation under `--vcgen symbolic`, the WP phase under `--vcgen wp`), and once by the segment
from `genOpaqueTypeParams` to `simplify` at the input of `genOpaqueTypeParams`
(`segmentTopCexLink`).  The phases of the tail after its first, and `monomorphizeFunctions` and
`simplify`, carry the head up without replaying (`topSliceBackLink`).  Every other phase
translates the claim (`ExactCert`), call elimination and loop elimination included: on a unit
without a call (resp. a loop) their link is the replay-free unchanged-unit link
(`plainOrSlicedLink`).

The lift's per-phase record (`VCResult.liftPhaseLogLines`, one line per phase in lift order:
the slices and the claim's fuel it received and produced) shows that shape: the obligation's
claim enters the tail at the fuel of the level-`(b)` validation, a phase that carries the head
up produces one unconfirmed slice and no claim, a phase that replays produces the claim at the
replay's fuel `replayFuelGuess` (10000), and every other phase hands the claim on unchanged.
A phase that replayed instead of translating would produce the same fuel, so the record pins
the shape, and the number of interpreter runs (two per replay, the default-filling run and the
strict run of one `replayCandidate`) follows from it only together with the links'
definitions.
-/

meta section
open StrataDDM (Program)

namespace Strata.CounterexampleReplayFreeTest
open _root_.Core (CELMode VerifyOptions VCGenMode)

/-- No call, no loop: `bad` fails for `x = 4`. -/
def plain : Program :=
#strata
program Core;
procedure p(x : int)
spec { requires [pos]: int.le(0, x); }
{
  var y : int;
  y := int.add(x, 1);
  assert [bad]: y != 5;
};
#end

/-- `bad`'s gating verdict under `vcgen` and the lift's per-phase record, with `none` for no
    claim. -/
def report (vcgen : VCGenMode) : IO Unit := do
  let options := { VerifyOptions.quiet with vcgen, solver := "z3", celMode := some .gating }
  let rs ← Core.verify plain (options := options)
  let names := ((_root_.Core.corePipelinePhases options).map (·.phase.name)).reverse
  for r in rs.toList do
    if r.obligation.label == "bad" then
      IO.println s!"{r.formatOutcome}"
      for l in r.liftPhaseLogLines names do
        IO.println (l.replace "/-" "/none")

/-- info: ❌ fail
separateVarNames: in 0/20009 out 0/20009
lambdaLift: in 0/20009 out 1/none
commonSubexprElim: in 1/none out 1/none
betaReduce: in 1/none out 1/none
symbolicEval: in 1/none out 0/10000
nondetElim: in 0/10000 out 0/10000
simplify: in 0/10000 out 1/none
monomorphizeFunctions: in 1/none out 1/none
genOpaqueTypeParams: in 1/none out 0/10000
loopElim: in 0/10000 out 0/10000
insertLoopInvariantAsserts: in 0/10000 out 0/10000
seqTotalize: in 0/10000 out 0/10000
precondElim: in 0/10000 out 0/10000
termCheck: in 0/10000 out 0/10000
callElim: in 0/10000 out 0/10000
assertNoCFGBodies: in 0/10000 out 0/10000
typeCheck: in 0/10000 out 0/10000
-/
#guard_msgs in
#eval report .symbolic

/-- info: ❌ fail
separateVarNames: in 0/20009 out 0/20009
lambdaLift: in 0/20009 out 1/none
contextualRewrite: in 1/none out 1/none
betaReduce: in 1/none out 1/none
wpLoop: in 1/none out 1/none
ssa: in 1/none out 1/none
wp: in 1/none out 0/10000
declObligations: in 0/10000 out 0/10000
nondetElim: in 0/10000 out 0/10000
simplify: in 0/10000 out 1/none
monomorphizeFunctions: in 1/none out 1/none
genOpaqueTypeParams: in 1/none out 0/10000
loopElim: in 0/10000 out 0/10000
insertLoopInvariantAsserts: in 0/10000 out 0/10000
seqTotalize: in 0/10000 out 0/10000
precondElim: in 0/10000 out 0/10000
termCheck: in 0/10000 out 0/10000
callElim: in 0/10000 out 0/10000
assertNoCFGBodies: in 0/10000 out 0/10000
typeCheck: in 0/10000 out 0/10000
-/
#guard_msgs in
#eval report .wp

end Strata.CounterexampleReplayFreeTest

end
