/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.MetaVerifier
meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # The split of the phases after type checking

The verifier runs the phases up to type checking without back-link carriers, so the lift's chain
ends at the program type checking returns (`splitAfterTypeCheck`). The split applies when type
checking leads, or comes second after `hoistNondetChoices`. Any other phase list is linked
whole, so every phase keeps its back-link and a counterexample is confirmed on the program the
list starts from. -/

meta section

namespace Strata.SplitAfterTypeCheckTest

/-- The names of the phases before and after the split of the default order under `o`. -/
private def splitNames (o : _root_.Core.VerifyOptions) : List String × List String :=
  let (a, b) := _root_.Core.splitAfterTypeCheck (_root_.Core.corePipelinePhases o)
  (a.map (·.phase.name), b.map (·.phase.name))

/-- Every vcgen, with and without the path explorer and a procedure subset. -/
private def optionsUnderTest : List _root_.Core.VerifyOptions :=
  let base := _root_.Core.VerifyOptions.quiet
  [{ base with vcgen := .symbolic }, { base with vcgen := .wp }, { base with vcgen := .usp },
   { base with vcgen := .uwp }, { base with vcgen := .symexec .default },
   { base with vcgen := .symexec .never },
   { base with vcgen := .symbolic, proceduresToVerify := some ["P"] },
   { base with vcgen := .wp, proceduresToVerify := some ["P"] },
   { base with vcgen := .symexec .default, proceduresToVerify := some ["P"] }]

-- The default order splits after type checking, which comes first, or second after
-- `hoistNondetChoices` (`--vcgen symexec`, `usp`, `uwp`).
#guard (splitNames { _root_.Core.VerifyOptions.quiet with vcgen := .symbolic }).1 ==
  ["typeCheck"]
#guard (splitNames { _root_.Core.VerifyOptions.quiet with vcgen := .wp }).1 == ["typeCheck"]
#guard (splitNames { _root_.Core.VerifyOptions.quiet with vcgen := .symexec .default }).1 ==
  ["hoistNondetChoices", "typeCheck"]
#guard (splitNames { _root_.Core.VerifyOptions.quiet with vcgen := .usp }).1 ==
  ["hoistNondetChoices", "typeCheck"]
#guard (splitNames { _root_.Core.VerifyOptions.quiet with vcgen := .uwp }).1 ==
  ["hoistNondetChoices", "typeCheck"]
-- The split gives the linked phases the soundness theorems are stated over
-- (`splitAfterTypeCheck_corePipelinePhases`), here by name for each of `optionsUnderTest`.
#guard optionsUnderTest.all fun o =>
  splitNames o == ((_root_.Core.coreTypeCheckPhases o).map (·.phase.name),
    (_root_.Core.coreLinkedPhases o).map (·.phase.name))
-- `hoistNondetChoices` not followed by type checking: linked whole.
#guard (_root_.Core.splitAfterTypeCheck
    (_root_.Core.hoistNondetChoicesPipelinePhase :: Core.passSeparateVarNames ::
      _root_.Core.corePipelinePhases)).1.isEmpty
-- A transform before type checking: linked whole.
#guard (_root_.Core.splitAfterTypeCheck
    (Core.passSeparateVarNames :: _root_.Core.corePipelinePhases)).1.isEmpty
#guard (_root_.Core.splitAfterTypeCheck
    (Core.passSeparateVarNames :: _root_.Core.corePipelinePhases)).2.length ==
  _root_.Core.corePipelinePhases.length + 1

/-- A failing assertion after a call. -/
private def failing :=
#strata
program Core;
procedure Q(x : int, out y : int)
spec { ensures [qy]: y == x; }
{
  y := x;
};
procedure P(a : int)
{
  var b : int;
  assume [neg]: int.lt(a, 0);
  call Q(a, out b);
  assert [pos]: int.gt(b, 0);
};
#end

/-- The verdicts of `failing` under `--cel-mode gating` with `separateVarNames` run before type
    checking (a custom phase order), under each vcgen. Here the list is linked whole, so the
    lift's chain passes `separateVarNames` and type checking by their back-links and ends at the
    source program, whose replay fails `pos`: `pos` is `❌ fail`, confirmed on the source
    program. -/
private def customOrder : IO Unit := do
  let some pipeline := (_root_.Core.ValidatedPipeline.ofList
      (Core.passSeparateVarNames :: _root_.Core.corePipelinePhases)).toOption
    | throw (IO.userError "pipeline rejected")
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify failing (pipeline := some pipeline)
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := .gating })
    let got := rs.toList.map fun (r : Core.VCResult) => s!"{r.obligation.label} {r.formatOutcome}"
    unless got == ["qy ✅ pass", "pos ❌ fail"] do
      throw (IO.userError s!"{repr v}: {got}")

-- The verifier's progress output is dropped; `customOrder` throws on any other verdict.
#guard_msgs (drop info) in
#eval customOrder

end Strata.SplitAfterTypeCheckTest

end
