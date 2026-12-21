/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.Verifier
import StrataDDM.Integration.Lean.HashCommands

/-! # Source units under selective verification

`MainProc` calls `Helper`, whose precondition `n_positive` it does not establish; the
procedure `Unverified` asserts a label of the same name and is dropped when only `MainProc`
is verified. Call elimination rewrites the failing call-site check to `Helper`'s
precondition `n_positive`, so above it the target's label names an assertion of
`Unverified`.  The unit every level lifts at is still `MainProc`'s: the procedure
threaded from the obligation is kept, at the filter too, in both vcgen modes; and the
outcome `verify` reconstructs has its claim at the top of `MainProc` in the program type
checking returns, where the chain ends, whose body is `MainProc`'s up to type annotations. -/

meta section

open StrataDDM (Program)

namespace Strata.SelectiveSourceUnitTest

/-- `Helper`, `Unverified` and `MainProc` as described in the module header. -/
def pgm : Program :=
#strata
program Core;

procedure Helper(n : int, out result : int)
spec {
  requires [n_positive]: int.gt(n, 0);
  ensures [result_correct]: (result == int.mul(n, 2));
}
{
  result := int.add(n, n);
};

procedure Unverified(k : int)
{
  assert [n_positive]: int.gt(k, 0);
};

procedure MainProc(x : int, out output : int)
spec {
  requires [x_nonneg]: int.ge(x, 0);
}
{
  call Helper(x, out output);
};
#end

/-- The Core program of `pgm`. -/
private def corePgm : Core.Program :=
  (TransM.run Inhabited.default (translateProgram pgm)).fst

/-- For each obligation, whether every level's unit is `MainProc`'s unit, as the
    lift computes it, up to the type annotations the type checker adds. -/
private def levelUnits (vcgen : Core.VCGenMode) : IO Unit := do
  let options := { Core.VerifyOptions.quiet with proceduresToVerify := some ["MainProc"], vcgen }
  let phases ← match Core.coreValidatedPipeline (options := options) with
    | .ok vp => pure vp.phases
    | .error e => throw (IO.userError e)
  let (pk, _, links) ← EIO.toIO (fun _ => IO.Error.userError "transform failed")
    (Core.runTransformsWithBackLinks corePgm phases
      (initState := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }))
  -- The links under the default budget: this test reads their units only.
  let links := links ⟨Core.defaultLiftWorkBudget⟩
  match Core.ObligationExtraction.extractLinkedObligations pk with
  | .error _ => IO.println "extraction failed"
  | .ok arr =>
    for (obl, link) in arr.toList do
      let n := some link.procName
      let tgt : Core.Target := .assert { label := obl.label, md := obl.metadata }
      let units := (Core.runtimeUnits tgt n links).take 7
      let erased := Core.Statements.eraseTypes (units.headD [])
      IO.println s!"{obl.label}: filter level at MainProc: \
        {decide (units.head? = some (corePgm.unitBodyOf "MainProc"))},\n  \
        levels before call elimination agree up to type annotations: \
        {units.take 3 |>.all (Core.Statements.eraseTypes · == erased)}"

/--
info: $__callElimAssert_n_positive_2: filter level at MainProc: true,
  levels before call elimination agree up to type annotations: true
-/
#guard_msgs in
#eval levelUnits .symbolic

/--
info: $__callElimAssert_n_positive_2: filter level at MainProc: true,
  levels before call elimination agree up to type annotations: true
-/
#guard_msgs in
#eval levelUnits .wp

/-- Whether the claim `verify` reconstructs starts at the top of `MainProc`, up to the type
    annotations the type checker adds, in the program whose statements a lifting run tags
    (`Core.Program.tagStatements`). -/
private def claimAt (vcgen : Core.VCGenMode) : IO Unit := do
  let options := { Core.VerifyOptions.quiet with
    proceduresToVerify := some ["MainProc"], celMode := .gating, vcgen }
  let rs ← Core.verify pgm (options := options)
  for r in rs do
    match r.reconstruction with
    | .reconstructed o =>
      let atMain := match o.chain.head? with
        | some h => match h.cfg with
          | .stmts s _ => Core.Statements.eraseTypes s ==
              Core.Statements.eraseTypes (corePgm.tagStatements.unitBodyOf "MainProc")
          | _ => false
        | none => false
      IO.println s!"{r.obligation.label}: claim {o.claim.isSome}, at MainProc {atMain}"
    | .reconstructedCFG _ => IO.println s!"{r.obligation.label}: CFG outcome"
    | .pending _ => IO.println s!"{r.obligation.label}: pending"

/-- info: $__callElimAssert_n_positive_2: claim true, at MainProc true -/
#guard_msgs in
#eval claimAt .symbolic

/-- info: $__callElimAssert_n_positive_2: claim true, at MainProc true -/
#guard_msgs in
#eval claimAt .wp

end Strata.SelectiveSourceUnitTest

end -- meta section
