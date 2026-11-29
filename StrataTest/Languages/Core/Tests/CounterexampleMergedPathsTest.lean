/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier
import Strata.Languages.Core.SarifOutput

/-! # The path a merged result reports

Under `--vcgen symbolic` an `exit` keeps two paths to one assertion apart, and their results are
merged (`VCResults.mergeByAssertion`). The merged result takes its lift and model from the path
whose result it reports (`VCResult.merge`): a path whose gated check is `sat`, else one that is
`unknown` with a model; when both paths are `sat`, under `gating` the one whose lift confirms,
and under `advisory` the first, as `off` reports.

* `twoFail`: both paths fail `a`, and only the second path's lift confirms, since the first reads
  the uninterpreted `f`. `gating` reports the second path's lift, `genuine`; `advisory` the
  first path's, `unknown`.
* `failAndPass`: the first path fails `a` and is not confirmed, the second passes. `gating`
  reports the first path's model and lift. -/

namespace Strata.CounterexampleMergedPathsTest

private def twoFail :=
#strata
program Core;
function f(x : int) : int;
procedure P(x : int, c : bool) {
  var y : int := 0;
  l: {
    if (c) { y := f(x); exit l; } else { y := 2; }
  }
  assert [a]: int.gt(x, y);
};
#end

private def failAndPass :=
#strata
program Core;
function f(x : int) : int;
procedure P(x : int, c : bool) {
  var y : int := 0;
  l: {
    if (c) { y := f(x); exit l; } else { y := int.sub(x, 1); }
  }
  assert [a]: int.gt(x, y);
};
#end

/-- The verdict of `a`, whether it carries a model, its SARIF counterexample status and the
    length of its SARIF counterexample chain, under `--vcgen symbolic --sarif`, each CEL mode
    that lifts. -/
private def report (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for m in [Core.CELMode.advisory, .gating] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := .symbolic, celMode := some m, outputSarif := true })
    for r in rs do
      if r.obligation.label == "a" then
        let s := (_root_.Core.Sarif.vcResultToSarifResult .deductive {} r).properties
        IO.println s!"{repr m}: {r.formatOutcome}; model {!r.lexprModel.isEmpty}; \
          {s.counterexampleStatus.getD "none"}; chain {(s.counterexampleChain.map (·.size)).getD 0}"

/--
info: Core.CELMode.advisory: ❌ fail; model true; unknown; chain 1
Core.CELMode.gating: ❌ fail (fail on 1 path, unknown on 1 path); model true; genuine; chain 1
-/
#guard_msgs in
#eval report twoFail

/--
info: Core.CELMode.advisory: ❌ fail (fail on 1 path, pass on 1 path); model true; unknown; chain 1
Core.CELMode.gating: ❓ unknown (pass on 1 path, unknown on 1 path) (counterexample not confirmed); model true; unknown; chain 1
-/
#guard_msgs in
#eval report failAndPass

end Strata.CounterexampleMergedPathsTest
