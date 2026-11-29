/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # The source-counterexample summary of a false lemma under `--vcgen wp`

`CounterexampleLiftGuardsTest` pins the verdicts of false and true lemmas. This file pins the
summary a confirmed lemma counterexample carries (`VCResult.sourceCounterexampleSuffix`): the
false lemma `l_false`, under `--vcgen wp` and `CELMode.gating`, is confirmed `genuine` at the top
of its obligation unit. -/

namespace Strata.WPLemmaCexTest

/-- A false lemma. -/
def lemmaPgm :=
#strata
program Core;

lemma [l_false]: forall x : int :: int.gt(x, 0);
#end

/-- Each obligation of `lemmaPgm` under `opts` with its source-counterexample summary. -/
private def report (opts : Core.VerifyOptions) : IO Unit := do
  let rs ← Core.verify lemmaPgm (options := opts)
  for r in rs do
    IO.println s!"{r.obligation.label}:{r.sourceCounterexampleSuffix}"

/-- info: l_false: [source counterexample: genuine; quality=whole-verification-unit] -/
#guard_msgs in
#eval report { Core.VerifyOptions.quiet with vcgen := .wp, celMode := some .gating }

end Strata.WPLemmaCexTest
