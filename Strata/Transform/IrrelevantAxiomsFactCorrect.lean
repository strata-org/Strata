/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.IrrelevantAxiomsProps
public import Strata.Languages.Core.ProgramFactProps

/-! # The facts `removeIrrelevantAxioms` keeps

Key results:

* `irrelevantAxioms_keeps` — the phase keeps every fact but `noLambdas` and those
  `stringsToSmt` requires, which it does not claim: it drops only declarations other than
  procedures. -/

namespace Core

public section

/-- **`removeIrrelevantAxioms` keeps every fact but `noLambdas` and those `stringsToSmt`
    requires**, which it does not claim. -/
theorem irrelevantAxioms_keeps {functions : List String} {f : ProgramFact}
    (hl : f ≠ .noLambdas) (hs : f.isStringsToSmtFact = false) {p p' : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (hrun : (irrelevantAxiomsTransform functions p).run s = (.ok (b, p'), s'))
    (hp : f.holds p) : f.holds p' :=
  let ⟨hprocs, hsub⟩ := irrelevantAxiomsTransform_run hrun
  ProgramFact.holds_of_procs_eq_of_subset hl hs hprocs hsub hp

end -- public section

end Core
