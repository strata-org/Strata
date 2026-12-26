/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Interpreter
import all Strata.Languages.Cortex.Interpreter

/-! # Properties of the Cortex interpreter's preparation

`prepare_concretized`: a program `Cortex.Interp.prepare` accepts declares the datatypes of
references (`Concretized`), which `prepare` checks (`Concretized.check`). -/

namespace Cortex.Interp

public section

/-- A program `prepare` accepts declares the datatypes of references (`Concretized`). -/
theorem prepare_concretized {prog q : UnorderedProgram} (h : prepare prog = .ok q) :
    Concretized q := by
  simp only [prepare, bind, Except.bind, Except.mapError] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i q' _
  by_cases hc : Concretized.check
      (q'.mapProcedures fun p => { p with body := p.body.map releaseAtReturns }) = true
  · simp only [hc, pure, Except.pure] at h
    cases h
    exact Concretized.check_sound hc
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

end -- public section

end Cortex.Interp
