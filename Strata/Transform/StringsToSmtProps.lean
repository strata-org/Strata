/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmt
import all Strata.Transform.StringsToSmt

/-! # Properties of `stringsToSmt`

* `Core.StringsToSmt.stringsToSmtProgram_of_onlySmtStrings` — on a program with only SMT-LIB
  strings the phase is the identity. -/

public section

namespace Core.StringsToSmt

/-- **On a program with only SMT-LIB strings the phase is the identity**: it returns the program
    unchanged, and reports no change. So every program the encoder accepted before the phase ran
    in the default orders goes to the back end as it did: the trust the phase adds is on the
    programs with a string of another carrier, which the encoder refuses without it. -/
theorem stringsToSmtProgram_of_onlySmtStrings {p : Program} (h : p.onlySmtStrings = true) :
    stringsToSmtProgram p = .ok (false, p) := by
  simp [stringsToSmtProgram, stringsToSmtProgram.stringsToSmtProgramRefusing, h]

end Core.StringsToSmt

end
