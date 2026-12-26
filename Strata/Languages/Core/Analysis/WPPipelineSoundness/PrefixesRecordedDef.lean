/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.NameSets
import all Strata.Languages.Core.NameSets

/-! # Internal names starting with recorded prefixes

The property `Base.prefixesRecorded` of the segment invariants, stated of a program: each of its
internal names starts with a known prefix that is the prefix recorded for the name
(`Strata.Name.internalPrefixOf`) or contains no `@`. It gives the coverage of the program's
internal names by its known prefixes (`Program.identPrefixesCovered`).

Key definitions: `PrefixesRecorded`.
Key theorems: `PrefixesRecorded.covered`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

/-- **Every internal name of `p` starts with a known prefix that is the prefix recorded for it or
    contains no `@`** (`Base.prefixesRecorded`), so that a name made from it by replacing or
    appending an `@` counter starts with a known prefix too. -/
@[expose] def PrefixesRecorded (p : Program) : Prop :=
  ∀ x ∈ p.internalNames, ∃ l ∈ p.knownIdentPrefixes,
    x.startsWith l = Bool.true ∧ (l = Strata.Name.internalPrefixOf x ∨ '@' ∉ l.toList)

/-- **A program whose internal names start with known prefixes is covered.** -/
theorem PrefixesRecorded.covered {p : Program} (h : PrefixesRecorded p) :
    p.identPrefixesCovered = Bool.true := by
  simp only [Program.identPrefixesCovered, List.all_eq_true, List.any_eq_true]
  exact fun x hx => (h x hx).imp fun _ ⟨hl, hs, _⟩ => ⟨hl, hs⟩

end Core.Specification.Analysis.WPPipeline

end -- public section
