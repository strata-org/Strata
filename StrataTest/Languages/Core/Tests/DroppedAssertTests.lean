/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core

meta section

/-! ## A check's identity, and assertions a phase drops

Two identifiers name the same check when they differ only in message-only metadata
(`AssertId.sameCheck`), and in nothing a program writes: not the label, the source location or
any other metadata field. A phase lists the assertions it removes, and an assertion is found
among them by that identity (`AbstractedPhase.drops`). -/

namespace Core.DroppedAssertTests
open Imperative

private def mdAt (startByte : Nat) : MetaData Expression :=
  let range : StrataDDM.SourceRange := { start := ⟨startByte⟩, stop := ⟨startByte + 10⟩ }
  MetaData.ofProvenance (Strata.Provenance.ofSourceRange (Strata.Uri.file "a.core.st") range)

/-- An assertion as the program writes it. -/
private def written : AssertId Expression := { label := "a", md := mdAt 0 }

/-- The same assertion after the verifier marks it as the only check with its id. -/
private def marked : AssertId Expression :=
  { written with md := written.md.pushElem MetaData.onlyCheck (.switch true) }

/-- Another assertion with the same label, at another source location. -/
private def elsewhere : AssertId Expression := { label := "a", md := mdAt 20 }

-- Differing only in the message-only field: the same check.
#guard marked.sameCheck written
#guard written.sameCheck marked
-- Differing in source location: two checks, with or without the mark.
#guard !elsewhere.sameCheck written
#guard !marked.sameCheck elsewhere
-- Differing in label: two checks.
#guard !({ written with label := "b" } : AssertId Expression).sameCheck written
-- Differing in any other metadata field, here a property type or another mark: two checks.
#guard !({ written with md := written.md.pushElem MetaData.propertyType (.msg "cover") } :
  AssertId Expression).sameCheck written
#guard !({ written with md := written.md.pushElem MetaData.reachCheck (.switch true) } :
  AssertId Expression).sameCheck written
#guard !({ marked with md := marked.md.pushElem MetaData.reachCheck (.switch true) } :
  AssertId Expression).sameCheck marked

private def phaseDropping : AbstractedPhase where
  name := "dropsA"
  dropped _ _ := [written]

private def prog : Program := { decls := [] }

-- The removed assertion is found under its written and its marked id.
#guard phaseDropping.drops prog prog written
#guard phaseDropping.drops prog prog marked
-- An assertion the phase does not remove is not found.
#guard !phaseDropping.drops prog prog elsewhere
-- The default phase removes nothing.
#guard ({ name := "keeps" } : AbstractedPhase).dropped prog prog |>.isEmpty

end Core.DroppedAssertTests

end
