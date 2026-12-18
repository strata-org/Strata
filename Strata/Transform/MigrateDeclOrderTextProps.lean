/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.MigrateDeclOrderText

/-! # Properties of `Core.migrateDeclOrderText`

- `Core.migrateDeclOrderText_unchanged` — a program that the migration leaves unchanged comes
  back byte-identical. -/

public section

namespace Core

/-- A program that the migration leaves unchanged comes back byte-identical, with the
    migration's warnings (which are then none). -/
theorem migrateDeclOrderText_unchanged (p : StrataDDM.Program) (ictx : Lean.Parser.InputContext)
    (heapApi : Bool)
    (hErr : (Strata.TransM.run ictx (Strata.translateProgram p) (heapApi := heapApi)).2.isEmpty)
    (hSame : (Strata.TransM.run ictx (Strata.translateProgram p)
      (heapApi := heapApi)).1.blockForwardCalls.1 =
      (Strata.TransM.run ictx (Strata.translateProgram p) (heapApi := heapApi)).1) :
    migrateDeclOrderText p ictx heapApi = .ok (ictx.inputString,
      (Strata.TransM.run ictx (Strata.translateProgram p) (heapApi := heapApi)).1
        |>.blockForwardCalls.2) := by
  simp [migrateDeclOrderText, hErr, hSame]; rfl

end Core
