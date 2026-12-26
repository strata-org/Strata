/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.DL.Imperative.BasicBlock
import Strata.Languages.Core.Procedure

/-! # The former names of transfers and blocks

`DetTransferCmd`, `DetBlock` and `DetBlocks` are abbreviations of `TransferCmd`, `BasicBlock` and
`BasicBlocks`, kept for code written against them: a value of the old type is built with the
new constructors and matched on with their patterns. -/

namespace Strata.FormerBlockNamesTest

open Imperative

/-- A transfer at the former name, built and matched on as a `TransferCmd`. -/
private def targetCount : DetTransferCmd String Core.Expression → Nat
  | .condGoto _ _ _ _ => 2
  | .nondetGoto _ _ _ => 2
  | .finish _ => 0

private def blk : DetBlock String Core.Command Core.Expression :=
  { cmds := [], transfer := .nondetGoto "a" "b" .empty }

private def blks : DetBlocks String Core.Command Core.Expression := [("l", blk)]

#guard targetCount blk.transfer == 2
#guard (blks.map (·.2.transfer.targets)) == [["a", "b"]]
#guard (blk : BasicBlock String Core.Command Core.Expression).isGuardFree

end Strata.FormerBlockNamesTest
