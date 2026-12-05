/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import Strata.Languages.Core.Logic.HoareWPTactic
import StrataDDM.Integration.Lean.HashCommands

/-! # `gen_hoare_vcs` on long bodies

Two procedures without a postcondition, so that the generated condition is `True` under the
hypotheses of every path and needs no reasoning about expressions: what is tested is that the
tactic states the unfolded condition and that the kernel accepts the unfolding.

* `chain_meets_contract`: 1000 assignments in a row. The condition has one pair of hypotheses
  per assignment; the tactic's time is linear in their number.
* `branches_meets_contract`: 10 `if`s in a row. The condition repeats what follows an `if` in
  both of its branches, so it has 2^10 paths.

Both run under the default limits on heartbeats. The definition of the program with the 1000
assignments needs a larger recursion depth for its term, and so does the proof over it.
-/

open Core.Logic.HoareWP

namespace Strata.HoareWPScaleTest

set_option maxRecDepth 100000 in
private def pgmChain : StrataDDM.Program :=
#strata
program Core;

procedure Chain(x : int, out y : int)
{
  y := x;
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
  y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1); y := int.add(y, 1);
};
#end

private def pgmBranches : StrataDDM.Program :=
#strata
program Core;

procedure Branches(x : int, out y : int)
{
  y := 0;
  if (int.gt(x, 0)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 1)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 2)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 3)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 4)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 5)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 6)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 7)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 8)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
  if (int.gt(x, 9)) { y := int.add(y, 1); } else { y := int.add(y, 2); }
};
#end

set_option maxRecDepth 100000 in
/-- **`Chain` meets its contract after the transforms**: 1000 assignments, no postcondition. -/
theorem chain_meets_contract : ContractAfterTransforms pgmChain "Chain" := by
  gen_hoare_vcs
  intros
  trivial

/-- **`Branches` meets its contract after the transforms**: 10 `if`s in a row, no postcondition. -/
theorem branches_meets_contract : ContractAfterTransforms pgmBranches "Branches" := by
  gen_hoare_vcs
  repeat' first
    | intro _
    | refine ⟨?_, ?_⟩
    | trivial

end Strata.HoareWPScaleTest
