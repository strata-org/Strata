/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core
public import StrataDDM.Integration.Lean.HashCommands
public import Strata.Languages.Core.Logic.HoareWPTactic
-- The tactic's elaborator runs at compile time, so it needs a `meta` import.
meta import Strata.Languages.Core.Logic.HoareWPTactic

/-! # `gen_hoare_vcs` inside a `module` file

In a `module` file the tactic's elaborator and the constants its compiled check runs must be
visible at the `meta` level, and the definitions its goal mentions must be visible to the
elaborator. This file checks that the tactic works here for a private and for a public theorem,
on a private and on a public program, and which axioms the public theorem depends on. Using the
tactic in a `module` file requires `meta import` of
`Strata.Languages.Core.Logic.HoareWPTactic`, and `public import` of it for the public theorem.
`HoareWPModuleImport.lean` uses the public program of this file from another `module` file.
-/

open StrataDDM (Program)
open Core.Logic.HoareWP

namespace Strata.HoareWPModuleTest

private def modPgm : Program :=
#strata
program Core;

procedure Copy(x : int, out y : int)
{
  y := x;
};
#end

/-- **`Copy` meets its contract after the transforms**, stated and proved privately in a
    `module` file. The contract has no postcondition, so the condition is true once its
    hypotheses are introduced. -/
private theorem copy_meets_contract : ContractAfterTransforms modPgm "Copy" := by
  gen_hoare_vcs
  intros
  trivial

public def modPubPgm : Program :=
#strata
program Core;

procedure Twice(x : int, out y : int)
{
  y := x;
  y := int.add(y, y);
};
#end

/-- **`Twice` meets its contract after the transforms**, stated and proved publicly in a
    `module` file. -/
public theorem twice_meets_contract : ContractAfterTransforms modPubPgm "Twice" := by
  gen_hoare_vcs
  intros
  trivial

/--
info: 'Strata.HoareWPModuleTest.twice_meets_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 twice_meets_contract._native.gen_hoare_vcs.ax_1_5]
-/
#guard_msgs (whitespace := lax) in
#print axioms twice_meets_contract

end Strata.HoareWPModuleTest
