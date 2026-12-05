/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core
public import Strata.Languages.Core.Logic.HoareWPTactic
meta import Strata.Languages.Core.Logic.HoareWPTactic
public import StrataTest.Languages.Core.Tests.Logic.HoareWPModule
-- The tactic evaluates the program at compile time, so the file that defines it needs a `meta`
-- import too.
meta import StrataTest.Languages.Core.Tests.Logic.HoareWPModule

/-! # `gen_hoare_vcs` on a program of another `module` file

The program `modPubPgm` is defined in `HoareWPModule.lean`. To use the tactic on it here, that
file is imported twice: with `import`, for the statement, and with `meta import`, because the
tactic evaluates the program at compile time.

`twice_triple` uses the statement proved in that file: `ContractAfterTransforms` unfolds here to
the transformed program and its contract triple.
-/

open Core.Logic.HoareWP

namespace Strata.HoareWPModuleImportTest

/-- **`Twice` meets its contract after the transforms**, for the program of another `module`
    file. -/
public theorem twice_meets_contract :
    ContractAfterTransforms Strata.HoareWPModuleTest.modPubPgm "Twice" := by
  gen_hoare_vcs
  intros
  trivial

/-- The statement proved in `HoareWPModule.lean` gives the contract triple of the transformed
    program: the definition of `ContractAfterTransforms` is visible in this file. -/
public theorem twice_triple :
    ∃ p, transformedProgram Strata.HoareWPModuleTest.modPubPgm = some p ∧
      ∀ params, Core.Logic.Hoare.Procedure.contractTriple p params "Twice" :=
  Strata.HoareWPModuleTest.twice_meets_contract

end Strata.HoareWPModuleImportTest
