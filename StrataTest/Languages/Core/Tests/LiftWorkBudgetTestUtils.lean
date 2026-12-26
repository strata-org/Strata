/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Interpreter
public import Strata.Languages.Core.Options

/-! # The work share of the tests of back-links and replays -/

namespace Core

public section

/-- The work share each test of a back-link or a replay binds (`local instance`): the whole
    default budget `B` (`Core.defaultLiftWorkBudget`, 7,000,000 steps) for every stage. The
    verifier gives a stage of a lift `B / (k + 1)` steps, `k` the linked phases that replay for
    its target (583,333 for an assertion under `--vcgen wp`), so these tests run with about 12
    times the share of a lift in the verifier. -/
@[instance_reducible] def testLiftWorkBudget : LiftWorkBudget := ⟨defaultLiftWorkBudget⟩

end -- public section

end Core
