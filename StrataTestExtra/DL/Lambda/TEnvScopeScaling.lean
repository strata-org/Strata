/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.DL.Lambda.LExprTypeEnv
meta import Strata.DL.Lambda.LExprTypeEnv
meta import StrataTest.Util.Scaling

/-! # Scaling of declarations into the newest type-environment scope

`TEnv.addInNewestContext` must update the newest scope in place, so that declaring `n`
variables one at a time, as the type checker does for the `var`s of a procedure, costs time
linear in `n`. The test declares `n = 4000` and `n = 32000` variables, keeping the fastest of
five runs of each, and asserts the larger takes under 32 times as long as the smaller, the
bound `SimplifyScaling` uses. A linear update gives a ratio near 8; an update that copies the
scope, which is what happens when the caller's environment still holds the scope while it is
updated, gives a ratio near 57 here. The test reads the clock, so it runs under `lake test`
rather than `lake build`, where host load could fail the build. -/

namespace Strata.TEnvScopeScalingTest
open Lambda

private abbrev T : LExprParams := ⟨Unit, Unit⟩

/-- The one-entry maps that declare `v0`, …, `v(n-1)` as `int`. -/
private def decls (n : Nat) : List (Strata.Util.HMap T.Identifier LTy) :=
  (List.range n).map fun i => .single ⟨s!"v{i}", ()⟩ (.forAll [] .int)

/-- Declares each map in the newest scope of an environment with one empty scope, and checks
    that the first variable is bound. -/
private def declareAll (ms : List (Strata.Util.HMap T.Identifier LTy)) : Bool :=
  let env : TEnv T.IDMeta := TEnv.default.pushEmptyContext
  let env := ms.foldl (fun env m => env.addInNewestContext (T := T) m) env
  (env.context.types.find? ⟨"v0", ()⟩).isSome

/-- info: true -/
#guard_msgs in
#eval StrataTest.Scaling.scalesUnder 32 declareAll (decls 4000) (decls 32000)

end Strata.TEnvScopeScalingTest
