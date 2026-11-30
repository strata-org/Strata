/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! # Loop invariant well-formedness: an ordinary loop is undisturbed

The `LoopInvariantWellFormedness` pass puts, as the first statement of each loop header with
invariants, `if * { assume each invariant in order; assume false }`.

Two properties keep that block from affecting a loop whose invariants are already
well-formed. The invariants are only *assumed* in the block, never asserted — asserting one
there would only repeat the loop's own entry and maintenance checks. And `assume false`
severs the branch, so the block does not make later obligations vacuous.

The loop below therefore verifies, and its post-loop assertion — which depends on
the loop-carried `i` — still holds. Because both properties hold, the verifier and
the interpreter agree, so this case runs through both via `testLaurelExecution`.

The cases where the pass changes the outcome are verifier-only (their obligations
concern the havoc'd loop-head state, which the interpreter's single concrete path
never reaches) and live in
`Verification/Fundamentals/LoopInvariantWellFormedness.lean`.
-/

#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure ordinaryLoopUnaffected() entry opaque {
  var i: int := 3;
  while (i > 0)
    invariant i >= 0
  {
    i := i - 1
  };
  assert i == 0
};
#end
