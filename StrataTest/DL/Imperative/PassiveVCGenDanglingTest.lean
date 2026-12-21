/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Imperative.PassiveVCGen
meta import Strata.Languages.Core.Expressions

meta section

/-! # Edge splitting and a branch target that labels no block

`splitCriticalEdges` names each edge block fresh for the block labels and the branch targets,
so the name differs from a branch target that labels no block. Here the target `$edge$a$b` of
`d` labels no block, and the block of the critical edge `a → b` is named `$edge$a$b_1`: the
split CFG has no cycle. -/

namespace Imperative.PassiveVCGen.DanglingTest
open Imperative Imperative.PassiveVCGen

/-- `a: goto b, f; f: goto b; b: goto d; d: goto "$edge$a$b"`, the last target labelling no
    block. -/
def danglingCfg : PCFG Core.Expression := { entry := "a", blocks := [
  ("a", mkBlock [] "b" "f"), ("f", mkBlock [] "b" "b"), ("b", mkBlock [] "d" "d"),
  ("d", mkBlock [] "$edge$a$b" "$edge$a$b")] }

#guard reachableCycleLabels danglingCfg == []

#guard (splitCriticalEdges danglingCfg).blocks.map (fun (l, b) => (l, b.succs)) ==
  [("a", ["$edge$a$b_1", "f"]), ("$edge$a$b_1", ["b"]), ("f", ["b"]), ("b", ["d"]),
   ("d", ["$edge$a$b"])]

#guard reachableCycleLabels (splitCriticalEdges danglingCfg) == []

#guard match passifyWith danglingCfg (declaredBeforeUse := true) with
  | .ok pq => pq.order == ["a", "f", "$edge$a$b_1", "b", "d"]
  | .error _ => false

end Imperative.PassiveVCGen.DanglingTest
