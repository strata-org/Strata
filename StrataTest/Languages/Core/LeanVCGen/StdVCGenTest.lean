/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.CompTest
import Strata.Languages.Core.Monadic.LeanVCGen.StdVCGenModes

/-! # Certificates of the Lean modes by Lean's built-in `vcgen`

The driver with Lean's `vcgen` as VC generator (`LeanOptions.generator := .vcgen`, the CLI's
`--lean-generator vcgen`) on `CompTest`'s programs: the `lean-comp` certificates of `incr`,
`countUp` (a loop read through its invariant by `@[spec_invariant_type]`), `twin` and `bad`, and the
`lean-step` certificates of `incr` (`lean_vcgen_comp`, `lean_vcgen_step`): one line per goal with
its verdict, then the axioms of the accepted certificates. `lean-step` with `vcgen` refuses an
entry with a loop (`countUp`), whose goals are unknown with the reason `unsupported`. The
bridge `wp_eq_stdWP` and the spec
lemmas depend on the standard axioms only.
-/

namespace Core.Monadic.LeanVCGen.StdVCGenTest

open Lean Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- The options of the Lean modes with Lean's `vcgen` as VC generator (`--lean-generator vcgen`). -/
def withVCGen : LeanOptions := { generator := .vcgen }

/--
info: a: valid
pos: valid
a for incr: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#eval verdicts CompTest.incr withVCGen (axiomsOf := "a")
/--
info: done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
done for countUp: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#eval verdicts CompTest.countUp withVCGen (axiomsOf := "done")
/--
info: eq: valid
le10: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts CompTest.twin withVCGen
/--
info: ok: valid
nope: unknown (tactic)
neg: unknown (tactic)
big: unknown (tactic)
-/
#guard_msgs in
#eval verdicts CompTest.bad withVCGen
/--
info: a: valid
pos: valid
a for incr: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#eval verdicts CompTest.incr withVCGen (axiomsOf := "a") (mode := .step)

/--
info: done: unknown (unsupported)
insertLoopInvAssert_entry_invariant_loop_0_0: unknown (unsupported)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: unknown (unsupported)
-/
#guard_msgs in
#eval verdicts CompTest.countUp withVCGen (mode := .step)

/--
info: 'Strata.Semantics.Monadic.wp_eq_stdWP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.wp_eq_stdWP
/--
info: 'Strata.Semantics.Monadic.StdSpec.check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.StdSpec.check
/--
info: 'Strata.Semantics.Monadic.StdSpec.assume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.StdSpec.assume
/--
info: 'Strata.Semantics.Monadic.StdSpec.ofOption' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.StdSpec.ofOption
/--
info: 'Strata.Semantics.Monadic.StdSpec.iter_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.StdSpec.iter_inv
/--
info: 'Strata.Semantics.Monadic.iter_eq_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Strata.Semantics.Monadic.iter_eq_bind
/--
info: 'Core.Monadic.StdVCGen.StdSpec.commit_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.StdVCGen.StdSpec.commit_acc
/--
info: 'Core.Monadic.StdVCGen.map_cfgStep_map' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Core.Monadic.StdVCGen.map_cfgStep_map
/--
info: 'Imperative.Monadic.StdVCGenStep.step_block_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.StdVCGenStep.step_block_seq
/--
info: 'Imperative.Monadic.StdVCGenStep.machine_step_inBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Imperative.Monadic.StdVCGenStep.machine_step_inBlock

end Core.Monadic.LeanVCGen.StdVCGenTest
