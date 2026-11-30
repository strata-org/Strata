/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.StepWPTest

/-! # The closers of `lean_vc_close` and the closer report

`lean_vc_close` closes a leaf goal by the first closer of its chain that succeeds. Under the
option `lean_vc.closer_report`, each closed leaf logs the name of its closer, and the driver's
option `closerReport` lists those names in the sizes of an accepted certificate (the `closers` of
the JSON certificate report).

- `nl` multiplies three integers, each `0` or `1` by its precondition: the leaf of its assertion
  and of its postcondition needs three case splits and the product, which only `grind +ring`
  (`grind_ring`) closes. Its certificates in both modes are pinned with `#print axioms`, and the
  driver reports its closers when asked and none by default.
- `kernel_rfl` closes `succI x = x + 1` for an irreducible `succI`, and `decide +kernel`
  (`decide_kernel`) closes `tenN < 11` for an irreducible `tenN`, each pinned with
  `#print axioms`.
- Under a limit of 3000 heartbeats, `lean_vc_slice` sets the option `maxHeartbeats` to 1, so the
  kernel checks of a closer stay bounded.
- `lean_vc_norm` rewrites a hypothesis `decide (x < 0) = false` to `¬x < 0`, which `omega` reads.
- A closer that exceeds the maximum recursion depth fails within `lean_vc_slice`, so `first` tries
  the next one.
-/

namespace Core.Monadic.LeanVCGen.CloserTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- `nl(a, b, c) returns (y)` with `a`, `b` and `c` each `0` or `1`: `y := a * (b * c)`, the
assertion `y ≤ 1` and the same postcondition. -/
def nlPgm : StrataDDM.Program :=
#strata
program Core;
procedure nl(a : int, b : int, c : int, out y : int)
spec {
  requires [r]: ((a == 0) || (a == 1)) && ((b == 0) || (b == 1)) && ((c == 0) || (c == 1));
  ensures [e]: int.le(y, 1);
}
{
  y := int.mul(a, int.mul(b, c));
  assert [p]: int.le(y, 1);
};
#end

/-- `nlPgm`, type-checked. -/
def nl : Core.Program := tc nlPgm

/-- The quotation of `nl`. -/
@[reducible] def nlQ : Core.Program := quote_program% nl

/-- One line per certificate of `p` under the mode `mode` with the closer report on: its label,
its entry procedure and the closers of its leaf goals. -/
def closerLines (p : Core.Program) (mode : LeanMode) (report : Bool := true) : MetaM Unit := do
  let (_, recs) ← verifyWithEnvRecords (← getEnv) p (noWallClock { closerReport := report }) mode
  for c in recs do
    if let .ok _ _ sizes := c.result then
      IO.println s!"{c.site.reported} for {c.proc}: {sizes.closers.toList}"

/--
info: p: valid
e: valid
-/
#guard_msgs in
#eval verdicts nl

/--
info: p: valid
e: valid
-/
#guard_msgs in
#eval verdicts nl (mode := .step)

/--
info: p for nl: [grind_ring]
e for nl: [grind_ring]
-/
#guard_msgs in
#eval closerLines nl .comp

/--
info: p for nl: [grind_ring]
e for nl: [grind_ring]
-/
#guard_msgs in
#eval closerLines nl .step

/--
info: p for nl: []
e for nl: []
-/
#guard_msgs in
#eval closerLines nl .comp (report := false)

-- The certificates below run under the CLI default heartbeat limit, `Core.leanDefaultMaxHeartbeats`
-- (400000); `nl_stepCert`, the slowest, takes about 12500. Each sets that limit by its own
-- `set_option maxHeartbeats`.

/--
info: lean_vc closer: grind_ring
---
info: lean_vc closer: grind_ring
-/
#guard_msgs in
set_option lean_vc.closer_report true in
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
/-- The `lean-comp` certificate of every assertion of `nl`, closed by `grind +ring`. -/
theorem nl_compCert (a) : CompCert nlQ "nl" a := by lean_wp_comp; all_goals lean_vc_close

/--
info: 'Core.Monadic.LeanVCGen.CloserTest.nl_compCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nl_compCert

/--
info: lean_vc closer: grind_ring
---
info: lean_vc closer: grind_ring
-/
#guard_msgs in
set_option lean_vc.closer_report true in
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
/-- The `lean-step` certificate of every assertion of `nl`, closed by `grind +ring`. -/
theorem nl_stepCert (a) : StepCert nlQ "nl" a := by lean_wp_step []

/--
info: 'Core.Monadic.LeanVCGen.CloserTest.nl_stepCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nl_stepCert

/-- The integer successor, irreducible for the elaborator. -/
@[irreducible] def succI (x : Int) : Int := x + 1

/-- The natural number ten, irreducible for the elaborator. -/
@[irreducible] def tenN : Nat := 10

/-- info: lean_vc closer: kernel_rfl -/
#guard_msgs in
set_option lean_vc.closer_report true in
/-- `succI x` is `x + 1`, by unfolding `succI` in the kernel. -/
theorem succI_eq (x : Int) : succI x = x + 1 := by lean_vc_close

/-- info: 'Core.Monadic.LeanVCGen.CloserTest.succI_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms succI_eq

/-- info: lean_vc closer: decide_kernel -/
#guard_msgs in
set_option lean_vc.closer_report true in
/-- `tenN` is less than eleven, decided in the kernel. -/
theorem tenN_lt : tenN < 11 := by lean_vc_close

/-- info: 'Core.Monadic.LeanVCGen.CloserTest.tenN_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms tenN_lt

/-- Logs the heartbeat limits it runs under, the option `maxHeartbeats` (thousands) and the
elaborator's limit (heartbeats), then closes a goal `True`. -/
elab "show_heartbeats" : tactic => do
  logInfo m!"{maxHeartbeats.get (← getOptions)} {(← readThe Core.Context).maxHeartbeats}"
  (← Elab.Tactic.getMainGoal).assign (mkConst ``True.intro)
  Elab.Tactic.replaceMainGoal []

/-- info: 1 750 -/
#guard_msgs in
set_option maxHeartbeats 3 in -- the limit whose slice `lean_vc_slice` is shown to take
/-- Under a limit of 3000 heartbeats, `lean_vc_slice` runs its tactic within 750 heartbeats and
with the option `maxHeartbeats` at 1, not at 0, which would mean no limit for kernel checks. -/
example : True := by
  lean_vc_slice show_heartbeats

/-- info: lean_vc closer: omega -/
#guard_msgs in
set_option lean_vc.closer_report true in
/-- A Boolean test that is `false`, read as a negation by `lean_vc_norm`, then closed by `omega`. -/
example (x : Int) (h : decide (x < 0) = false) : 0 ≤ x := by lean_vc_close

/-- Throws the error of an exceeded maximum recursion depth. -/
elab "deep_rec" : tactic => throwMaxRecDepthAt .missing

/-- A tactic that exceeds the maximum recursion depth fails within `lean_vc_slice`. -/
example : True := by
  first
  | lean_vc_slice deep_rec
  | trivial

end Core.Monadic.LeanVCGen.CloserTest
