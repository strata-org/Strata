/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic.Layered.Tactic

/-! # Tests of the layered VC generator

Programs of `M` with `n` sequential `if`s on a symbolic input, each incrementing a counter on
one branch, followed by a check. `lwp_vcgen` merges every `if` and leaves one obligation;
`wp_vcgen` splits every `if` and leaves one obligation per path. -/

namespace Strata.Semantics.Monadic.Layered.Test

open Strata.Semantics.Monadic

/-- `n` sequential `if`s on the input `x`, from the counter `y`. -/
def seqIfs (x : Nat) : Nat → Nat → M Nat PEmpty Unit Nat
  | 0, y => pure y
  | n + 1, y => do
    let y' ← if x % (n + 2) = 0 then pure (y + 1) else pure y
    seqIfs x n y'

/-- `n` sequential `if`s, then the check that the input is at most the counter plus the input. -/
def prog (n x : Nat) : M Nat PEmpty Unit Unit := do
  let y ← seqIfs x n 0
  M.check (decide (x ≤ y + x)) ()

open Lean Meta Elab Tactic in
/-- Runs `lwp_vcgen` (`layered := true`) or `wp_vcgen` on the main goal and logs the number of
    goals it leaves. -/
elab "count_leaves " layered:("layered" <|> "generic") : tactic => withMainContext do
  if layered.raw.getKind == `token.layered || layered.raw[0].getAtomVal == "layered" then
    let (gs, st) ← runLWPVCGen {} (← getMainGoal)
    logInfo m!"layered: {gs.length} goals, {st.merges} merges, {st.splits} splits"
    replaceMainGoal gs
  else
    let gs ← runWPVCGen {} (← getMainGoal)
    logInfo m!"generic: {gs.length} goals"
    replaceMainGoal gs

/-- info: layered: 2 goals, 4 merges, 0 splits -/
#guard_msgs (info) in
example (x : Nat) : wp (prog 4 x) (fun _ _ => True) EPost.noFail 0 := by
  refine sym_wp_M (K := fun _ k => SymLayer.Obs k (fun _ => True) EPost.noFail.toStd) ?_
    fun _ _ h => h
  count_leaves layered
  all_goals simp_all [obs_M, EPost.toStd, EPost.noFail, EPost.partial]

/-- info: generic: 16 goals -/
#guard_msgs (info) in
example (x : Nat) : wp (prog 4 x) (fun _ _ => True) EPost.noFail 0 := by
  count_leaves generic
  all_goals simp_all

/-- info: layered: 2 goals, 12 merges, 0 splits -/
#guard_msgs (info) in
example (x : Nat) : wp (prog 12 x) (fun _ _ => True) EPost.noFail 0 := by
  refine sym_wp_M (K := fun _ k => SymLayer.Obs k (fun _ => True) EPost.noFail.toStd) ?_
    fun _ _ h => h
  count_leaves layered
  all_goals simp_all [obs_M, EPost.toStd, EPost.noFail, EPost.partial]

/-! Axioms of the merge rules and of the transformer theorems: the standard three only. -/

/-- info: 'Strata.Semantics.Monadic.Layered.cite_and_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cite_and_factor

/-- info: 'Strata.Semantics.Monadic.Layered.cite_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cite_map

/-- info: 'Strata.Semantics.Monadic.Layered.cite_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cite_prop

/-- info: 'Strata.Semantics.Monadic.Layered.sym_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sym_ite

/-- info: 'Strata.Semantics.Monadic.Layered.sym_ite_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sym_ite_M

/-- info: 'Strata.Semantics.Monadic.Layered.StateT.sym_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StateT.sym_lift

/-- info: 'Strata.Semantics.Monadic.Layered.ExceptT.sym_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExceptT.sym_lift

end Strata.Semantics.Monadic.Layered.Test
