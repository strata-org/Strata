/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerCoverage

/-! # A body shape that hides a fork

`hideFork`'s step has one outcome, which adds a condition to the path condition, as a fork that
keeps only one side would. It meets the step hypotheses of `exploreWith_covers_obls_model` that
say how steps change the path condition (`StepExt`, `StepForks`), but not `StepTotal` for `A`
"runs an `assume`" (`stmtAtAssume`): under a model where the added condition fails, a step that
runs no `assume` has no outcome whose path condition holds. `structuredShape` and `cfgShape`
meet `StepTotal` (`structuredShape_stepTotal`, `cfgShape_stepTotal`).
-/

namespace PathExplorerShapeTest

open Core Core.SymExec

/-- The structured shape with a step that stays at its configuration and adds `g` to the path
    condition, as a fork that drops its other side does. -/
private def hideFork (scfg : ExploreCfg) (g : Expression.Expr) :
    ProcBodyShape scfg (StmtConfig scfg) :=
  { structuredShape scfg with
    step := fun _ c _ st => [(.ok c, { st with pc := ("hidden", g, #[]) :: st.pc })] }

/-- `hideFork`'s step adds its condition at the front of the path condition. -/
example (scfg : ExploreCfg) (g : Expression.Expr) : StepExt (hideFork scfg g) := by
  unfold StepExt
  intro _ _ st x hx
  simp only [hideFork, List.mem_singleton] at hx
  subst hx
  exact ⟨[("hidden", g, #[])], rfl⟩

/-- `hideFork`'s step has one outcome. -/
example (scfg : ExploreCfg) (g : Expression.Expr) (holds : Expression.Expr → Prop) :
    StepForks (hideFork scfg g) holds := by
  unfold StepForks; exact fun _ _ _ => Or.inl (by simp [hideFork])

/-- Under a model where `g` fails, `hideFork`'s step at a configuration that runs no `assume` has
    no outcome whose path condition holds. -/
example (scfg : ExploreCfg) (g : Expression.Expr) (holds : Expression.Expr → Prop)
    (hg : ¬ holds g) (c : StmtConfig scfg) (hc : stmtAtAssume c = false) :
    ¬ StepTotal (hideFork scfg g) holds (fun c => stmtAtAssume c = true) := by
  unfold StepTotal
  intro h
  rcases h 0 c {} 0 (by simp [hc]) (fun _ h => by cases h) with h0 | ⟨x, hx, hpx⟩
  · simp [hideFork] at h0
  · simp only [hideFork, List.mem_singleton] at hx
    subst hx
    exact hg (hpx ("hidden", g, #[]) (List.mem_cons_self ..))

end PathExplorerShapeTest
