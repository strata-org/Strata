/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.RoutedSpecsCompose
import all Strata.Languages.Core.PipelinePhase
import Strata.Languages.Core.ProgramFactProps

/-! # Soundness of `assertNoCFGBodies` in the default `--vcgen wp` pipeline

A run of an asserting phase returns its input program and state, and the fact it asserts holds
of that program. So `assertNoCFGBodies` carries every specification back to the entry with its
name, and takes the invariant of segment `typed` to that of segment `structured`.

Key theorems: `assertPhase_runs`, `assertNoCFGBodies_holds`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative

/-- **A run of an asserting phase changes nothing**: it ends in the state and program it
    started from, and the fact it asserts holds of that program. -/
theorem assertPhase_runs {f : ProgramFact} {hc : f.check?.isSome = Bool.true}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : (ProgramFact.assertPhase f hc).Runs s p s' p') : s' = s ∧ p' = p ∧ f.holds p := by
  obtain ⟨_, h⟩ := h
  simp only [ProgramFact.assertPhase, assertFactPhase, assertFact] at h
  split at h
  · cases h
    exact ⟨rfl, rfl, (ProgramFact.holds_iff_check_get hc _).mpr ‹_›⟩
  · cases h

/-- **`assertNoCFGBodies` is sound**: from what `Inv .typed` admits, it carries the
    specification of every entry back to the entry with its name, keeping every lemma, and
    each run ends in a state and program `Inv .structured` admits. -/
theorem assertNoCFGBodies_holds : AssertNoCFGBodiesSound := by
  refine ⟨fun s p s' p' _ hr => ?_, fun s p s' p' hI hr => ?_⟩
  · obtain ⟨rfl, rfl, -⟩ := assertPhase_runs (hc := by decide) hr
    rintro n _ ⟨⟩ keep' ht
    exact (ht n (.head _)).of_keep_imp fun _ h => h.2 n (.head _)
  · obtain ⟨rfl, rfl, hf⟩ := assertPhase_runs (hc := by decide) hr
    obtain ⟨hB, hK, hM, hW, hP, hC, hR, -, hS, hO, hCS, -, hT⟩ := hI
    exact ⟨hB, hK, hS, hO, hM, hW, hf, hP, hC, hR, hCS, hT⟩

end Core.Specification.Analysis.WPPipeline

end -- public section
