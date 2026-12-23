/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Transform.PhaseTransportNoAssertsPrecondElim
import Strata.Languages.Core.Analysis.WPPipelineSoundness.AssertNoCFGBodies
import all Strata.Languages.Core.Verifier

/-! # No phase after the desugaring of `assert`s creates an `assert`

`noAssertsKept` proves `NoAssertsKeptObligation`: a run of a phase of the default
`--vcgen wp` order between the desugaring of `assert`s and the VC generator
(`wpNoAssertPhases`) on a program without `assert` (the fact `noAssertOnlyCheckAssume`,
`Program.noAsserts`) ends in one. The phases' contracts claim the fact and, but for `termCheck`'s,
leave it unproved; this is its proof. Each phase
keeps it (`Core.Transport.PhaseKeeps`, `Strata/Transform/PhaseTransportNoAsserts.lean` and
`Strata/Transform/PhaseTransportNoAssertsPrecondElim.lean`); the procedure filters keep a sublist
of the procedures and `assertNoCFGBodies` returns its input.

Key theorems: `noAssertsKept`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Core.Transport

public section

/-- A phase that keeps `Program.noAsserts` keeps it along every run of the verifier. -/
private theorem keeps_runs {φ : PipelinePhase} (h : PhaseKeeps φ Program.noAsserts)
    {s s' : Transform.CoreTransformState} {p p' : Program} (hp : p.noAsserts)
    (hr : φ.Runs s p s' p') : p'.noAsserts :=
  let ⟨b, hr⟩ := hr
  h p p' ⟨s, s', b, hr⟩ hp

/-- **The phases between the desugaring of `assert`s and the VC generator create no `assert`**
    (`NoAssertsKeptObligation`). -/
theorem noAssertsKept : NoAssertsKeptObligation := by
  intro o φ hφ s p s' p' hp hr
  have hfilter : ∀ ps k, φ = filterProceduresPipelinePhase ps k → p'.noAsserts := by
    rintro ps k rfl
    exact keeps_runs (PhaseKeeps.noAsserts_of_everyProc (filter_keeps_everyProc ps k _)) hp hr
  simp only [wpNoAssertPhases, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | ((((hf | rfl | rfl | rfl | rfl | rfl) | hf) | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl))
  · exact keeps_runs eraseAscriptions_keeps_noAsserts hp hr
  · simp only [procedureFilterPhases] at hf
    split at hf
    · simp only [List.mem_singleton] at hf
      exact hfilter _ _ hf
    · cases hf
  · obtain ⟨-, rfl, -⟩ := assertPhase_runs hr
    exact hp
  · exact keeps_runs callElim_keeps_noAsserts hp hr
  · exact keeps_runs termCheck_keeps_noAsserts hp hr
  · exact keeps_runs (precondElim_keeps_noAsserts _) hp hr
  · exact keeps_runs seqTotalize_keeps_noAsserts hp hr
  · simp only [procedureFilterPhases] at hf
    split at hf
    · simp only [List.mem_singleton] at hf
      exact hfilter _ _ hf
    · cases hf
  · exact keeps_runs insertLoopInvariantAsserts_keeps_noAsserts hp hr
  · exact keeps_runs loopElim_keeps_noAsserts hp hr
  · exact keeps_runs genOpaqueTypeParams_keeps_noAsserts hp hr
  · exact keeps_runs monomorphizeFunctions_keeps_noAsserts hp hr
  · exact keeps_runs simplify_keeps_noAsserts hp hr
  · exact keeps_runs nondetElim_keeps_noAsserts hp hr
  · exact keeps_runs (declObligations_keeps_noAsserts _ _) hp hr

end -- public section

end Core.Specification.Analysis.WPPipeline
