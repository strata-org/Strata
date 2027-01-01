/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransportBodies
public import Strata.Transform.PhaseTransportMono
public import Strata.Transform.PhaseTransportOpaque
public import Strata.Transform.PhaseTransportPrecondElim
public import Strata.Transform.PhaseTransportSimplify
public import Strata.Languages.Core.Analysis.DeductiveVerification
public import Strata.Transform.LambdaLift
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTypeCheck
import all Strata.Transform.DesugarAsserts
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.Program

/-! # `BracketPre` at the input of the passive VC phase

The phases `--vcgen usp/uwp` runs before the passive VC phase (`passiveVCGenPhases`) keep
`BracketPre` of every procedure, which type checking establishes, so every procedure the passive
VC phase receives meets it (`passiveVCInput_bracketPre`). Simplification keeps it when the
factory it builds is well formed.

Key definitions: `Core.Transport.passiveVCMidPhases`.

Key theorems: `Core.Transport.passiveVCGenPhases_eq`, `Core.Transport.typeCheckPhase_bracketPre`,
`Core.Transport.passiveVCInput_bracketPre`. -/

namespace Core
namespace Transport

open Imperative PassiveVC

public section

/-- The phases `--vcgen usp/uwp` runs after type checking and before simplification: the
    desugaring of `assert`s, the erasure of type ascriptions, the procedure filters, CFG loop
    elimination, call elimination, the termination check, precondition elimination, the rewrite
    of checked sequence operations, the loop invariant and measure assertions, loop
    elimination, opaque type parameters and function monomorphization. -/
@[expose] def passiveVCMidPhases (options : VerifyOptions) : List PipelinePhase :=
  desugarAssertsPipelinePhase :: eraseAscriptionsPipelinePhase ::
    (procedureFilterPhases options).1 ++
    [cfgLoopElimPipelinePhase, callElimPipelinePhase, termCheckPipelinePhase,
     precondElimPipelinePhase options.effectiveContractWF, seqTotalizePipelinePhase] ++
    (procedureFilterPhases options).2 ++
    [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
     genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase]

/-- `passiveVCGenPhases` is type checking, the phases
    of `passiveVCMidPhases`, simplification, the declaration phase, then the passive VC phase
    and the phases after it. -/
theorem passiveVCGenPhases_eq (options : VerifyOptions) (moreFns : Lambda.Factory CoreLParams) :
    ∃ pfx, passiveVCGenPhases options moreFns =
      [typeCheckPipelinePhase options (moreFns := moreFns)] ++
        passiveVCMidPhases options ++ [simplifyPhase, declObligationsPipelinePhase options moreFns,
        passiveVCPipelinePhase options.vcgen pfx, betaReducePipelinePhase,
        lambdaLiftPipelinePhase moreFns] :=
  by
    rcases h : procedureFilterPhases options with ⟨f1, f2⟩
    exact ⟨_, by simp only [passiveVCGenPhases, passiveVCGenMiddle, passiveVCMidPhases, h,
      List.append_assoc, List.cons_append, List.nil_append]; rfl⟩

/-- **The type checking phase establishes `BracketPre` of every procedure** of its output, when
    the type checker's graph analyses are correct for the CFG bodies of its input
    (`Program.CFGAnalysesCorrect`). -/
theorem typeCheckPhase_bracketPre {options : VerifyOptions}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : (typeCheckPipelinePhase options factory moreFns).Runs s p s' p')
    (hana : p.CFGAnalysesCorrect) :
    EveryProc BracketPre p' := by
  obtain ⟨b, h⟩ := h
  simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase] at h
  rcases hp : Core.typeCheck options p factory moreFns with _ | prog'
  · simp only [StateT.run, ExceptT.run, hp, throw, throwThe, MonadExceptOf.throw, ExceptT.mk,
      pure, StateT.pure] at h
    cases h
  · simp only [hp, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run]
      at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    exact typeCheck_bracketPre options p prog' factory moreFns hp hana

/-- **A property every phase of a list keeps holds after a run of the list.** -/
theorem phasesRun_keeps {P : Program → Prop} :
    ∀ {L : List PipelinePhase} {s p s' p'}, (∀ φ ∈ L, PhaseKeeps φ P) →
      Specification.Analysis.PhasesRun L s p s' p' → P p → P p'
  | _, _, _, _, _, _, .nil => id
  | _, _, _, _, _, hk, .cons ⟨b, hr⟩ hrest => fun hP =>
    phasesRun_keeps (fun φ hφ => hk φ (List.mem_cons_of_mem _ hφ)) hrest
      (hk _ List.mem_cons_self _ _ ⟨_, _, b, hr⟩ hP)

/-- Erasing the type ascriptions of an expression keeps its free variables. -/
private theorem getVars_eraseAscriptions (e : Expression.Expr) :
    Lambda.LExpr.LExpr.getVars e.eraseAscriptions = Lambda.LExpr.LExpr.getVars e := by
  induction e with
  | app m f a ihf iha =>
    simp only [Lambda.LExpr.eraseAscriptions]
    split
    · rename_i hf
      match f, hf with
      | .abs _ _ (some _) (.bvar _ 0), _ => simp [iha]
    · simp [ihf, iha]
  | _ => simp_all [Lambda.LExpr.eraseAscriptions]

/-- **Erasing the type ascriptions keeps `BracketPre`**: it rewrites the expressions of
    contracts and CFG bodies only, keeping their free variables, and keeps every header and
    every block label. -/
private theorem eraseAscriptions_keeps_bracketPre :
    PhaseKeeps eraseAscriptionsPipelinePhase (EveryProc BracketPre) := by
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [eraseAscriptionsPipelinePhase, modelPreservingPipelinePhase] at h
  split at h
  · cases (Transform.ok_pair_inj h).1; exact hP
  cases (Transform.ok_pair_inj h).1
  intro q md hq
  simp only [Program.eraseAscriptions, Program.mapExprs] at hq
  obtain ⟨d, hd, hdq⟩ := List.mem_map.1 hq
  rcases d with _ | _ | _ | _ | ⟨p, md'⟩ | _ | _ <;> simp only [Decl.mapExprs, reduceCtorEq] at hdq
  cases hdq
  refine bracketPre_of_specMap (p := p)
    (m := fun lc => (lc.1, { lc.2 with expr := Lambda.LExpr.eraseAscriptions lc.2.expr }))
    (fun lc => ⟨rfl, rfl, getVars_eraseAscriptions _⟩) rfl rfl rfl ?_ (hP p _ hd)
  simp only [Procedure.mapAllExprs, Procedure.mapExprs]
  intro g' o' h'
  rcases hb : p.body with ⟨ss, o⟩ | ⟨g, o⟩ | _ <;>
    simp only [hb, Body.cfg.injEq, reduceCtorEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨g, rfl, labels_mapCmdsGuards _ _ _⟩

/-- **Desugaring `assert`s keeps `BracketPre`**: it rewrites the commands of bodies only, keeping
    every header, every contract and every block label. -/
private theorem desugarAsserts_keeps_bracketPre :
    PhaseKeeps desugarAssertsPipelinePhase (EveryProc BracketPre) := by
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [desugarAssertsPipelinePhase, desugarAssertsTransform] at h
  split at h
  · cases (Transform.ok_pair_inj h).1; exact hP
  cases (Transform.ok_pair_inj h).1
  intro q md hq
  simp only [Program.desugarAsserts, List.mem_map] at hq
  obtain ⟨d, hd, hdq⟩ := hq
  rcases d with _ | _ | _ | _ | ⟨p, md'⟩ | _ | _ <;> simp only [reduceCtorEq] at hdq
  cases hdq
  refine bracketPre_of_specMap (p := p) (m := id) (fun _ => ⟨rfl, rfl, rfl⟩) rfl
    (List.map_id _).symm (List.map_id _).symm ?_ (hP p _ hd)
  intro g' o' h'
  rcases hb : p.body with ⟨ss, o⟩ | ⟨g, o⟩ | _ <;>
    simp only [hb, Body.desugarAsserts, Body.cfg.injEq, reduceCtorEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨g, rfl, by simp [CFG.labels, List.map_map, Function.comp_def]⟩

/-- The phases of `passiveVCMidPhases` keep `BracketPre` of every procedure. -/
theorem passiveVCMidPhases_keeps (options : VerifyOptions) :
    ∀ φ ∈ passiveVCMidPhases options, PhaseKeeps φ (EveryProc BracketPre) := by
  have hf : ∀ φ ∈ (procedureFilterPhases options).1 ++ (procedureFilterPhases options).2,
      PhaseKeeps φ (EveryProc BracketPre) := by
    unfold procedureFilterPhases
    split <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] <;> rintro φ (rfl | rfl) <;> exact filter_keeps_everyProc _ _ _
  intro φ hφ
  simp only [passiveVCMidPhases, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hφ
  rcases hφ with ((((rfl | rfl | hφ) | rfl | rfl | rfl | rfl | rfl) | hφ) | rfl | rfl | rfl |
    rfl)
  · exact desugarAsserts_keeps_bracketPre
  · exact eraseAscriptions_keeps_bracketPre
  · exact hf φ (List.mem_append_left _ hφ)
  · exact cfgLoopElim_keeps_bracketPre
  · exact callElim_keeps_bracketPre
  · exact termCheck_keeps_bracketPre
  · exact precondElim_keeps_bracketPre _
  · exact seqTotalize_keeps_bracketPre
  · exact hf φ (List.mem_append_right _ hφ)
  · exact insertLoopInvariantAsserts_keeps_bracketPre
  · exact loopElim_keeps_bracketPre
  · exact genOpaqueTypeParams_keeps_bracketPre
  · exact monomorphizeFunctions_keeps_bracketPre

/-- **Every procedure the passive VC phase receives meets `BracketPre`.**  Along a run of the
    phases `passiveVCGenPhases` runs before the passive VC phase from type checking on (type
    checking from `s₀` and `p₀`, the phases of `passiveVCMidPhases`, simplification and the
    declaration phase), every procedure of the program the declaration phase returns meets
    `BracketPre`, when the factory simplification builds from its input program and state is
    well formed (`Lambda.FactoryWF`) and the type checker's graph analyses are correct for the CFG bodies of `p₀`
    (`Program.CFGAnalysesCorrect`). -/
theorem passiveVCInput_bracketPre {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {s₀ s₁ s₂ s₃ s₄ : Transform.CoreTransformState} {p₀ p₁ p₂ p₃ p₄ : Program}
    (htc : (typeCheckPipelinePhase options (moreFns := moreFns)).Runs s₀ p₀ s₁ p₁)
    (hmid : Specification.Analysis.PhasesRun (passiveVCMidPhases options) s₁ p₁ s₂ p₂)
    (hsimp : simplifyPhase.Runs s₂ p₂ s₃ p₃)
    (hwf : ∀ F s, (Simplify.programFactory p₂).run.run s₂ = (.ok F, s) → Lambda.FactoryWF F)
    (hdecl : (declObligationsPipelinePhase options moreFns).Runs s₃ p₃ s₄ p₄)
    (hana : p₀.CFGAnalysesCorrect) :
    EveryProc BracketPre p₄ :=
  let ⟨_, hs⟩ := hsimp
  let ⟨_, hd⟩ := hdecl
  declObligations_keeps_bracketPre options moreFns p₃ p₄ ⟨_, _, _, hd⟩
    (simplifyPhase_keeps_bracketPre hs hwf
      (phasesRun_keeps (passiveVCMidPhases_keeps options) hmid
        (typeCheckPhase_bracketPre htc hana)))

end -- public section

end Transport
end Core
