/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplificationFoldSound
public import Strata.Transform.EqualitySimplificationSubstSound
public import Strata.Transform.EqualitySimplificationAssumeSound
import all Strata.Transform.Simplify.FoldFactory

/-! # Equality simplification keeps failures, from conditions on the run's factory

`equalitySimplificationPhase_failsE` takes the soundness of the phase's two expression-level
steps as hypotheses: rewriting a goal (`RewriteSound`) and learning an assumption
(`AssumeSound`), both with the folding factory of the run. This discharges both for a run over
a factory `F0` with every runtime factory over it, from conditions on `F0` and from the
regular-expression rule keeping meaning in the model (`hre`). The conditions on `F0` are proved
for `Core.Factory`; for the factory a run computes from a program they stay premises. The
theorem is vacuous for mainline's `factoryInterp`, which interprets `regex` as `Unit`, and no
model on mainline discharges `hre` yet.

Key theorems: `equalitySimplificationPhase_failsE_of`.
-/

namespace Core.EqualitySimplification

public section

open Lambda Imperative Imperative.BigStep Imperative.BigStep.GoalRewrite Core.FoldAxioms

/-- **Equality simplification keeps the failures of each body**, for every runtime factory
    `Fs` over the factory `F0` the run computes, when `F0` meets the conditions of evaluator
    soundness, has evaluators that do not read free-variable annotations, holds Core's
    connectives under their names and has Core's bitvector `and`s, and when the
    regular-expression rule of the run's folding factory relates under every covering
    annotation (`hre`). The rest is as in `equalitySimplificationPhase_failsE`, whose
    expression-level hypotheses this discharges.

    The theorem is vacuous for mainline's `factoryInterp`, which interprets the `regex` sort as
    `Unit`. `Core.Model` leaves the regex carrier open, but no model on mainline discharges
    `hre` yet. -/
theorem equalitySimplificationPhase_failsE_of {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.equalitySimplificationPhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression} {ss : Statements}
    (hq : Decl.proc q md ∈ program.decls) (hb : q.body = .structured ss opq) :
    ∃ F0 s1, (Simplify.programFactory program).run s = (.ok F0, s1) ∧
    ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
      Decl.proc { q with body := .structured (rewriteBody (runCtx program F0) pre q ss) opq } md ∈
        out.decls ∧
      ∀ {Fs : Expression.Factory}, Fs.factory = F0 → Lambda.FactoryG.EvalSoundWF F0 →
        Lambda.FactoryG.EvalAnnotates F0 → ConnNames F0 → BvAndOps F0 →
        RuleRelUntyped (AnnRel Fs.model.tcInterp Fs.model.opInterp)
          (OpsConsistentR (runCtx program F0).foldFactory) inRegexRule →
        WellFormedSemanticEvalBool (P := Expression) Fs → Block.noLoops ss = true →
        CmdsOk (CmdOps (runCtx program F0).foldFactory) ss →
        AxiomsOps (runCtx program F0).foldFactory pre → AxiomsTyped pre →
        ∀ {σ₀ σ : SemanticStore Expression}, WellFormedStore σ₀ Fs → AxiomsHold Fs pre σ₀ →
        WellFormedStore σ Fs →
        (∀ x, x ∉ q.header.inputs.keys ++ q.header.outputs.keys → σ₀ x = σ x) →
        FailuresKept Fs ss (rewriteBody (runCtx program F0) pre q ss) σ := by
  obtain ⟨F0, s1, hF, pre, hpre, hm, hk⟩ := equalitySimplificationPhase_failsE h hq hb
  refine ⟨F0, s1, hF, pre, hpre, hm, fun {Fs} hFs hlaws hEA hcn hbv hre hWB => ?_⟩
  have hrw := rewriteSound_of_foldSound (foldSound_runCtx program hFs hlaws hEA hcn hbv hre)
  subst hFs
  exact hk hWB hrw (assumeSound_of (connFactory_of_names (connNames_withoutInline _ hcn))
    (Simplify.Interp.withoutInline _ Fs.model).interpConsistent)

end -- public section

end Core.EqualitySimplification
