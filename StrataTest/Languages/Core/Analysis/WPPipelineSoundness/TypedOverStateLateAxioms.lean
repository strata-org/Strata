/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.Assembly
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStateLate
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeparateVarNamesTyping
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTyping
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypeCheckTyping
import Strata.Languages.Core.Analysis.WPPipelineSoundness.EraseAscriptionsTyping
import Strata.DL.Lambda.LExprWFProps

/-! ## Axioms of type checking and the late phases that keep programs well typed over the state -/

/-- info: 'Core.Specification.Analysis.WPPipeline.contextualRewrite_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.contextualRewrite_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.betaReduce_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.betaReduce_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.nondetElim_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.nondetElim_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.separateVarNames_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.separateVarNames_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.programWellTyped_renameDecl_closed'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.programWellTyped_renameDecl_closed

/-- info: 'Core.Specification.Analysis.WPPipeline.Inv.closedTyped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.Inv.closedTyped

/-- info: 'Core.Specification.Analysis.WPPipeline.closeProcs_nil' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.closeProcs_nil

/-- info: 'Core.Specification.Analysis.WPPipeline.mem_closeProcs_proc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.mem_closeProcs_proc

/-- info: 'Core.Specification.Analysis.WPPipeline.programNamesOfKind_closeProcs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.programNamesOfKind_closeProcs

/-- info: 'Core.Specification.Analysis.WPPipeline.closeProcs_bodyRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.closeProcs_bodyRel

/-- info: 'Core.Specification.Analysis.WPPipeline.typeCheck_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.typeCheck_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.eraseAscriptions_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.eraseAscriptions_typedOverState

/-- info: 'Core.Specification.Analysis.WPPipeline.eraseAscriptionsPipelinePhase_preservesWellTyped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.eraseAscriptionsPipelinePhase_preservesWellTyped

/-- info: 'Core.SimplifyTyping.simplify_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SimplifyTyping.simplify_typedOverState


/-- info: 'Core.BetaReduce.programWellTyped_betaReduce' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.BetaReduce.programWellTyped_betaReduce

/-- info: 'Core.ContextualRewrite.contextualRewritePhase_bodyRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.ContextualRewrite.contextualRewritePhase_bodyRel

/-- info: 'Core.Specification.Analysis.WPPipeline.programFactory_run_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.programFactory_run_eq

/-- info: 'Lambda.LExpr.binderAnnotations_betaReduceRedexesWith_subset' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lambda.LExpr.binderAnnotations_betaReduceRedexesWith_subset

/-- info: 'Lambda.LExpr.opAnnots_betaReduceRedexesWith_subset' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lambda.LExpr.opAnnots_betaReduceRedexesWith_subset

/-- info: 'Lambda.LExpr.getConsts_betaReduceRedexesWith_subset' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lambda.LExpr.getConsts_betaReduceRedexesWith_subset

/-- info: 'Lambda.exprAnnotTys_betaReduceRedexesWith_subset' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lambda.exprAnnotTys_betaReduceRedexesWith_subset
