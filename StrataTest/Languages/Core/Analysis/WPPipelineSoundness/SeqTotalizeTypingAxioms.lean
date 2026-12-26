/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyping

/-! ## Axioms of the typing of `seqTotalize` -/

/-- info: 'Core.TypeSpec.ProcWellTyped.exprMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.TypeSpec.ProcWellTyped.exprMap

/-- info: 'Core.TypeSpec.FuncWellTyped.exprMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.TypeSpec.FuncWellTyped.exprMap

/-- info: 'Core.SeqTotalize.ExprWellTyped.tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.ExprWellTyped.tot

/-- info: 'Core.SeqTotalize.DeclWellTyped.exprMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.DeclWellTyped.exprMap

/-- info: 'Core.SeqTotalize.programWellTyped_exprMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.programWellTyped_exprMap

/-- info: 'Core.SeqTotalize.programWellTyped_tot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.programWellTyped_tot

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_typedOverState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_typedOverState

/-- info: 'Core.SeqTotalize.mapAllExprs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.mapAllExprs_eq
