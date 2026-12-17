/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopPhaseInv
import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimPolyReady

/-! The obligations of the loop phases rest on the standard axioms only. -/

open Core.Specification.Analysis.WPPipeline

/--
info: 'Core.Specification.Analysis.WPPipeline.InsertLoopPhase.insertLoopInvariantAsserts_holds'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InsertLoopPhase.insertLoopInvariantAsserts_holds

/--
info: 'Core.Specification.Analysis.WPPipeline.LoopElim.loopElim_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LoopElim.loopElim_holds
