/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizePolyReady

/-! ## Axioms of the proof that totalization keeps `PolyReady` -/

/-- info: 'Core.Specification.Analysis.WPPipeline.seqTotalize_polyReady' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.seqTotalize_polyReady

/-- info: 'Core.SeqTotalize.programFactory_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.programFactory_run

/-- info: 'Core.SeqTotalize.evalSoundWF_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.evalSoundWF_of_rel

/-- info: 'Core.SeqTotalize.simplifyEvalSoundWF_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.SeqTotalize.simplifyEvalSoundWF_of_rel
