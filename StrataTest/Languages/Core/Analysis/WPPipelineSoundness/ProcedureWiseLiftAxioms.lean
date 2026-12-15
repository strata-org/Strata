/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Core.ProcedureProps

/-! ## Axioms of the lifting of procedure-wise phases -/

/-- info: 'Core.Specification.Analysis.WPPipeline.procedureWiseLift_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.procedureWiseLift_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.ProcedureWise.shift_id_of_std' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.ProcedureWise.shift_id_of_std

/-- info: 'Core.Specification.Analysis.WPPipeline.triple_wrap_of_overapprox' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.triple_wrap_of_overapprox

/-- info: 'Core.Logic.blockInitEnvWF_wrap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.blockInitEnvWF_wrap

/-- info: 'Imperative.wrap_prefixE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.wrap_prefixE

/-- info: 'Imperative.wrap_doneE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Imperative.wrap_doneE

/-- info: 'Core.Logic.callFree_wrap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Logic.callFree_wrap

/-- info: 'Core.instantiateTypes_noCalls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.instantiateTypes_noCalls
