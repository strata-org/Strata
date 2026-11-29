/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Obligation extraction with back-links: parameters named like a constant

`extractVerifiedObligations` gives the verifier the obligations `extractObligations`
extracts, and attaches the back-link of the linked extraction to every obligation both
extractions extract alike. Both refuse a program with a parameter named like a function or
constant (`ObligationExtraction.varsNotFunctionsError`); on the program with such parameters
renamed apart (`ObligationExtraction.separated`, as the pipeline's last phase
`separateVarNames` does), the obligation of a parameter `c` next to a constant `c` carries a
back-link, and it is checked on the renamed parameter, so a property of the constant is not
mistaken for one of the parameter. -/

namespace ShadowingParamExtractionTest

open Core
open Strata

/-- The Core program of a parsed Strata program. -/
private def translate (t : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram t)).fst

/-- A constant `c` equal to `1`, a procedure `P` whose parameter is also named `c`, and a
    procedure `Q` whose parameter `x` names nothing else. -/
private def shadowPgm :=
#strata
program Core;
const c : int;
axiom [c_one]: c == 1;
procedure P (c : int)
{
  assert [pc]: c == 1;
};
procedure Q (x : int)
{
  assert [qx]: x == 1;
};
#end

/-- A procedure without parameters. -/
private def plainPgm :=
#strata
program Core;
procedure R ()
{
  var y : int := 1;
  assert [ry]: y == 1;
};
#end

/-- A procedure that still carries a precondition. -/
private def contractPgm :=
#strata
program Core;
procedure S (x : int)
spec {
  requires [s_pre]: x == 1;
} {
  assert [sx]: x == 1;
};
#end

/-- The label of each extracted obligation and whether it carries a back-link, or the
    extraction's error. -/
private def linkFlags (p : Program) : List (String × Bool) ⊕ String :=
  match extractVerifiedObligations p with
  | .ok arr => .inl (arr.map fun (ob, l) => (ob.label, l.isSome)).toList
  | .error e => .inr e

-- Both extractions refuse `P`'s parameter named like the constant.
#guard linkFlags (translate shadowPgm) == .inr ObligationExtraction.varsNotFunctionsError
#guard ObligationExtraction.extractObligations (translate shadowPgm) matches .error _

-- With `P`'s parameter renamed apart from the constant, `P`'s obligation carries a back-link,
-- as `Q`'s does.
#guard linkFlags (ObligationExtraction.separated (translate shadowPgm)) ==
  .inl [("pc", true), ("qx", true)]

-- The obligations are those `extractObligations` extracts.
#guard match extractVerifiedObligations (ObligationExtraction.separated (translate shadowPgm)),
    ObligationExtraction.extractObligations
      (ObligationExtraction.separated (translate shadowPgm)) with
  | .ok arr, .ok obs => (arr.map (·.1.obligation)).toList == (obs.map (·.obligation)).toList
  | _, _ => false

-- Without parameters every obligation carries its back-link, and the obligations are those of
-- the linked extraction.
#guard linkFlags (translate plainPgm) == .inl [("ry", true)]
#guard match extractVerifiedObligations (translate plainPgm),
    ObligationExtraction.extractLinkedObligations (translate plainPgm) with
  | .ok arr, .ok linked => (arr.map (·.1.obligation)).toList == (linked.map (·.1.obligation)).toList
  | _, _ => false

-- A procedure with a contract is rejected, as `extractObligations` rejects it.
#guard match extractVerifiedObligations (translate contractPgm) with
  | .error e => e.startsWith "ObligationExtraction: procedure 'S' still carries a requires"
  | .ok _ => false

/-- A pipeline that runs `simplify` in place of symbolic evaluation, so procedures keep their
    parameters up to obligation extraction. -/
private def withoutSymbolicEval : Option (Core.ValidatedPipeline Core.ProgramFactSet.empty) := do
  let ho ← Core.assertPhaseFor (Core.assertPhaseName .hasObligationForm)
  let pc ← Core.assertPhaseFor (Core.assertPhaseName .noProcedureContracts)
  let entry ← [.noCFGBodies, .noCalls, .noLoops, .staticSingleAssignment, .noNondetGuards].mapM
    (fun f => Core.assertPhaseFor (Core.assertPhaseName f))
  (Core.validatePipeline
    (entry ++ [Core.passTermCheck, Core.passPrecondElim, Core.passGenOpaqueTypeParams,
      Core.passTypeCheck .quiet, Core.passMonomorphizeFunctions, Core.passSimplify] ++
     [ho, pc, Core.passFunctionInlining, Core.passBetaReduce])).toOption

/-! The verifier accepts a parameter named like a constant: the back end renames it apart
before it extracts (`ObligationExtraction.separated`), so `P`'s assertion is checked on its
parameter, which may differ from `1`, not on the constant. -/

/--
info:
Obligation: pc
Property: assert
Result: ❌ fail

Obligation: qx
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify shadowPgm (options := Core.VerifyOptions.quiet)
  (pipeline := withoutSymbolicEval)

end ShadowingParamExtractionTest
