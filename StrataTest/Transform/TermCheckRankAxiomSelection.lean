/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.TerminationCheckPhase
meta import Strata.Transform.CallElimPhase
meta import Strata.Transform.CoreTypeCheck
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Termination checking selects rank axioms by datatype name

The rank function of `A` is `A..adtRank`, a prefix of the name `A..adtRankX..adtRank` of the
rank function of the polymorphic datatype `A..adtRankX`. The lemma of `f`, which decreases on an
`A`, takes the rank axioms of `A` only, so it has no free type variable, and the output of
`termCheck` type checks. -/

open Core Strata

private def pgm :=
#strata
program Core;

datatype A { MkA() };
datatype A..adtRankX (b : Type) { LeafX(), NodeX(sub: A..adtRankX b) };

rec function f (@[cases] x : A, z : A..adtRankX int) : int
{
  g(z)
}
function g<b> (@[cases] y : A..adtRankX b) : int
{
  if A..adtRankX..isLeafX(y) then 0 else g(A..adtRankX..sub(y))
};
#end

private def run : IO Unit := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase, Core.callElimPipelinePhase]
      s₀).toBaseIO with
  | .error e => IO.println s!"typeCheck error: {e.message}"
  | .ok (checked, s₁) =>
    match ← (Core.runTransforms checked [Core.termCheckPipelinePhase] s₁).toBaseIO with
    | .error e => IO.println s!"termCheck error: {e.message}"
    | .ok (out, _) =>
      for d in out.decls do
        if let .lemma l _ := d then
          IO.println s!"lemma {l.name} typeArgs={l.typeArgs} \
            annotTyVars={(Lambda.annotTyVars l.e).eraseDups}"
      match ← (Core.runTransforms out [Core.typeCheckPipelinePhase] s₀).toBaseIO with
      | .error e => IO.println s!"output type check error: {e.message}"
      | .ok _ => IO.println "output type checks"

/--
info: [Strata.Core] Type checking succeeded.

lemma f_terminates_0 typeArgs=[] annotTyVars=[]
lemma g_terminates_0 typeArgs=[b] annotTyVars=[b]
[Strata.Core] Type checking succeeded.

output type checks
-/
#guard_msgs (whitespace := lax) in
#eval run

end
