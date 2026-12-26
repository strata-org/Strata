/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.TerminationCheckPhase
meta import Strata.Transform.PrecondElim
meta import Strata.Transform.CallElimPhase
meta import Strata.Transform.CoreTypeCheck
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # A second precondition elimination does not warn about the prefix of a lemma it named

The procedure below, whose requires clause `r` calls the partial `int.safeDiv`, is renamed to
`$_`. Precondition elimination names the well-formedness check of `r` `$__pre_r_calls_Int.SafeDiv_0`
(a lemma, or a check label of the procedure `$_$$wf`) and records `$__pre_`
(`Program.addedDeclPrefixes`), which `Lambda.precondTyVarPrefix` (`$__precond_`) does not
overlap. So a second run, which trusts the record, reports no warning. -/

open Core Strata

private def pgm :=
#strata
program Core;

procedure P(x : int, y : int)
spec {
  requires [r]: int.ge(int.safeDiv(x, y), 0);
}
{};

#end

private def renD : Core.Decl → Core.Decl
  | .proc q md => .proc { q with header := { q.header with name := ⟨"$_", ()⟩ } } md
  | d => d

private def run (b : Core.ContractWFMode) : IO Unit := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let p : Core.Program := { p with decls := p.decls.map renD }
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase, Core.callElimPipelinePhase,
      Core.termCheckPipelinePhase] s₀).toBaseIO with
  | .error e => IO.println s!"typeCheck error: {e.message}"
  | .ok (checked, s₁) =>
    match ← (Core.runTransforms checked [Core.precondElimPipelinePhase b,
        Core.precondElimPipelinePhase b] s₁).toBaseIO with
    | .error e => IO.println s!"precondElim error: {e.message}"
    | .ok (out, st) =>
      IO.println s!"known={out.knownIdentPrefixes}, internal={out.internalNames}, \
        covered={out.identPrefixesCovered}, warnings={st.warnings.size}"

/--
info: [Strata.Core] Type checking succeeded.

known=[$__pre_, $__abs_], internal=[$__pre_r_calls_Int.SafeDiv_0,
  $__pre_r_calls_Int.SafeDiv_0_1], covered=true, warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run .lemmas

/--
info: [Strata.Core] Type checking succeeded.

known=[$__pre_, $__abs_], internal=[$__pre_r_calls_Int.SafeDiv_0,
  $__pre_r_calls_Int.SafeDiv_0_1], covered=true, warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run .procedure

end
