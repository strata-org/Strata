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

/-! # A second precondition elimination takes the fast path without a warning

The opaque type below is renamed to `$_`, which is not an internal name. After type checking,
call elimination and termination checking, two `precondElim` phases run back to back from a
state that trusts the recorded prefixes. The record holds `abstractTyPrefix` (`$__abs_`) and no
prefix derived from the type `$_`: the pass derives prefixes only from the names of procedures,
functions, lemmas and in-out parameters, after which it names its checks and lemmas, and those
it names after `safeDiv` are not internal. So the claimed prefix `$__precond_` of the second run
is comparable with no recorded prefix, and the second run takes the fast path with no warning,
in both contract modes. -/

open Core Strata

private def pgm :=
#strata
program Core;

type T;

function safeDiv(x : int, y : int) : int
  requires y != 0;
{ int.safeDiv(x, y) }

#end

private def renD : Core.Decl → Core.Decl
  | .type (.con tc) md =>
    .type (.con { tc with name := if tc.name == "T" then "$_" else tc.name }) md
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
        Core.precondElimPipelinePhase b]
        { s₁ with identPrefixesTrusted := true, warnings := #[] }).toBaseIO with
    | .error e => IO.println s!"precondElim error: {e.message}"
    | .ok (out, st) =>
      IO.println s!"known={out.knownIdentPrefixes}, internal={out.internalNames}, \
        warnings={st.warnings.size}"

/--
info: [Strata.Core] Type checking succeeded.

known=[$__abs_], internal=[], warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run .lemmas

/--
info: [Strata.Core] Type checking succeeded.

known=[$__abs_], internal=[], warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run .procedure

end
