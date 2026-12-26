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

/-! # A declaration the pass names nothing after records no prefix

The procedure `p`, which has no contract, or the total function `h` below is renamed to `$_`,
which is not an internal name. The function `g` is renamed to an unrelated internal name that
starts with a prefix derived from `$_`: `$__prelude` (`$__pre`) next to the procedure,
`$__precondition` (`$__precond`) next to the function. The run changes the program (it adds the
check of `safeDiv`'s precondition), but names no check or lemma after `$_`. After type checking,
call elimination and termination checking, two `precondElim` phases run back to back from a
state that trusts the recorded prefixes. No declaration the run added has a name starting with
`$__pre`, `$__post`, `$__precond` or `$__body`, so none of them is recorded: the record is the
prefix of `g`'s name and `abstractTyPrefix` (`$__abs_`), and the claimed prefix `$__precond_`
of the second run is comparable with no recorded prefix. The second run takes the fast path with
no warning, in both contract modes. -/

open Core Strata

private def pgm :=
#strata
program Core;

procedure p(x : int) {
};

function h(x : int) : int { x }

function g(x : int) : int { x }

function safeDiv(x : int, y : int) : int
  requires y != 0;
{ int.safeDiv(x, y) }

#end

/-- Renames the procedure `p` to `$_` and the function `g` to `$__prelude` (`proc`), or the
    function `h` to `$_` and `g` to `$__precondition` (otherwise). -/
private def renD (proc : Bool) : Core.Decl → Core.Decl
  | .proc q md =>
    if proc && q.header.name.name == "p" then
      .proc { q with header := { q.header with name := { q.header.name with name := "$_" } } } md
    else .proc q md
  | .func f md =>
    if !proc && f.name.name == "h" then .func { f with name := ⟨"$_", ()⟩ } md
    else if f.name.name == "g" then
      .func { f with name := ⟨if proc then "$__prelude" else "$__precondition", ()⟩ } md
    else .func f md
  | d => d

private def run (proc : Bool) (b : Core.ContractWFMode) : IO Unit := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let p : Core.Program := { p with decls := p.decls.map (renD proc) }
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

known=[$__prelude, $__abs_], internal=[$__prelude], warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run true .lemmas

/--
info: [Strata.Core] Type checking succeeded.

known=[$__prelude, $__abs_], internal=[$__prelude], warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run true .procedure

/--
info: [Strata.Core] Type checking succeeded.

known=[$__precondition, $__abs_], internal=[$__precondition], warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run false .lemmas

/--
info: [Strata.Core] Type checking succeeded.

known=[$__precondition, $__abs_], internal=[$__precondition], warnings=0
-/
#guard_msgs (whitespace := lax) in
#eval run false .procedure

end
