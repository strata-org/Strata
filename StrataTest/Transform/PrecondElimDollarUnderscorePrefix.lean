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
meta import Strata.DL.Lambda.LExprRenameOps
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Precondition elimination for a function named `$_` records the prefix of its lemma

The function below, whose body calls the partial `int.safeMod`, is renamed to `$_`, which is
not an internal name. After type checking, call elimination and termination checking the
program has no internal name and its identifier prefixes are covered. In both contract modes
`precondElim` names the well-formedness lemma of the body of `$_` as
`$__body_calls_Int.SafeMod_0`, an internal name, and records its prefix `$__body_`
(`Program.addedDeclPrefixes`), so the output's prefixes are covered
(`identPrefixesCovered = true`). -/

open Core Strata

private def pgm :=
#strata
program Core;

function safeMod(x : int, y : int) : int
  requires y != 0;
{ int.safeMod(x, y) }

#end

private def ren (n : String) : String := if n == "safeMod" then "$_" else n

private def renF (f : Core.Function) : Core.Function :=
  { f with name := ⟨ren f.name.name, ()⟩,
           body := f.body.map (Lambda.LExpr.renameOpNodes (T := Core.CoreLParams)
             fun o _ => ⟨ren o.name, ()⟩) }

private def renD : Core.Decl → Core.Decl
  | .recFuncBlock fs md => .recFuncBlock (fs.map renF) md
  | .func f md => .func (renF f) md
  | d => d

private def run (b : Core.ContractWFMode) : IO Unit := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let p : Core.Program := { p with decls := p.decls.map renD }
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase, Core.callElimPipelinePhase,
      Core.termCheckPipelinePhase] s₀).toBaseIO with
  | .error e => IO.println s!"typeCheck error: {e.message}"
  | .ok (checked, s₁) =>
    IO.println s!"input: internal={checked.internalNames}, covered={checked.identPrefixesCovered}"
    match ← (Core.runTransforms checked [Core.precondElimPipelinePhase b] s₁).toBaseIO with
    | .error e => IO.println s!"precondElim error: {e.message}"
    | .ok (out, _) =>
      IO.println s!"output: internal={out.internalNames}, covered={out.identPrefixesCovered}"

/--
info: [Strata.Core] Type checking succeeded.

input: internal=[], covered=true
output: internal=[$__body_calls_Int.SafeMod_0], covered=true
-/
#guard_msgs (whitespace := lax) in
#eval run .lemmas

/--
info: [Strata.Core] Type checking succeeded.

input: internal=[], covered=true
output: internal=[$__body_calls_Int.SafeMod_0], covered=true
-/
#guard_msgs (whitespace := lax) in
#eval run .procedure

end
