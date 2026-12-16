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
meta import Strata.DL.Lambda.LExprRenameOps
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Termination checking of a recursive function named `$_` records the prefix of its lemma

The recursive function below is renamed to `$_`, which is not an internal name. After type
checking and call elimination the program has no internal name and its identifier prefixes are
covered. `termCheck` names the termination lemma of `$_` as `$__terminates_0`, an internal
name, and records its prefix `$__terminates_` (`Program.addedDeclPrefixes`), so the output's
prefixes are covered (`identPrefixesCovered = true`). -/

open Core Strata

private def pgm :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };

rec function ilen (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, ilen(MyList..tl(xs)))
};
#end

private def ren (n : String) : String := if n == "ilen" then "$_" else n

private def renF (f : Core.Function) : Core.Function :=
  { f with name := ⟨ren f.name.name, ()⟩,
           body := f.body.map (Lambda.LExpr.renameOpNodes fun o _ => ⟨ren o.name, ()⟩) }

private def renD : Core.Decl → Core.Decl
  | .recFuncBlock fs md => .recFuncBlock (fs.map renF) md
  | .func f md => .func (renF f) md
  | d => d

private def run : IO Unit := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let p : Core.Program := { p with decls := p.decls.map renD }
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase, Core.callElimPipelinePhase]
      s₀).toBaseIO with
  | .error e => IO.println s!"typeCheck error: {e.message}"
  | .ok (checked, s₁) =>
    IO.println s!"input: internal={checked.internalNames}, covered={checked.identPrefixesCovered}"
    match ← (Core.runTransforms checked [Core.termCheckPipelinePhase] s₁).toBaseIO with
    | .error e => IO.println s!"termCheck error: {e.message}"
    | .ok (out, _) =>
      IO.println s!"output: internal={out.internalNames}, covered={out.identPrefixesCovered}"

/--
info: [Strata.Core] Type checking succeeded.

input: internal=[], covered=true
output: internal=[$__terminates_0], covered=true
-/
#guard_msgs (whitespace := lax) in
#eval run

end
