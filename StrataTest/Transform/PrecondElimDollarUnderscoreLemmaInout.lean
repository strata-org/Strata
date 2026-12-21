/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.TerminationCheckPhase
meta import Strata.Transform.CallElimPhase
meta import Strata.Transform.PrecondElim
meta import Strata.Transform.CoreTypeCheck
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # Precondition elimination records the prefixes it derives from a lemma or an in-out
parameter named `$_`

The lemma `L` is renamed to `$_` and the in-out parameter `x` of `test` to `$_`. The name `$_` is
not internal, so after type checking and call elimination the program has no internal name and
no recorded prefix. `precondElim` derives `$__calls_Int.SafeMod_0` from the lemma's name (its
well-formedness labels `{name}_calls_{f}_{i}`) and, in `.procedure` mode, `$__old` from the
in-out parameter (the input `{x}_old` of `test$$wf`). Both are internal, and the run records
their prefixes (`Program.addedDeclPrefixes`), so every internal name of the output starts with a
recorded prefix (`unrecorded` is empty). -/

open Core Strata

private def pgm :=
#strata
program Core;

lemma [L]: int.ge(int.safeMod(1, 1), 0);

procedure test(inout x : int)
spec {
  requires int.ge(int.safeMod(1, x), 0);
}
{
};
#end

private def rx (x : Core.Expression.Ident) : Core.Expression.Ident :=
  if x.name == "x" then ⟨"$_", ()⟩ else x

private def rsig (s : ListMap Core.Expression.Ident Lambda.LMonoTy) :
    ListMap Core.Expression.Ident Lambda.LMonoTy :=
  s.map fun p => (rx p.1, p.2)

private def rc (c : Core.Procedure.Check) : Core.Procedure.Check :=
  { c with expr := Lambda.LExpr.substFvar c.expr ⟨"x", ()⟩ (.read default ⟨"$_", ()⟩ (some .int)) }

private def renD : Core.Decl → Core.Decl
  | .lemma l md => if l.name == "L" then .lemma { l with name := "$_" } md else .lemma l md
  | .proc q md => .proc { q with
      header := { q.header with inputs := rsig q.header.inputs, outputs := rsig q.header.outputs },
      spec := { q.spec with preconditions := q.spec.preconditions.map fun p => (p.1, rc p.2) } } md
  | d => d

private def recorded (q : Core.Program) (x : String) : Bool :=
  q.knownIdentPrefixes.any fun l =>
    x.startsWith l && (l == Strata.Name.internalPrefixOf x || !l.toList.contains '@')

private def report (tag : String) (q : Core.Program) : IO Unit :=
  IO.println s!"{tag}: internal={q.internalNames}, known={q.knownIdentPrefixes}, \
    unrecorded={q.internalNames.filter fun x => !recorded q x}"

private def run (b : Core.ContractWFMode) : IO Unit := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let p : Core.Program := { p with decls := p.decls.map renD }
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase, Core.callElimPipelinePhase]
      s₀).toBaseIO with
  | .error e => IO.println s!"typeCheck error: {e.message}"
  | .ok (checked, s₁) =>
    report "input" checked
    match ← (Core.runTransforms checked [Core.termCheckPipelinePhase] s₁).toBaseIO with
    | .error e => IO.println s!"termCheck error: {e.message}"
    | .ok (tc, s₂) =>
      report "termCheck" tc
      match ← (Core.runTransforms tc [Core.precondElimPipelinePhase b] s₂).toBaseIO with
      | .error e => IO.println s!"precondElim error: {e.message}"
      | .ok (out, _) => report "precondElim" out

/--
info: [Strata.Core] Type checking succeeded.

input: internal=[], known=[], unrecorded=[]
termCheck: internal=[], known=[$__abs_], unrecorded=[]
precondElim: internal=[$__calls_Int.SafeMod_0], known=[$__calls_, $__abs_], unrecorded=[]
-/
#guard_msgs (whitespace := lax) in
#eval run .lemmas
/--
info: [Strata.Core] Type checking succeeded.

input: internal=[], known=[], unrecorded=[]
termCheck: internal=[], known=[$__abs_], unrecorded=[]
precondElim: internal=[$__old, $__calls_Int.SafeMod_0], known=[$__calls_, $__old, $__abs_],
  unrecorded=[]
-/
#guard_msgs (whitespace := lax) in
#eval run .procedure

end
