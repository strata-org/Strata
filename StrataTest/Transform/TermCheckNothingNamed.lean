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

/-! # A function termination checking names no lemma after records no prefix

The non-recursive function `h` below is renamed to `$_`, which is not an internal name. Next to
it the recursive function `ilen` gets a termination lemma, so the run changes the program, but no
lemma is named after `$_`. The function `g` is renamed to `$__terminatesAt`, an unrelated
internal name that starts with `$__terminates`, the prefix derived from `$_`. After type checking
and call elimination, `termCheck` runs. No declaration it added has a name starting with
`$__terminates`, so it is not recorded: the record holds the prefix of `g`'s name, the claimed
prefix `$__termty` and `abstractTyPrefix` (`$__abs_`). -/

open Core Strata

private def pgm :=
#strata
program Core;

datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };

rec function ilen (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, ilen(MyList..tl(xs)))
};

function h(x : int) : int { x }

function g(x : int) : int { x }
#end

private def renD : Core.Decl → Core.Decl
  | .func f md =>
    if f.name.name == "h" then .func { f with name := ⟨"$_", ()⟩ } md
    else if f.name.name == "g" then .func { f with name := ⟨"$__terminatesAt", ()⟩ } md
    else .func f md
  | d => d

private def run : IO Unit := do
  let p := (TransM.run Inhabited.default (translateProgram pgm)).fst
  let p : Core.Program := { p with decls := p.decls.map renD }
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms p [Core.typeCheckPipelinePhase, Core.callElimPipelinePhase]
      s₀).toBaseIO with
  | .error e => IO.println s!"typeCheck error: {e.message}"
  | .ok (checked, s₁) =>
    match ← (Core.runTransforms checked [Core.termCheckPipelinePhase] s₁).toBaseIO with
    | .error e => IO.println s!"termCheck error: {e.message}"
    | .ok (out, _) =>
      IO.println s!"known={out.knownIdentPrefixes}, internal={out.internalNames}"

/--
info: [Strata.Core] Type checking succeeded.

known=[$__terminatesAt, $__termty, $__abs_], internal=[$__terminatesAt]
-/
#guard_msgs (whitespace := lax) in
#eval run

end
