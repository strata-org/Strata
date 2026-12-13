/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.PrecondElim

meta section

/-! # The type variables precondition elimination names give a declaration no prefix

The procedure `P<t>(x : t)` asserts `ph(x)`, where `ph<a, b>(x : a)` requires
`forall y : b :: k(y)`: the call does not determine `b`, so precondition elimination names it
with a type variable `$__precond_1` (`Lambda.precondTyVarPrefix`), and records that prefix. Next
to it is nothing (the control), a procedure `$_` without a contract, or an uninterpreted function
`$_`; `$_` is not an internal name, and the run names no lemma, procedure or check after it. Two
`precondElim` phases run back to back from a state that trusts the recorded prefixes. The type
variable is an internal name the run added that starts with `$__pre` and `$__precond`, the
prefixes derived from `$_`, but it names no declaration the run added, so neither is recorded:
in all three programs the record is `$__precond_` and `abstractTyPrefix` (`$__abs_`). The second
run warns about `$__precond_` alone, which the first run did name a type variable with. -/

open Core Strata Lambda

/-- `k<c>(z : c) : bool`, uninterpreted. -/
private def kFunc : Core.Function :=
  { name := ⟨"k", ()⟩
    typeArgs := ["c"]
    inputs := [(⟨"z", ()⟩, .ftvar "c")]
    output := .bool }

/-- `ph<a, b>(x : a) : bool`, uninterpreted, requires `forall y : b :: k(y)`. -/
private def phFunc : Core.Function :=
  { name := ⟨"ph", ()⟩
    typeArgs := ["a", "b"]
    inputs := [(⟨"x", ()⟩, .ftvar "a")]
    output := .bool
    preconditions :=
      [⟨LExpr.all Core.coreLoc "y" (some (.ftvar "b"))
          (.app Core.coreLoc (.op Core.coreLoc ⟨"k", ()⟩ (some (.arrow (.ftvar "b") .bool)))
            (.bvar Core.coreLoc 0)), Core.coreLoc⟩] }

/-- No declaration (`none`), a procedure `$_(x : int)` with no contract and an empty body
    (`some true`), or an uninterpreted function `$_(x : int) : int` (`some false`). -/
private def dollarDecl : Option Bool → List Core.Decl
  | none => []
  | some true => [
    .proc { header := { name := ⟨"$_", ()⟩, typeArgs := [], inputs := [(⟨"x", ()⟩, .int)],
                        outputs := [] }
            spec := { preconditions := [], postconditions := [] }
            body := .structured [] false } .empty]
  | some false => [
    .func { name := ⟨"$_", ()⟩, typeArgs := [], inputs := [(⟨"x", ()⟩, .int)], output := .int }
      .empty]

/-- `k`, `ph`, `dollarDecl proc` and `procedure P<t>(x : t)` asserting `ph(x)`. -/
private def pgm (proc : Option Bool) : Core.Program :=
  let callPh := LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"ph", ()⟩ none)
    [.fvar Core.coreLoc ⟨"x", ()⟩ (some (LMonoTy.ftvar "t"))]
  { decls := [.func kFunc .empty, .func phFunc .empty] ++ dollarDecl proc ++ [
    .proc { header := { name := ⟨"P", ()⟩, typeArgs := ["t"], inputs := [(⟨"x", ()⟩, .ftvar "t")],
                        outputs := [] }
            spec := { preconditions := [], postconditions := [] }
            body := .structured [Core.Statement.assert "callPh" callPh .empty] false }
      .empty] }

private def run (proc : Option Bool) (b : Core.ContractWFMode) : IO Unit := do
  let s₀ := { Core.Transform.CoreTransformState.emp with
    factory := Core.Factory, identPrefixesTrusted := true }
  match ← (Core.runTransforms (pgm proc)
      [Core.precondElimPipelinePhase b, Core.precondElimPipelinePhase b] s₀).toBaseIO with
  | .error e => IO.println s!"precondElim error: {e.message}"
  | .ok (out, st) =>
    IO.println s!"known={out.knownIdentPrefixes}, internal={out.internalNames}, \
      warnings={st.warnings.size}"

/--
info: known=[$__precond_, $__abs_], internal=[$__precond_1], warnings=1
-/
#guard_msgs in
#eval run none .lemmas

/--
info: known=[$__precond_, $__abs_], internal=[$__precond_1], warnings=1
-/
#guard_msgs in
#eval run none .procedure

/--
info: known=[$__precond_, $__abs_], internal=[$__precond_1], warnings=1
-/
#guard_msgs in
#eval run (some true) .lemmas

/--
info: known=[$__precond_, $__abs_], internal=[$__precond_1], warnings=1
-/
#guard_msgs in
#eval run (some true) .procedure

/--
info: known=[$__precond_, $__abs_], internal=[$__precond_1], warnings=1
-/
#guard_msgs in
#eval run (some false) .lemmas

/--
info: known=[$__precond_, $__abs_], internal=[$__precond_1], warnings=1
-/
#guard_msgs in
#eval run (some false) .procedure

end
