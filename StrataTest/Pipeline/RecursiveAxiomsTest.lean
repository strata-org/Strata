/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Transform.RecursiveFunctionAxioms
import StrataDDM.Integration.Lean.HashCommands

/-! # Recursive-function axioms without symbolic evaluation

A pipeline that runs `simplify` in place of symbolic evaluation must still give the
solver the per-constructor axioms of a recursive `@[cases]` function, which symbolic
evaluation would have generated. Without them, an assertion about the function on a
symbolic argument fails with a spurious counterexample. -/

meta section

namespace Strata.RecursiveAxiomsTest

private def recPgm :=
#strata
program Core;
datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };
rec function listLen (@[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then 0 else int.add(1, listLen(IntList..tl(xs)))
};
procedure L2 (xs : IntList)
{
  assume IntList..isCons(xs);
  assert [l2]: listLen(xs) == int.add(1, listLen(IntList..tl(xs)));
};
#end

/-- The pipeline a front end uses when every body is already in obligation form:
    `simplify` where the default order runs symbolic evaluation, optionally followed by
    `recursiveAxioms`. With `beforeMono`, `recursiveAxioms` runs before
    `monomorphizeFunctions` instead, so it sees polymorphic functions. -/
private def withoutSymbolicEval (axioms : Bool)
    (axiomOptions : Core.VerifyOptions := Core.VerifyOptions.default)
    (beforeMono : Bool := false) :
    Option (Core.ValidatedPipeline Core.ProgramFactSet.empty) := do
  let ho ← Core.assertPhaseFor (Core.assertPhaseName .hasObligationForm)
  let pc ← Core.assertPhaseFor (Core.assertPhaseName .noProcedureContracts)
  let entry ← [.noCFGBodies, .noCalls, .noLoops, .staticSingleAssignment, .noNondetGuards].mapM
    (fun f => Core.assertPhaseFor (Core.assertPhaseName f))
  let ax := if axioms then [Core.passRecursiveAxioms axiomOptions] else []
  (Core.validatePipeline
    (entry ++ [Core.passTypeCheck .quiet, Core.passTermCheck, Core.passPrecondElim,
      Core.passGenOpaqueTypeParams] ++ (if beforeMono then ax else []) ++
     [Core.passMonomorphizeFunctions, Core.passSimplify] ++ (if beforeMono then [] else ax) ++
     [ho, pc, Core.passFunctionInlining, Core.passBetaReduce, Core.passLambdaLift])).toOption

/-- The phase names of `withoutSymbolicEval axioms`, or why it does not compose. -/
private def phaseNames (axioms : Bool) (beforeMono : Bool := false) : String :=
  match withoutSymbolicEval axioms (beforeMono := beforeMono) with
  | some vp => ", ".intercalate (vp.phases.map (·.phase.name))
  | none => "does not compose"

/-- info: "assertNoCFGBodies, assertNoCalls, assertNoLoops, assertStaticSingleAssignment, assertNoNondetGuards, typeCheck, termCheck, precondElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, recursiveAxioms, assertHasObligationForm, assertNoProcedureContracts, functionInlining, betaReduce, lambdaLift" -/
#guard_msgs in
#eval phaseNames true

/-- info: "assertNoCFGBodies, assertNoCalls, assertNoLoops, assertStaticSingleAssignment, assertNoNondetGuards, typeCheck, termCheck, precondElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, assertHasObligationForm, assertNoProcedureContracts, functionInlining, betaReduce, lambdaLift" -/
#guard_msgs in
#eval phaseNames false

/-- `withoutSymbolicEval true` with `recursiveAxioms` moved before `precondElim`, or why it
    does not compose. -/
private def axiomsBeforePrecondElim : String :=
  let phases : Option (List Core.PipelinePhase) := do
    let ho ← Core.assertPhaseFor (Core.assertPhaseName .hasObligationForm)
    let pc ← Core.assertPhaseFor (Core.assertPhaseName .noProcedureContracts)
    let entry ← [.noCFGBodies, .noCalls, .noLoops, .staticSingleAssignment,
      .noNondetGuards].mapM (fun f => Core.assertPhaseFor (Core.assertPhaseName f))
    return entry ++ [Core.passTypeCheck .quiet, Core.passTermCheck, Core.passRecursiveAxioms,
      Core.passPrecondElim, Core.passGenOpaqueTypeParams, Core.passMonomorphizeFunctions,
      Core.passSimplify, ho, pc, Core.passFunctionInlining, Core.passBetaReduce,
      Core.passLambdaLift]
  match phases with
  | none => "an assertion phase is missing"
  | some ps =>
    match Core.validatePipeline ps with
    | .ok _ => "composes"
    | .error e => e

/-! `recursiveAxioms` requires `noPrecondsFromFuncs`, so it cannot run before `precondElim`,
which guards each recursive body by its function's preconditions: axioms derived from an
unguarded body could be inconsistent. -/
/--
info: "phase #8 `recursiveAxioms` requires `noPrecondsFromFuncs` but preceding phases only guarantee `noCFGBodies, noCalls, noLoops, staticSingleAssignment, noNondetGuards, typeAnnotated, exitsCovered, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers` — phase #9 `precondElim` later in this pipeline establishes it, so it may be ordered too late"
-/
#guard_msgs in
#eval axiomsBeforePrecondElim

/-! The order with `recursiveAxioms` before `monomorphizeFunctions` composes too: the phase keeps
`noPolymorphicLemmas`, which `monomorphizeFunctions` requires. -/

/-- info: "assertNoCFGBodies, assertNoCalls, assertNoLoops, assertStaticSingleAssignment, assertNoNondetGuards, typeCheck, termCheck, precondElim, genOpaqueTypeParams, recursiveAxioms, monomorphizeFunctions, simplify, assertHasObligationForm, assertNoProcedureContracts, functionInlining, betaReduce, lambdaLift" -/
#guard_msgs in
#eval phaseNames true (beforeMono := true)

/-! Without the axioms, the solver sees `listLen` as an uninterpreted function and finds a
model its body rules out, so the assertion is unknown (`undefinedRecursiveFunctions`). -/

/--
info:
Obligation: listLen_terminates_0
Property: assert
Result: ✅ pass

Obligation: listLen_body_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: assert_l2_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: l2
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Core.verify recPgm (options := Core.VerifyOptions.quiet)
  (pipeline := withoutSymbolicEval false)

/-! With them, the assertion passes, as it does under the default order. -/

/--
info:
Obligation: listLen_terminates_0
Property: assert
Result: ✅ pass

Obligation: listLen_body_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: assert_l2_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: l2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify recPgm (options := Core.VerifyOptions.quiet)
  (pipeline := withoutSymbolicEval true)

/-! The phase gives a function over an instance of a parametric datatype axioms at that
instance, so the encoder accepts them and the assertion passes. -/

private def instRecPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function listLen (@[cases] xs : MyList int) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, listLen(MyList..tl(xs)))
};
procedure L2 (xs : MyList int)
{
  assume MyList..isCons(xs);
  assert [l2]: listLen(xs) == int.add(1, listLen(MyList..tl(xs)));
};
#end

/--
info:
Obligation: listLen_terminates_0
Property: assert
Result: ✅ pass

Obligation: listLen_body_calls_MyList..tl_0
Property: assert
Result: ✅ pass

Obligation: assert_l2_calls_MyList..tl_0
Property: assert
Result: ✅ pass

Obligation: l2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify instRecPgm (options := Core.VerifyOptions.quiet)
  (pipeline := withoutSymbolicEval true)

/-! Before monomorphization, a polymorphic function's axioms are at the datatype applied to
the function's own type variable, `MyList b`, which monomorphization then instantiates with
the function at `MyList int`. -/

private def polyRecPgm :=
#strata
program Core;
datatype MyList (a : Type) { Nil(), Cons(hd: a, tl: MyList a) };
rec function len<b> (@[cases] xs : MyList b) : int
{
  if MyList..isNil(xs) then 0 else int.add(1, len(MyList..tl(xs)))
};
procedure L2 (xs : MyList int)
{
  assume MyList..isCons(xs);
  assert [l2]: len(xs) == int.add(1, len(MyList..tl(xs)));
};
#end

/--
info:
Obligation: len_terminates_0
Property: assert
Result: ✅ pass

Obligation: len_body_calls_MyList..tl_0
Property: assert
Result: ✅ pass

Obligation: assert_l2_calls_MyList..tl_0
Property: assert
Result: ✅ pass

Obligation: l2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify polyRecPgm (options := Core.VerifyOptions.quiet)
  (pipeline := withoutSymbolicEval true (beforeMono := true))

/-! The phase reads the options `Core.verify` runs with, not those it was built with. Built
for `recursiveFnsAsDefineFunRec` but run without it, it still generates the axioms, so the
solver is never left with neither the axioms nor a `define-fun-rec` definition. -/

/--
info:
Obligation: listLen_terminates_0
Property: assert
Result: ✅ pass

Obligation: listLen_body_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: assert_l2_calls_IntList..tl_0
Property: assert
Result: ✅ pass

Obligation: l2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Core.verify recPgm (options := Core.VerifyOptions.quiet)
  (pipeline := withoutSymbolicEval true
    { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true })

/-! By default the phase gives `listLen` one axiom per constructor of `IntList`, two in all.
With `recursiveFnsAsDefineFunRec`, the back end emits `listLen`'s definition itself, so the
phase generates none, as symbolic evaluation also generates none. -/

/-- The number of axioms `recursiveAxioms` attaches to `recPgm`'s functions under `options`. -/
private def axiomCount (options : Core.VerifyOptions) : String :=
  let prog := (TransM.run Inhabited.default (translateProgram recPgm)).fst
  match Core.Transform.run prog (Core.RecursiveAxioms.run options)
      { Core.Transform.CoreTransformState.emp with factory := Core.Factory } with
  | .error e => s!"error: {e}"
  | .ok (_, q) => toString <| q.decls.foldl (init := 0) fun n d =>
      match d with
      | .recFuncBlock fs _ => n + (fs.map (·.axioms.length)).sum
      | _ => n

/-- info: "2" -/
#guard_msgs in
#eval axiomCount .quiet

/-- info: "0" -/
#guard_msgs in
#eval axiomCount { Core.VerifyOptions.quiet with recursiveFnsAsDefineFunRec := true }

/-! Symbolic evaluation generates the axioms too, through the same function, which leaves
a function that already carries them alone. Running the phase first therefore adds no
duplicate: `listLen` still carries two axioms after both. -/

/-- The axiom count of `recPgm`'s functions after `recursiveAxioms` and then symbolic
    evaluation's generation step. -/
private def axiomCountTwice : Except String Nat :=
  let prog := (TransM.run Inhabited.default (translateProgram recPgm)).fst
  match Core.Transform.run prog (Core.RecursiveAxioms.run .quiet)
      { Core.Transform.CoreTransformState.emp with factory := Core.Factory } with
  | .error e => .error (toString e)
  | .ok (_, q) =>
    let tf : @Lambda.TypeFactory Core.CoreLParams.IDMeta := (q.decls.filterMap fun
      | .type (.data d) _ => some d
      | _ => none).toArray
    q.decls.foldlM (init := 0) fun n d =>
      match d with
      | .recFuncBlock fs _ => fs.foldlM (init := n) fun n f =>
          match Core.generateRecursiveAxioms tf default id f.toLFunc with
          | .ok lf => .ok (n + lf.axioms.length)
          | .error e => .error (toString e)
      | _ => .ok n

/-- info: Except.ok 2 -/
#guard_msgs in
#eval axiomCountTwice

/-! Without a recursive function block the pass returns the program as it is, reporting no
change, from any state. It builds no program factory: here building one would fail, since the
state's factory already holds the functions `IntList`'s declaration generates
(`A function of name IntList$Elim already exists!`). -/

private def nonRecPgm : Core.Program :=
  (Strata.Core.getProgram
#strata
program Core;
datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };
function first (xs : IntList) : int { if IntList..isNil(xs) then 0 else IntList..hd(xs) }
procedure P (xs : IntList)
{
  assert [p]: first(Nil()) == 0;
};
#end).1

/-- Core's factory with the functions `p`'s datatype declarations generate. -/
private def withDatatypeFuncs (p : Core.Program) : @Lambda.Factory Core.CoreLParams :=
  (p.decls.filterMap fun | .type (.data b) _ => some b | _ => none).foldl (init := Core.Factory)
    fun F b =>
      match Lambda.genBlockFactory (T := Core.CoreLParams) b with
      | .ok bf => (F.addFactory bf).toOption.getD F
      | .error _ => F

#guard (withDatatypeFuncs nonRecPgm)["IntList$Elim"]?.isSome

#guard match Core.Transform.run nonRecPgm (Core.RecursiveAxioms.run Core.VerifyOptions.default)
    { Core.Transform.CoreTransformState.emp with factory := withDatatypeFuncs nonRecPgm } with
  | .ok (changed, p') => !changed && p' == nonRecPgm
  | .error _ => false

end Strata.RecursiveAxiomsTest

end
