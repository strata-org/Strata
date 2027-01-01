/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProgramEval
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.InterpreterEvalSound
public import Strata.Transform.PrecondElim
public import Strata.Languages.Core.ResolveChoices
public import Strata.Languages.Core.CallEvalM

/-! # Running a program's procedures under `EvalM`

`EvalM` (`runCoreEvalWith`) runs a configuration against a procedure table. This file runs a call
of a procedure of a program from the environment `Program.run` builds:

- `Program.callEval` (in `Strata.Languages.Core.CallEvalM`) runs one call with given input values: each output target is declared with
  the default of its type `τ` (`evalDefaultChoice`), and with `init t : τ := *` when `τ` has
  none; an inout parameter's target is declared with its input value and passed `inout`. The
  callee's output parameters start from these values: a body that reads an output before it
  writes it reads the default. Under the choice policy `ChoicePolicy.halt` it first resolves
  the choices of the program and makes a run stop where it would read a picked value
  (`Program.resolveChoices`), and runs the result under `ChoicePolicy.pickDefault`. It adds the
  constructor of set values to the factory, so that the `Set` operations compute
  (`extendSets`), when no function body of the factory has an operator named `Set#lit`, and
  runs from the factory as it is otherwise (`withSetLitChecked`). The factory it runs from meets
  the factory conditions of the soundness
  theorems of `runCoreEvalWith` when the environment's factory meets those of
  `evalFactoryWF_of_userFuncs` and binds `"Bool.Not"` to `Lambda.boolNotFunc`
  (`withSetLitChecked_evalFactoryWF`, `withSetLitChecked_bindsTo`). It runs the program of the
  environment as it is, without precondition checks; a caller that wants them builds the
  environment from `Program.withPrecondChecks prog`.
- `Program.interpretEntriesEval` runs the entry points of a program: bodied functions inlined,
  assertion failures collected, and failures mapped back to source through their metadata. The
  assume policy is the caller's. By default it first asserts the precondition of each call to a
  function that has one (`Program.withPrecondChecks`), so a call outside its function's domain,
  such as `int.safeDiv(x, 0)` or a destructor of another constructor, is a failed assertion and
  not a silent value. Past the failed check, a call of a
  recursive function outside its preconditions takes the default of its output type
  (`defineAdded`) under `ChoicePolicy.pickDefault`, and stops the run under `ChoicePolicy.halt`
  (below). With `precondChecks := false` no call is checked, but each recursive function with
  preconditions is still guarded by them (`checkedProgram`), so a run never evaluates its body
  outside them.

The precondition checks cover the calls written in procedure bodies, including those in the
condition of an `assume` that the policy `.ignore` skips: the check reports an `assume` that is
not defined, as the verifier does. A call inside the body of a function or inside a contract
clause becomes a well-formedness obligation of that function or contract (a `lemma`, which the
verifier proves once for all inputs), not a check of the run; a run that reaches such a call
outside its domain takes the value `evalFactory` gives it
(`Strata.Languages.Core.UnspecifiedValues`), unless an axiom of the program reads its operator
(`Program.axiomOps`). Such an axiom may fix another value there, and a model that breaks an axiom
is no model of the program, so the run gets no value there and stops.

`EvalM` follows Core's reference semantics (`runCoreEvalWith_sound`) on a program that passes the
type check, which is what `Program.run` expects too.

Under the choice policy `ChoicePolicy.halt`, the default of `interpretEntriesEval`, `callEval`
resolves the choices of the program (`init`, `havoc`, the outputs of a call run as its contract)
and makes a run stop (`EvalHalt.nondetChoiceUnsupported`) before an assertion, guard,
precondition or procedure end whose value may depend on a picked value, and before a
nondeterministic guard (`Program.resolveChoices`). The run gives no value to an application whose value Core leaves
unspecified, an integer division or remainder by zero or a destructor of another constructor
(`Program.unspecOps`), nor to an application of a function that stands for a recursive function
outside its preconditions (`guardFallbacks`), so it stops when it evaluates one, inside the body
of a recursive function too, and `callEval` reports that stop as one for a picked value. A
function that only could apply such an operator, at other arguments, does not stop the run. No
verdict a run reports then depends on a value it picked.

Each run of `callEval`, under each choice policy, evaluates its expressions with `evalLazy`
(`runCoreEvalLazyOn`), which gives an inline call the result of its body whatever the results of the
arguments the body does not read, so that an argument a guard leaves unread does not stop the run,
at twice the evaluation fuel of the options, whatever the run fuel. The statement interpreter
evaluates each expression at the evaluation fuel of its environment (200 by default). The fuel of
`evalLazy` bounds how deeply evaluations nest: a call takes one level and evaluates the body it
inlines at the next, a conditional takes one. `EvalM` runs a recursive function with preconditions
with its body guarded by them (`withPrecondChecks`), one more conditional at each call. A call of a
recursive function reaches the next one through at least a call and the conditional that ends the
recursion, two levels, so the guard adds at most half of the levels; twice the evaluation fuel
covers that and a precondition that takes up to half of it. At the evaluation fuel itself, the run
stops on calls of `sumFrom` 50 deep that the statement interpreter evaluates
(`InterpreterEvalDataLitsTest`, `SumLong`). An expression that nests more than the evaluation fuel
and at most twice as much takes a value where the statement interpreter stops.

A run without marks has `engineStepFactor` times the run fuel as its fuel, since the engine
(`runInterp`) takes up to that many steps per step of the statement interpreter, so that a run
reaches each command the statement interpreter reaches, and may go further. Under
`ChoicePolicy.halt`, the run with no values runs the program with an `assume` of `true` before
each command (`withStepMarks`), so that the number of these marks in its trace counts the commands
it reached, added after the branches into code that blocks every run are removed
(`pruneProgram`), and then its choices resolved, with a factory that gives no value to the
functions without a body, and the operators of `unspecOps` join `axiomOps`. It has
`markedStepFactor` times the run fuel. When it runs out of run fuel, the program with marks and
its choices left runs at that fuel with the values, and when the run with no values passed fewer
marks than that run, or than one more when that run ended, it runs once more at `rerunFactor`
times its fuel. So a call takes at most 4 runs (with the run with values below), each with at
most `rerunFactor * markedStepFactor` times the run fuel, and the commands that resolving the
choices adds make it stop before a command the statement interpreter reaches only when they take
more than `rerunFactor` times the steps of the program with marks and its choices left. When the
run with no values stops at an expression that does not evaluate (`haltOnNonValue`), `callEval`
runs the same program with the values at the same fuel, with
`evalLazy` too, and reports the stop as one for a picked value unless the run with values stops at
the same place: with a halt of the same kind (`sameHalt`) after the same number of events. Not proved: that a run with `evalLazy` follows Core's reference semantics
(`runCoreEvalWith_sound` is about `evalBounded`); a verdict of a run rests on that assumption. Each value `evalBoundedLazy` returns is a value that `Lambda.LExpr.eval` reaches
at the same fuel, and `evalBoundedLazy` returns each value `evalBounded` returns
(`Core/InterpreterEvalLazyProps.lean`).

`withPrecondChecks` guards the body of a recursive function `f` with preconditions `pre` as
`if pre(x̄) then body else f$unguarded(x̄)`, where `f$unguarded` is a fresh function without a
body (`PrecondElim.guardRecBody`). `EvalM` evaluates a function without a body only through an
evaluator, so `interpretEntriesEval` gives each such fresh function the default of its output
type as its body (`defineAdded`) when the result passes `userFuncChecked`. The factory this gives
meets the factory conditions of `runCoreEvalWith_sound` whenever the factory of the checked
program meets those of `evalFactoryWF_of_userFuncs` (`defineAddedFactory_evalFactoryWF`,
`defineAddedFactory_bindsTo`), and each of its models is a model of the checked program's factory
(`Interp.ofDefineAddedFactory`), in `Strata.Languages.Core.ProgramEvalMProps`. A program that
already holds the checks is run as it is, declaration by declaration (`checkedProgram`): its
`f$unguarded` functions keep no body, and a run that reaches one stops.

Key definitions: `Program.withPrecondChecks`, `Program.checkedProgram`, `Program.addedBodiless`,
`Program.withDefaultBody`, `Program.defaultBodyIn`, `Program.defineAddedFactory`,
`Program.defineAdded`, `Program.evalEntriesEnv`,
`Program.interpretEntriesEval`. -/

namespace Core
namespace Program

open Imperative

public section

/-- `prog` with an `assert` of the precondition before each call to a function that has one, as
    the verification pipeline checks them (`PrecondElim.precondElim`). `F` holds the functions
    `prog` uses and does not declare. -/
def withPrecondChecks (prog : Program) (F : Lambda.Factory CoreLParams := Core.Factory) :
    Except Strata.Message Program :=
  (Transform.run prog (fun p => PrecondElim.precondElim p)
    { Transform.CoreTransformState.emp with factory := F }).map (·.2)

/-- Whether the assertion with metadata `md` is a precondition check that `withPrecondChecks`
    adds (`PrecondElim.generatedMark`). -/
def isPrecondCheck (md : MetaData Expression) : Bool :=
  md.isGeneratedBy PrecondElim.generatedMark

/-- Whether the declaration `d` already went through `withPrecondChecks` or the pass it runs: a
    function that lists lemmas and keeps no precondition (the pass lists the lemmas it adds and
    strips the preconditions, where another pass that adds lemmas, such as the termination check,
    keeps them), another declaration that lists lemmas, or a procedure whose body holds a
    precondition check (`isPrecondCheck`). -/
def precondChecked (d : Decl) : Bool :=
  match d with
  | .func f _ => !d.lemmaNames.isEmpty && f.preconditions.isEmpty
  | .recFuncBlock fs _ => !d.lemmaNames.isEmpty && fs.all (·.preconditions.isEmpty)
  | _ => !d.lemmaNames.isEmpty || match d with
    | .proc p _ => match p.body with
      | .structured ss _ => (Statements.collectAssertIds ss).any (isPrecondCheck ·.md)
      | .cfg g _ => g.blocks.any fun (_, b) => b.cmds.any fun
        | .cmd (.assert _ _ md) | .cmd (.check _ _ md) => isPrecondCheck md
        | _ => false
      | .abstract => false
    | _ => false

/-- Whether a declaration of `prog` already went through `withPrecondChecks`
    (`precondChecked`). -/
def hasPrecondChecks (prog : Program) : Bool :=
  prog.decls.any precondChecked

/-- `q`, the output of `withPrecondChecks` on `prog`, with each declaration of `prog` that
    already went through the pass (`precondChecked`) as it is in `prog`, and without the lemmas
    the pass adds for these declarations again. -/
def keepChecked (prog q : Program) : Program :=
  let orig : Std.HashMap String Decl := Std.HashMap.ofList <|
    (prog.decls.filter precondChecked).map fun d => (d.name.name, d)
  let again : Std.HashSet String := q.decls.foldl (fun s d => match orig.get? d.name.name with
    | some o => s.insertMany (d.lemmaNames.filter (!o.lemmaNames.contains ·))
    | none => s) {}
  { q with decls := q.decls.filterMap fun d =>
      if again.contains d.name.name then none else some ((orig.get? d.name.name).getD d) }

/-- `prog` with its preconditions asserted (`withPrecondChecks` at `F`) when `precondChecks`
    holds, declaration by declaration: each declaration that already went through the pass
    (`precondChecked`) is kept as it is (`keepChecked`). When `precondChecks` does not hold, the
    pass runs, declaration by declaration too, on the declarations of `prog` other than its
    procedures, so that the functions get what it gives them (each recursive function with
    preconditions guarded by them, `PrecondElim.guardRecBody`, with its fallback `f$unguarded`),
    and the procedures of `prog` follow them as they are, without the checks (and without the
    lemmas the pass adds as procedures): a run then never evaluates a recursive function's body
    outside its preconditions, whichever declarations already went through the pass. -/
def checkedProgram (prog : Program) (F : Lambda.Factory CoreLParams) (precondChecks : Bool) :
    Except Strata.Message Program :=
  if precondChecks then (withPrecondChecks prog F).map (keepChecked prog) else
  let isProc : Decl → Bool := fun | .proc .. => true | _ => false
  let fs := { prog with decls := prog.decls.filter (!isProc ·) }
  (withPrecondChecks fs F).map fun q =>
    let q := keepChecked fs q
    { q with decls := q.decls.filter (!isProc ·) ++ prog.decls.filter isProc }

/-- The names of the functions `checked` declares without a body and `prog` does not declare,
    and the functions of `checked` that stand for a function outside its preconditions
    (`guardFallbacks`): for `checked = withPrecondChecks prog`, the function `f$unguarded` that
    stands for a recursive function `f` outside its preconditions (`PrecondElim.guardRecBody`),
    for each such `f`, whether the checks added it or `prog` already holds them. -/
def addedBodiless (prog checked : Program) : Std.HashSet String :=
  let names : Std.HashSet String := .ofList (prog.decls.flatMap fun d => d.names.map (·.name))
  checked.decls.foldl (init := guardFallbacks checked) fun acc d => match d with
    | .func f _ => if f.body.isNone && !names.contains f.name.name then acc.insert f.name.name
                   else acc
    | _ => acc

/-- A closed expression of type `ty`, at constructor-nesting bound `depth`: the default of `ty`
    in `F` (`defaultValueIn`); else, at a set type, which has no default value in `F`, the empty
    set (`Set.empty`); else, at a map type `Map k v`, the constant map (`mapConst`) of the
    expression of `v`; else the first constructor of `F` producing `ty` applied to the
    expressions of its argument types; `none` at depth `0`. A set nested in a map or in a
    constructor argument gets the empty set this way. -/
def defaultBodyAt (F : Lambda.Factory CoreLParams) :
    Nat → Lambda.LMonoTy → Option Expression.Expr
  | 0, _ => none
  | depth + 1, ty => (defaultValueIn F ty).orElse fun _ => match ty with
    | .tcons "Set" [a] => some (.op default "Set.empty" (some (.tcons "Set" [a])))
    | .tcons "Map" [k, v] => (defaultBodyAt F depth v).map fun b =>
      .app default (.op default "mapConst" (some (.arrow v (.tcons "Map" [k, v])))) b
    | .tcons name _ =>
      F.toArray.toList.findSome? fun f =>
        if !f.isConstr then none else
        match f.output with
        | .tcons outName _ =>
          if outName != name then none else
          let subst? : Option Lambda.Subst :=
            if f.typeArgs.isEmpty then some Lambda.Subst.empty
            else match Lambda.Constraints.unify [(ty, f.output)] Lambda.SubstInfo.empty with
              | .ok info => some info.subst
              | .error _ => none
          subst?.bind fun S =>
            let inst (t : Lambda.LMonoTy) : Lambda.LMonoTy := Lambda.LMonoTy.subst S t
            let generic := Lambda.LMonoTy.mkArrow' f.output f.inputs.values
            (f.inputs.values.map inst).mapM (defaultBodyAt F depth) |>.map fun args =>
              args.foldl (fun acc a => .app default acc a)
                (.op default f.name (some (inst generic)))
        | _ => none
    | _ => none

/-- The default body of a function with output type `ty`: `defaultBodyAt` at the bound
    `datatypeDefaultDepth`. -/
def defaultBodyValue (F : Lambda.Factory CoreLParams) (ty : Lambda.LMonoTy) :
    Option Expression.Expr :=
  defaultBodyAt F datatypeDefaultDepth ty

/-- `fn`, when it has no body, with the default of its output type (`defaultBodyValue`)
    as its body, inlined at every call (`FuncAttr.inline`), when the result is a monomorphic user
    function whose body meets the conditions of `UserFuncWF` (`userFuncChecked`); `fn`
    otherwise. -/
def withDefaultBody (F : Lambda.Factory CoreLParams) (fn : Lambda.LFunc CoreLParams) :
    Lambda.LFunc CoreLParams :=
  match fn.body, defaultBodyValue F fn.output with
  | none, some v =>
    let fn' := { fn with body := some v, attr := fn.attr.push .inline }
    if userFuncChecked F fn' then fn' else fn
  | _, _ => fn

/-- `fn` given a default body (`withDefaultBody F`) when `names` holds its name, `fn`
    otherwise. -/
def defaultBodyIn (names : Std.HashSet String) (F : Lambda.Factory CoreLParams)
    (fn : Lambda.LFunc CoreLParams) : Lambda.LFunc CoreLParams :=
  if names.contains fn.name.name then withDefaultBody F fn else fn

/-- The factory `F` with each function named in `names` given a default body
    (`defaultBodyIn`). -/
def defineAddedFactory (names : Std.HashSet String) (F : Lambda.Factory CoreLParams) :
    Lambda.Factory CoreLParams :=
  F.map (defaultBodyIn names F) fun fn => by
    unfold defaultBodyIn withDefaultBody; split <;> (try split) <;> (try dsimp only; split) <;> rfl

/-- The environment `E` with each function of its factory named in `names` given the default of
    its output type as its body (`defineAddedFactory`). -/
def defineAdded (names : Std.HashSet String) (E : Env) : Env :=
  { E with exprEnv := { E.exprEnv with config := { E.exprEnv.config with
      factory := defineAddedFactory names E.exprEnv.config.factory } } }

/-- What an `EvalM` interpretation of a program's entry points found: failures mapped to a source
    range (deduplicated, in discovery order), failures with no source range as
    `(procedure name, assert label)`, the runs that stopped for another reason than a
    collected assertion failure or a failed `assert` (`EvalCallResult.failedAssertEnd?`), with the
    entry that stopped, and, under
    `ChoicePolicy.pickDefault`, the entries whose outcome may rest on a value the run picked by
    default (`mayRestOnPicked`). -/
structure EvalInterpretOutcome where
  diagnostics : Array Strata.Message
  unmapped : Array (String × String)
  errors : Array (String × EvalHalt)
  picked : Array String := #[]

/-- The environments the entry points of the type-checked program `prog` run from: the program
    with its preconditions asserted (`checkedProgram`, unless `precondChecks` is false), the
    environment of that program with its bodied functions inlined (`inlineBodiedFunctions`), and
    that environment with the functions the checks add (`addedBodiless`) given the default of
    their output type (`defineAdded`), which `interpretEntriesEval` runs from. -/
def evalEntriesEnv (prog : Program) (precondChecks : Bool := true) :
    Except Strata.Message (Program × Env × Env) := do
  let checked ← checkedProgram prog Core.Factory precondChecks
  let E0 ← (inlineBodiedFunctions checked).run
  return (checked, E0, defineAdded (addedBodiless prog checked) E0)

/-- Run `entries`, entry points of `prog`, under `EvalM` in call mode `mode` and with the assume
    policy `assumePolicy`, collecting assertion failures, from the environment `evalEntriesEnv`
    builds: `prog` with its bodied functions inlined and with its preconditions asserted unless
    `prog` already holds those checks or `precondChecks` is false, for a program whose producer
    has already placed its own checks (Laurel guards each division at its source); with `false`,
    a call outside its function's domain takes the value `evalFactory` gives it, except that a
    recursive function with preconditions is still guarded by them (`checkedProgram`). `prog`
    must pass Core's type check (`Core.typeCheck`): `EvalM` does not check the program itself.
    `runCoreEvalWith_sound` covers a run in call mode `.contract` only, and
    `runCoreEvalWith_sound_execute` a run in mode `.execute` of a program without opaque bodies
    (`NoOpaqueBodies`); a run outside both, as the front ends make, is not covered. A run that
    picks a value (`ChoicePolicy.pickDefault`) is a run the program can make only when assumes
    are enforced: under `.ignore` a picked output may break its callee's `ensures`. Each entry
    runs from the same environment. `fuel` is the run fuel. The `EvalM` run of an entry gets
    `engineStepFactor` times `fuel`, and under `ChoicePolicy.halt` `markedStepFactor` times `fuel`
    for the run with marks and resolved choices, which reruns once at `rerunFactor` times that
    (`callEval`). Each expression is evaluated at the larger of `fuel` and the evaluation fuel of
    the environment (`callEval`). Failures are mapped back to source through their metadata. The run stops
    before it reads a value it would pick (`choicePolicy := .halt`, the default); under
    `.pickDefault` it picks the default and records each entry whose outcome may rest on such a
    value (`EvalInterpretOutcome.picked`, `mayRestOnPickedOf`, which reruns the entry from the
    environment without the default bodies of `defineAdded`); an entry whose reruns ran out of
    run fuel before they could tell is recorded as one that may rest on such a value, unless the
    entry ran out of run fuel itself with no assertion failure, which its stop already reports
    (`markedOf`). A failed `check` lets the run go on, and a failed `assert` ends it, under each
    assume policy (`EvalState.assumesFailedCheck`). That end is not one of the outcome's
    `errors`, since the failure is already among the diagnostics, or among the unmapped failures
    when it has no source range (`EvalCallResult.failedAssertEnd?`). Under `CallMode.execute` a
    call runs the callee's body, so a failed `assert` there ends the whole run, the caller's
    rest included: the run is the one execution of the program, which the assumption cuts. The
    verifier is modular and checks the caller against the callee's contract instead, so it can
    still report a later failure of the caller. -/
def interpretEntriesEval (mode : CallMode) (assumePolicy : AssumePolicy) (prog : Program)
    (entries : List Procedure) (fuel : Nat) (precondChecks : Bool := true)
    (choicePolicy : ChoicePolicy := .halt) :
    Except Strata.Message EvalInterpretOutcome := do
  let (_, E₀, E) ← evalEntriesEnv prog precondChecks
  let opts : EvalOpts := { fuel := E.exprEnv.config.fuel, assertPolicy := .collect,
                           assumePolicy, callMode := mode, choicePolicy }
  let P := EvalPrep.of opts E
  let Ps : Thunk EvalPrep := .mk fun _ => EvalPrep.of { opts with choicePolicy := .halt } E₀
  let Pp : Thunk (Env × EvalPrep) :=
    .mk fun _ => probePrep opts E (entries.map (·.header.name.name))
  let Pl : Thunk (EvalPrep × Env × EvalPrep) :=
    .mk fun _ => markerPreps opts E E₀ (entries.map (·.header.name.name))
  let mut diagnostics : Array Strata.Message := #[]
  let mut seen : Std.HashSet Strata.Message := {}
  let mut unmapped : Array (String × String) := #[]
  let mut errors : Array (String × EvalHalt) := #[]
  let mut picked : Array String := #[]
  for p in entries do
    let procName := p.header.name.name
    let r := runEntryEvalIn P E p fuel
    if choicePolicy = .pickDefault then
      if markedOf r
          (mayRestOnPickedOf Ps.get opts E E₀ procName p.header.outputs.keys [] fuel r Pp Pl) then
        picked := picked.push procName
    for (label, _e, md) in r.failures do
      match Imperative.getFileRange md with
      | some fr =>
        let summary := md.getPropertySummary.getD "assertion"
        let dm := Strata.Message.withRange fr s!"{summary} does not hold"
        unless seen.contains dm do
          diagnostics := diagnostics.push dm
          seen := seen.insert dm
      | none => unmapped := unmapped.push (procName, label)
    -- A failed `assert` that ends the run is not an error: its failure was recorded above.
    if let some h := r.halt then
      unless r.failedAssertEnd?.isSome do
        errors := errors.push (procName, h)
  return { diagnostics, unmapped, errors, picked }

end -- public section

end Program
end Core
