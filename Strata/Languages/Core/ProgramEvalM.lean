/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProgramEval
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.InterpreterEvalLazy
public import Strata.Languages.Core.InterpreterEvalSound
public import Strata.Transform.PrecondElim
public import Strata.Languages.Core.ResolveChoices

/-! # Running a program's procedures under `EvalM`

`EvalM` (`runCoreEvalWith`) runs a configuration against a procedure table. This file runs a call
of a procedure of a program from the environment `Program.run` builds:

- `Program.callEval` runs one call with given input values: each output target is declared with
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
- `Program.interpretEntriesEval` runs the entry points of a program as `Program.interpretEntries`
  does: bodied functions inlined, assertion failures collected, and failures mapped back to
  source through their metadata. The assume policy is the caller's. By default it first asserts
  the precondition of each call to a function that has one (`Program.withPrecondChecks`), so a call
  outside its function's domain, such as `int.safeDiv(x, 0)` or a destructor of another
  constructor, is a failed assertion and not a silent value. Past the failed check, a call of a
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

Under the choice policy `ChoicePolicy.halt`, which `interpretEntriesEval` sets, `callEval`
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

Key definitions: `Program.procTable`, `Program.axiomOps`, `Program.withPrecondChecks`,
`Program.unspecOps`, `Program.withoutBodies`, `Program.checkedProgram`, `Program.addedBodiless`, `Program.withDefaultBody`,
`Program.defaultBodyIn`,
`Program.defineAddedFactory`, `Program.defineAdded`, `Program.evalEntriesEnv`, `Program.callEval`, `Program.runEntryEval`,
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

/-- The functions without a body of `prog` that the body of one of its functions applies, to
    that function's parameters, in the `else` branch of its outermost `if`: the shape
    `if pre(x̄) then body else u(x̄)` of a function `f` with preconditions once they are
    stripped, where `u` stands for `f` outside them (`PrecondElim.guardRecBody`) and its
    declaration carries `PrecondElim`'s mark (`PrecondElim.generatedMark`). A function the
    program declares without a body is not one. -/
def guardFallbacks (prog : Program) : Std.HashSet String :=
  let bodiless : Std.HashSet String := prog.decls.foldl (init := {}) fun acc d => match d with
    | .func f md => if f.body.isNone && md.isGeneratedBy PrecondElim.generatedMark then
        acc.insert f.name.name else acc
    | _ => acc
  let one (acc : Std.HashSet String) (f : Function) := match f.body with
    | some (.ite _ _ _ e) => match opApp e with
      | some (u, as) =>
        if bodiless.contains u && as.length == f.inputs.length &&
            (as.zip f.inputs.keys).all (fun (a, x) => match a with
              | .read _ y _ => y == x
              | _ => false)
        then acc.insert u else acc
      | none => acc
    | _ => acc
  prog.decls.foldl (init := {}) fun acc d => match d with
    | .func f _ => one acc f
    | .recFuncBlock fs _ => fs.foldl one acc
    | _ => acc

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

/-- The procedures of `prog`, by name: the first of that name, as `Program.Procedure.find?`
    finds it. -/
def procMap (prog : Program) : Std.HashMap String Procedure :=
  prog.decls.foldl (init := {}) fun m d => match d with
    | .proc p _ => if m.contains p.header.name.name then m else m.insert p.header.name.name p
    | _ => m

/-- The procedures of `prog`, by name. -/
@[expose] def procTable (prog : Program) : String → Option Procedure :=
  fun n => Program.Procedure.find? prog ⟨n, ()⟩

/-- The procedure table (`contractStubTable`) of the program `prog ()`, which is computed once,
    when a lookup first needs it, and kept in a `procMap`: a thunk of the table as a function
    may be compiled to compute `prog ()` again at each lookup. -/
def lazyTable (prog : Unit → Program) : Thunk (String → Option Procedure) :=
  let m : Thunk (Std.HashMap String Procedure) := Thunk.mk fun _ => procMap (prog ())
  Thunk.mk fun _ => contractStubTable fun n => m.get.get? n

/-- The arguments of a call to `proc` with input values `inputs` and output targets `lhs`: an
    input whose parameter is also an output is passed as the inout target of that output; the
    other inputs as values; then the outputs that are not inputs, as out targets. -/
@[expose] def callArgsOf (proc : Procedure) (lhs : List Expression.Ident)
    (inputs : List Expression.Expr) : List (CallArg Expression) :=
  let outs := proc.header.outputs.keys
  let ins := proc.header.inputs.keys
  let inArgs := (ins.zip inputs).map fun (x, e) =>
    match outs.idxOf? x with
    | some k => match lhs[k]? with
      | some t => .inoutArg t
      | none => .inArg e
    | none => .inArg e
  let outArgs := (outs.zip lhs).filterMap fun (z, t) =>
    if ins.contains z then none else some (.outArg t)
  inArgs ++ outArgs

/-- The declarations of the output targets `lhs` of a call to `proc` with input values `inputs`,
    at the factory `F`: an inout parameter's target holds its input value, an output-only target
    the default of its type (`evalDefaultChoice`), or a nondeterministic value when its type has
    none. -/
@[expose] def targetInits (F : Lambda.Factory CoreLParams) (proc : Procedure)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) : List Statement :=
  let ins := proc.header.inputs.keys.zip inputs
  (proc.header.outputs.toList.zip lhs).map fun ((z, ty), t) =>
    match ins.lookup z, evalDefaultChoice F (.forAll [] ty) with
    | some e, _ => Statement.init t (.forAll [] ty) (.det e) #[]
    | none, some v => Statement.init t (.forAll [] ty) (.det v) #[]
    | none, none => Statement.init t (.forAll [] ty) .nondet #[]

/-- The names of the operators that the axioms and `distinct` declarations of `prog` read,
    directly or through the bodies of the functions of `F` they read: the operators whose value
    an axiom of `prog` may constrain. -/
def axiomOps (prog : Program) (F : Lambda.Factory CoreLParams) : List String :=
  let names (e : Expression.Expr) := (Lambda.LExpr.getOps e).map (·.name)
  let direct := prog.decls.flatMap fun
    | .ax a _ => names a.e
    | .distinct _ es _ => es.flatMap names
    | _ => []
  let step (s : Std.HashSet String) : Std.HashSet String :=
    F.toArray.foldl (fun s f => match s.contains f.name.name, f.body with
      | true, some b => s.insertMany (names b)
      | _, _ => s) s
  let rec close : Nat → Std.HashSet String → Std.HashSet String
    | 0, s => s
    | k + 1, s => let s' := step s; if s'.size == s.size then s else close k s'
  (close F.toArray.size (Std.HashSet.ofList direct)).toList

/-- The factory `F` with the functions `names` holds without a body: an application of one has no
    value. -/
def withoutBodies (names : Std.HashSet String) (F : Lambda.Factory CoreLParams) :
    Lambda.Factory CoreLParams :=
  F.map (fun fn => if names.contains fn.name.name then { fn with body := none } else fn)
    fun fn => by split <;> rfl

/-- The operators of `F` whose value Core leaves unspecified at some arguments: the integer
    division and remainder operators (`intDivNames`) and the destructors. -/
def unspecOps (F : Lambda.Factory CoreLParams) : List String :=
  intDivNames ++ F.toArray.toList.filterMap fun f =>
    if Lambda.isDestructorName f.name.name then some f.name.name else none

/-- The `assume` that `stepMarked` puts before each command: its event marks how far a run got. -/
def stepMark : Statement :=
  Statement.assume "$evalStep" (Lambda.LExpr.boolConst default true) #[]

mutual
/-- `s` with `stepMark` before each command and each conditional it holds, and at the start and
    the end of each loop body, so that a run that tests a condition has passed one more mark. -/
def stepMarked : Statement → List Statement
  | .cmd c => [stepMark, .cmd c]
  | .block l b md => [.block l (stepsMarked b) md]
  | .ite g t e md => [stepMark, .ite g (stepsMarked t) (stepsMarked e) md]
  | .loop g m inv b md => [stepMark, .loop g m inv (stepMark :: stepsMarked b ++ [stepMark]) md]
  | s => [s]

/-- `stepMarked` over a statement list. -/
def stepsMarked : List Statement → List Statement
  | [] => []
  | s :: ss => stepMarked s ++ stepsMarked ss
end

/-- `prog` with `stepMark` before each command of each procedure body, structured (and before
    each conditional and loop, at the start and the end of each loop body, `stepMarked`, and at the
    end of the body) or a
    control-flow graph (in each block, and after its last command, before its transfer), and with
    a first precondition `true` on each procedure, which a call checks after it evaluates its
    arguments and before the other preconditions, so that the number of events of a run tells how
    many commands, condition tests and calls it reached. -/
def withStepMarks (prog : Program) : Program :=
  let mark : Command := .cmd (.assume "$evalStep" (Lambda.LExpr.boolConst default true) #[])
  let pre (p : Procedure) : Procedure := { p with spec := { p.spec with preconditions :=
    ("$evalStep", ⟨Lambda.LExpr.boolConst default true, .Default, #[]⟩) :: p.spec.preconditions } }
  { prog with decls := prog.decls.map fun
      | .proc p md => .proc (pre (match p.body with
          | .structured ss o => { p with body := .structured (stepsMarked ss ++ [stepMark]) o }
          | .cfg g o => { p with body := .cfg { g with blocks := g.blocks.map fun (l, b) =>
              (l, { b with cmds := b.cmds.flatMap (fun c => [mark, c]) ++ [mark] }) } o }
          | _ => p)) md
      | d => d }

/-- Whether `h` is a stop on an expression that did not evaluate to a value or a Boolean, the
    only stops a run without values for some applications (`callEval`) can add. -/
def haltOnNonValue : EvalHalt → Bool
  | .stuck .expressionDidNotEvaluate | .stuck .expressionWasNotBoolean
  | .assumeDidNotReduceToBool _ => true
  | _ => false

/-- Whether two halts are the same stop: the same constructor, with the same stop reason, the
    same assumption label or the same assertion label. -/
def sameHalt : EvalHalt → EvalHalt → Bool
  | .stuck r, .stuck r' => r == r'
  | .assumeDidNotReduceToBool l, .assumeDidNotReduceToBool l' => l == l'
  | .assertFailed a, .assertFailed b => a.label == b.label
  | .nondetChoiceUnsupported, .nondetChoiceUnsupported => true
  | _, _ => false

/-- The result of an `EvalM` run of a call: how it ended, the assertion failures it collected in
    the order the run reached them (label, evaluated condition, metadata), and the final values of
    the output targets (`none` when the run did not finish). -/
structure EvalCallResult where
  halt : Option EvalHalt
  failures : List (String × Expression.Expr × MetaData Expression)
  outputs : List (Expression.Ident × Option Expression.Expr)

/-- What a run of a call by `callEvalIn` builds from the options `opts` and the environment `E`
    whatever the call: the options with the operators an axiom of `E.program` may constrain
    (`axiomOps`), the factory of `E` with the constructor of set values (`withSetLitChecked`),
    `EvalM`'s factory over it (`evalFactory`), the procedure table of the program, with its choices
    resolved (`resolveChoices`) under `ChoicePolicy.halt`, and, under `ChoicePolicy.halt`, the
    factory of the run without values for some applications (`withoutBodies`), the procedure
    table of the program with the branches into code that blocks every run removed
    (`pruneProgram`), then `stepMark`s (`withStepMarks`), then its choices resolved (`πMarked`),
    and the procedure table of the program with `stepMark`s and its choices left
    (`πPicked`), each built when a run first needs it. `GuE` is `evalFactory` of the factory `Fu`
    of that run (`runCoreEvalLazyOn`), built when a run first needs it. -/
structure EvalPrep where
  opts : EvalOpts
  F₀ : Lambda.Factory CoreLParams
  F : Lambda.Factory CoreLParams
  π : String → Option Procedure
  Fu : Lambda.Factory CoreLParams
  GuE : Thunk (Lambda.Factory CoreLParams)
  πMarked : Thunk (String → Option Procedure)
  πPicked : Thunk (String → Option Procedure)

/-- `P` for the program `prog₀`, which has the axioms, `distinct` declarations and functions of
    the program `P` was built for and may have other procedures: the procedure tables are
    rebuilt, the factories kept. -/
def EvalPrep.withProgram (P : EvalPrep) (prog₀ : Program) : EvalPrep :=
  let opts := P.opts
  let halts := opts.choicePolicy = .halt
  let prog := if halts then
      resolveChoices (evalDefaultChoice P.F) opts.callMode (opts.assumePolicy != .ignore) prog₀
    else prog₀
  { opts, F₀ := P.F₀, F := P.F, π := contractStubTable (procTable prog), Fu := P.Fu,
    GuE := P.GuE,
    πMarked := lazyTable fun _ => resolveChoices (evalDefaultChoice P.F) opts.callMode
      (opts.assumePolicy != .ignore)
      (withStepMarks (pruneProgram (opts.assumePolicy == .ignore) prog₀)),
    πPicked := lazyTable fun _ => withStepMarks prog₀ }

/-- The `EvalPrep` of the options `opts` and the environment `E`. -/
def EvalPrep.of (opts : EvalOpts) (E : Env) : EvalPrep :=
  let F₀ := withSetLitChecked E.exprEnv.config.factory
  let opts := { opts with axiomOps := opts.axiomOps ++ axiomOps E.program F₀ }
  let F := evalFactory F₀ opts.axiomOps
  let halts := opts.choicePolicy = .halt
  let prog := if halts then
      resolveChoices (evalDefaultChoice F) opts.callMode (opts.assumePolicy != .ignore) E.program
    else E.program
  let Fu := withoutBodies (guardFallbacks E.program) F₀
  { opts, F₀, F, π := contractStubTable (procTable prog), Fu,
    GuE := Thunk.mk fun _ => evalFactory Fu (opts.axiomOps ++ unspecOps F₀),
    πMarked := lazyTable fun _ => resolveChoices (evalDefaultChoice F) opts.callMode
      (opts.assumePolicy != .ignore)
      (withStepMarks (pruneProgram (opts.assumePolicy == .ignore) E.program)),
    πPicked := lazyTable fun _ => withStepMarks E.program }

/-- The number of `stepMark` events of the trace `tr`. -/
def markCount (tr : List (IEvent Expression)) : Nat :=
  tr.countP fun | .assume a => a.label == "$evalStep" | _ => false

/-- The result of a run of a call to `lhs`, at any `InterpLang` instance: how it ended
    (`res`), the failures it collected and the final values of `lhs`, the length of its
    trace, and the number of `stepMark` events of the trace (`markCount`). -/
def callResultOf {inst : InterpLang Expression} (lhs : List Expression.Ident)
    (res : Except EvalHalt (@IConfig Expression inst Command)) (st : EvalState) :
    EvalCallResult × Nat × Nat :=
  letI := inst
  let failures := st.assertFailures.reverse
  (match res with
  | .ok cfg => { halt := none, failures, outputs := lhs.map fun x => (x, cfg.getEnv.store.get x) }
  | .error h => { halt := some h, failures, outputs := lhs.map (·, none) },
   st.traceRev.length, markCount st.traceRev)

/-- Whether the run `r` stopped because its run fuel ran out. -/
def outOfSteps (r : EvalCallResult) : Bool :=
  r.halt matches some (.stuck .replayFuelExhausted)

/-- The factor by which the one rerun of a run that ran out of run fuel has more run fuel
    (`callEvalIn`, `rerunCovering`): each run is rerun at most once, so a call takes a bounded
    number of runs, each with at most `rerunFactor` times the run fuel of the first. -/
def rerunFactor : Nat := 4

/-- `run f`, and when it runs out of run fuel and the run `r` it replays did not, `run` once more
    at `rerunFactor * f`, so that a replay of `r` has the run fuel it needs to take the steps `r`
    took when it takes at most `rerunFactor` times as many. -/
def rerunCovering (run : Nat → EvalCallResult) (r : EvalCallResult) (f : Nat) : EvalCallResult :=
  let x := run f
  if outOfSteps x && !outOfSteps r then run (rerunFactor * f) else x

/-- How many steps of `EvalM`'s engine (`runInterp`) a run may take per step of the statement
    interpreter (`Imperative.runStmt`) for the same program: `EvalM` opens a block around each
    branch of a conditional and around each loop body, and closes it in one more step, so that an
    iteration of a loop with an empty body takes it 5 steps where the statement interpreter takes 2,
    and each other statement at most one step more than the statement interpreter's. -/
def engineStepFactor : Nat := 3

/-- How many steps a run of the program with `stepMark`s (`withStepMarks`) may take per step of
    the statement interpreter: `engineStepFactor` times the most a mark adds per step of the
    program without them. A mark is a command, which takes 3 steps; it comes before a command (3
    steps or more), a conditional (2 or more), or at the start and the end of a loop body (an
    iteration takes 5 or more). So a run with marks takes at most 5/2 times the steps of the
    run without them, and `8 ≥ 3 · 5/2`. -/
def markedStepFactor : Nat := 8

/-- `callEval` from the `EvalPrep` `P` of its options and of `E`. -/
def callEvalIn (P : EvalPrep) (E : Env) (procName : String) (lhs : List Expression.Ident)
    (inputs : List Expression.Expr) (fuel : Nat) : EvalCallResult :=
  let opts := P.opts
  match P.π procName with
  | none =>
    { halt := some (.stuck (.unsupportedCalleeNotFound procName)), failures := [], outputs := [] }
  | some proc =>
    let body := targetInits P.F proc lhs inputs ++
      [Statement.call procName none (callArgsOf proc lhs inputs) #[]]
    let σ := fun v => (E.exprEnv.state.find? v).map (·.2)
    -- Every run evaluates its expressions at twice the evaluation fuel of the options, whatever
    -- its run fuel (`callEval`).
    let k := 2 * opts.fuel
    let runLazy (π : String → Option Procedure) (G : Lambda.Factory CoreLParams) (o : EvalOpts)
        (fuel : Nat) : EvalCallResult × Nat × Nat :=
      let (res, st) := runCoreEvalLazyOn π { o with fuel := k } fuel body σ G
      callResultOf lhs res st
    if opts.choicePolicy = .halt then
      let picked := { opts with choicePolicy := .pickDefault }
      let ou := { picked with axiomOps := opts.axiomOps ++ unspecOps P.F₀ }
      let b₀ := markedStepFactor * fuel
      let run := fun b => runLazy P.πMarked.get P.GuE.get ou b
      let x₀ := run b₀
      -- Out of run fuel: once more at `rerunFactor * b₀` when the run passed fewer marks than the
      -- program with marks and its choices left does at `b₀`.
      let ((r, n, _), b) := if !outOfSteps x₀.1 then (x₀, b₀) else
        let (q, _, marks) := runLazy P.πPicked.get P.F picked b₀
        let marks := if outOfSteps q then marks else marks + 1
        if marks ≤ x₀.2.2 then (x₀, b₀) else (run (rerunFactor * b₀), rerunFactor * b₀)
      match r.halt with
      | some h =>
        if !haltOnNonValue h then r else
        let (v, m, _) := runLazy P.πMarked.get P.F picked b
        if (v.halt.map (sameHalt h)).getD false && m == n then r
        else { r with halt := some .nondetChoiceUnsupported }
      | none => r
    else (runLazy P.π P.F opts (engineStepFactor * fuel)).1

/-- Run `call procName(inputs; out lhs)` under `EvalM` with options `opts` and run fuel `fuel`
    from the store of `E` (an environment `Program.run` built) and its factory with the
    constructor of set values when no function body of the factory has an operator named
    `Set#lit` (`withSetLitChecked`), after declaring the targets (`targetInits`). The operators
    an axiom of `E.program` may constrain (`axiomOps`) are added to `opts.axiomOps`, so the run
    gives them no value where Core leaves theirs unspecified. A missing procedure is a stop for a
    missing procedure. No precondition is
    checked that `E.program` does not assert itself (`withPrecondChecks`). Each run evaluates its
    expressions with the lazy evaluator (`runCoreEvalLazyOn`), which gives an inline call the result
    of its body whatever the results of the arguments the body does not read, so that a condition a
    body tests guards the arguments it guards, at twice `opts.fuel`, whatever its run fuel
    (the module doc says why). A run without marks has `engineStepFactor * fuel` as its run fuel.

    Under `ChoicePolicy.halt` the program's choices are resolved (`resolveChoices`), and the run
    gives no value to an application whose value Core leaves unspecified (`unspecOps`: an integer
    division or remainder by zero, a destructor of another constructor) or to an application of a
    function standing for one outside its preconditions (`guardFallbacks`). That run is of the program with `stepMark` before each command, each condition test and each
    transfer of a block (`withStepMarks`), added after the branches into code that blocks every
    run are removed (`pruneProgram`), so that no mark separates a choice from the conditional that
    tests it, its choices then resolved, at `markedStepFactor * fuel`, and once more at
    `rerunFactor` times that fuel when it runs out of run fuel before it passes as many marks as
    the program with marks and its choices left does at that fuel (the module doc gives the
    bound). It is the result, unless it
    stops on an expression that did not evaluate (`haltOnNonValue`): then the run of the same
    program that gives these applications their values (`evalFactory`, the default bodies of
    `defineAdded`) runs too, and when it does not stop the same way (`sameHalt`) after the same
    number of events, the first run stops for a picked value (`EvalHalt.nondetChoiceUnsupported`). So
    the run stops when it evaluates such an operator at arguments outside its specified domain,
    inside the body of a recursive function too, and not because a function could apply one at other
    arguments. A bitvector division by zero keeps the value Core gives it.

    What does not depend on the call (the factories, the procedure tables) is built by
    `EvalPrep.of` at each call. `callEvalIn` takes it built, so that a caller that runs several
    calls from one environment builds it once, as `interpretEntriesEval` does for its entry
    points. -/
def callEval (opts : EvalOpts) (E : Env) (procName : String) (lhs : List Expression.Ident)
    (inputs : List Expression.Expr) (fuel : Nat) : EvalCallResult :=
  callEvalIn (EvalPrep.of opts E) E procName lhs inputs fuel

/-- Run the entry `proc` (a procedure without inputs) under `EvalM` as `callEval`, with targets
    named after its outputs, without precondition checks either. -/
def runEntryEval (opts : EvalOpts) (E : Env) (proc : Procedure) (fuel : Nat) : EvalCallResult :=
  callEval opts E proc.header.name.name proc.header.outputs.keys [] fuel

/-- `runEntryEval` from the `EvalPrep` `P` of its options and of `E` (`callEvalIn`). -/
def runEntryEvalIn (P : EvalPrep) (E : Env) (proc : Procedure) (fuel : Nat) : EvalCallResult :=
  callEvalIn P E proc.header.name.name proc.header.outputs.keys [] fuel

/-- What an `EvalM` interpretation of a program's entry points found: failures mapped to a source
    range (deduplicated, in discovery order), failures with no source range as
    `(procedure name, assert label)`, and the runs that stopped for another reason than a
    collected assertion failure, with the entry that stopped. -/
structure EvalInterpretOutcome where
  diagnostics : Array Strata.Message
  unmapped : Array (String × String)
  errors : Array (String × EvalHalt)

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

/-- Run `entries`, entry points of the type-checked program `prog`, under `EvalM` in call mode
    `mode` and with the assume policy `assumePolicy`, collecting assertion failures, from the
    environment of `prog` with its bodied functions inlined (`inlineBodiedFunctions`), as
    `interpretEntries` runs them, and with its preconditions asserted (`checkedProgram`)
    unless `prog` already holds those checks or `precondChecks` is false, for a program whose
    producer has already placed its own checks (Laurel guards each division at its source);
    with `false`, a call outside its function's domain takes the value `evalFactory` gives
    it, except that a recursive function with preconditions is still guarded by them (`checkedProgram`).
    The functions the checks add (`addedBodiless`) take the default of their output type
    (`defineAdded`), as `evalEntriesEnv` builds them. `fuel` is the run fuel, which bounds
    the steps of a statement-interpreter run (`interpretEntries`). The `EvalM` run of an entry
    has more: `engineStepFactor` times `fuel`, and under `ChoicePolicy.halt` (this function's
    policy) `markedStepFactor` times `fuel` for the run with marks and resolved choices, which
    reruns once at `rerunFactor` times that (`callEval`). So it reaches every command the
    statement interpreter reaches at `fuel`, and may finish where that interpreter runs out of
    fuel. Each expression is evaluated at twice the evaluation fuel of the environment
    (`callEval`). Failures are mapped back to source through their metadata. -/
def interpretEntriesEval (mode : CallMode) (assumePolicy : AssumePolicy) (prog : Program)
    (entries : List Procedure) (fuel : Nat) (precondChecks : Bool := true) :
    Except Strata.Message EvalInterpretOutcome := do
  let (_, _, E) ← evalEntriesEnv prog precondChecks
  let opts : EvalOpts := { fuel := E.exprEnv.config.fuel, assertPolicy := .collect,
                           assumePolicy, callMode := mode, choicePolicy := .halt }
  let P := EvalPrep.of opts E
  let mut diagnostics : Array Strata.Message := #[]
  let mut seen : Std.HashSet Strata.Message := {}
  let mut unmapped : Array (String × String) := #[]
  let mut errors : Array (String × EvalHalt) := #[]
  for p in entries do
    let procName := p.header.name.name
    let r := runEntryEvalIn P E p fuel
    for (label, _e, md) in r.failures do
      match Imperative.getFileRange md with
      | some fr =>
        let summary := md.getPropertySummary.getD "assertion"
        let dm := Strata.Message.withRange fr s!"{summary} does not hold"
        unless seen.contains dm do
          diagnostics := diagnostics.push dm
          seen := seen.insert dm
      | none => unmapped := unmapped.push (procName, label)
    if let some h := r.halt then
      errors := errors.push (procName, h)
  return { diagnostics, unmapped, errors }

end -- public section

end Program
end Core
