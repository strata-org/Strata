/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Env
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.InterpreterEvalLazy
public import Strata.Languages.Core.ResolveChoices
public import Strata.Languages.Core.SetLits
import Strata.Transform.PrecondElim

/-! # Running one call of a program's procedure under `EvalM`

`Program.callEval` runs one call of a procedure of a program, with given input values, from an
environment `Program.run` builds (`Strata.Languages.Core.ProgramEvalM` describes it with the
entry-point runner `Program.interpretEntriesEval`). It imports neither the statement evaluator nor
`Program.run`, so `Statement.Command.runCall` can run on it.

`Program.mayRestOnPicked` says whether the outcome of such a run may rest on a value the run
picked by default: a run under `ChoicePolicy.halt`, which stops before it reads one, observes
something else, or an output may hold one (the probe `pickProbe`, which reads the ghost
`Program.resolveChoices` keeps for each output).

Key definitions: `Program.procTable`, `Program.callArgsOf`, `Program.targetInits`,
`Program.axiomOps`, `Program.guardFallbacks`, `Program.withoutBodies`,
`Program.unspecOps`,
`Program.callEval`, `Program.runEntryEval`,
`Program.pickProbe`, `Program.mayRestOnPicked`. -/

namespace Core
namespace Program

open Imperative

public section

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
  | .assumeDidNotReduceToBool _ | .assertDidNotReduceToBool _ _ => true
  | _ => false

/-- Whether two halts are the same stop: the same constructor, with the same stop reason, the
    same assumption label, or the same assertion label and stop reason. -/
def sameHalt : EvalHalt → EvalHalt → Bool
  | .stuck r, .stuck r' => r == r'
  | .assumeDidNotReduceToBool l, .assumeDidNotReduceToBool l' => l == l'
  | .assertDidNotReduceToBool l r, .assertDidNotReduceToBool l' r' => l == l' && r == r'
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
  /-- Whether the run stopped at the assumption of the condition of the `check` it had just
      failed (`EvalState.stoppedAtFailedCheck`). -/
  stopsAfterFailedCheck : Bool := false

/-- The label and metadata of the failed `assert` that ended the run `r`: `r` stopped at a false
    assumption (`StopReason.assumptionFalseUnderReplay`) of the condition of the `check` it had
    just failed (`stopsAfterFailedCheck`), the newest failure it collected. An `assert` is checked and
    then assumed, so under `AssertPolicy.collect` a failed `assert` ends the run at the assumption
    of its condition (`EvalState.assumesFailedCheck`), whatever the assume policy, while a failed
    `check` lets it go on. A false `assume` elsewhere that reuses the label is no such end. -/
def EvalCallResult.failedAssertEnd? (r : EvalCallResult) : Option (String × MetaData Expression) :=
  match r.halt, r.failures.getLast? with
  | some (.stuck (.assumptionFalseUnderReplay l)), some (l', _, md) =>
    if l == l' && r.stopsAfterFailedCheck then some (l, md) else none
  | _, _ => none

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
  | .error h =>
    { halt := some h, failures, outputs := lhs.map (·, none),
      stopsAfterFailedCheck := st.stoppedAtFailedCheck },
   st.traceRev.length, markCount st.traceRev)

/-- Whether the run `r` stopped because its run fuel ran out. -/
def outOfSteps (r : EvalCallResult) : Bool :=
  r.halt matches some (.stuck .replayFuelExhausted)

/-- The factor by which the one rerun of a run that ran out of run fuel has more run fuel: each
    run is rerun at most once, so a call takes a bounded number of runs, each with at most
    `rerunFactor` times the run fuel of the first. -/
def rerunFactor : Nat := 4

/-- `run f`, and when it runs out of run fuel and the run `r` it replays did not, `run` once more
    at `rerunFactor * f`, so that a replay of `r` has the run fuel it needs to take the steps `r`
    took when it takes at most `rerunFactor` times as many. -/
def rerunCovering (run : Nat → EvalCallResult) (r : EvalCallResult) (f : Nat) : EvalCallResult :=
  let x := run f
  if outOfSteps x && !outOfSteps r then run (rerunFactor * f) else x

/-- How many steps of `EvalM`'s engine (`runInterp`) a run may take per statement step of the
    program, the unit of the run fuel a caller gives: a command takes one statement step, and so
    do the test of a conditional and each iteration of a loop's test and its return to it.
    `EvalM` opens a block around each branch of a conditional and around each loop body, and
    closes it in one more step, so an iteration of a loop with an empty body, two statement steps,
    takes it 5 steps, and each other statement at most one step more than its statement steps. -/
def engineStepFactor : Nat := 3

/-- How many steps a run of the program with `stepMark`s (`withStepMarks`) may take per statement
    step of the program (`engineStepFactor`): `engineStepFactor` times the most a mark adds per
    step of the program without them. A mark is a command, which takes 3 steps; it comes before a command (3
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
    gives them no value where Core leaves theirs unspecified. A missing procedure stops the run
    (`unsupportedCalleeNotFound`). No precondition is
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

/-- The name of the probe of the procedure named `n` (`pickProbe`). -/
def probeName (n : String) : String := "$__pickProbe$" ++ n

/-- The name of the probe's output that holds whether the output `x` may hold a picked value. -/
def pickedOf (x : Expression.Ident) : Expression.Ident := ⟨"$__picked$" ++ x.name, ()⟩

/-- The probe of a procedure `p` without type parameters: a procedure named `probeName` with the
    inputs of `p`, its outputs, and for each output `x` a Boolean output `pickedOf x`, whose body
    calls `p` and sets `pickedOf x` to the ghost `ghostOf x` that `resolveChoices` keeps for `x`,
    or to whether a ghost map `knownOf x i` of a map of `x` (`Records.posOf`, under the datatypes
    `recs`) leaves a key unmarked: whether `x` may hold a picked value. -/
def pickProbe (p : Procedure) (recs : Records := {}) : Option Procedure :=
  if p.header.typeArgs.isEmpty then
    let outs := p.header.outputs.keys
    let picks := outs.map fun x => (pickedOf x, (.bool : Lambda.LMonoTy))
    let ins := p.header.inputs.keys.map fun x => (HasFvar.mkFvar x : Expression.Expr)
    some { header := { p.header with name := ⟨probeName p.header.name.name, ()⟩,
                                     outputs := ListMap.ofList (p.header.outputs.toList ++ picks) }
           spec := default
           body := .structured (Statement.call p.header.name.name none
               (callArgsOf p outs ins) #[] ::
             (p.header.outputs.toList.map fun (x, ty) =>
               let unmarked := (recs.posOf ty).zipIdx.map fun (t, i) =>
                 isNot (.eq default (HasFvar.mkFvar (knownOf x i)) (boolMapE t true)) true
               Statement.set (pickedOf x)
                 ((disj (HasFvar.mkFvar (ghostOf x) :: unmarked)).getD
                   (HasFvar.mkFvar (ghostOf x))) #[])) false }
  else none

/-- `E` with the probes (`pickProbe`) of its procedures named `names` added. -/
def probeEnv (E : Env) (names : List String) : Env :=
  let recs := recordsOf E.program
  let ws := names.filterMap fun n => (procTable E.program n).bind (pickProbe · recs)
  { E with program := { E.program with decls := E.program.decls ++ ws.map fun w => .proc w #[] } }

/-- `probeEnv E names` and its `EvalPrep` at `opts` under `ChoicePolicy.halt`: the
    environment and the `EvalPrep` that the probes of the procedures `names` run from. -/
def probePrep (opts : EvalOpts) (E : Env) (names : List String) : Env × EvalPrep :=
  let E' := probeEnv E names
  (E', EvalPrep.of { opts with choicePolicy := .halt } E')

/-- What a run of a call observed: how it ended, the labels of the failures it collected, and
    the printed values of its outputs. -/
def EvalCallResult.obs (r : EvalCallResult) : Option String × List String × List (Option String) :=
  (r.halt.map (·.describe), r.failures.map (·.1),
    r.outputs.map fun (_, v) => v.map fun e => toString (Std.format e))

/-- `c`, the precondition of a safe destructor (an application of its tester), with the tester
    at the argument type of the destructor's type `ty` when `ty` is known: a destructor of a
    polymorphic datatype has its tester at a type with type variables, which `EvalM` does not
    evaluate. `none` when `ty` is not known and the tester's type has type variables. -/
def testerAt (ty : Option Lambda.LMonoTy) (c : Expression.Expr) : Option Expression.Expr :=
  match ty, c with
  | some (.tcons "arrow" [d, _]), .app m (.op m' t _) a =>
    some (.app m (.op m' t (some (.arrow d .bool))) a)
  | _, c => if ((opTyOf c).map (·.freeVars.isEmpty)).getD true then some c else none

/-- The value of the condition `e` when it reads no variable and evaluates at the factory `F`
    (`evalBounded`): the value the run computes for it. -/
def decideClosed (F : Lambda.Factory CoreLParams) (e : Expression.Expr) : Option Bool :=
  if (Lambda.LExpr.LExpr.getVars e).isEmpty then (evalBounded 1000 F (fun _ => none) e).bind boolOf?
  else none

/-- For an operator of `F` whose value Core leaves unspecified at some arguments and `ops` does
    not name, the condition on its arguments under which it does, for `Program.resolveChoices`:
    a zero divisor for an integer division or remainder operator (`intDivNames`), and the
    negation of the precondition of the safe destructor (its tester) for a destructor of a
    datatype with several constructors (`testerAt`; `true` where the tester cannot be typed);
    and `true` for a function of `fallbacks`, which stands for a function outside its
    preconditions (`guardFallbacks`) and has no value the program fixes. -/
def unspecCond (F : Lambda.Factory CoreLParams) (ops : List String)
    (fallbacks : Std.HashSet String := {}) : UnspecFn := fun o =>
  if fallbacks.contains o then some fun _ _ => some (boolExpr true)
  else if ops.contains o then none
  else if intDivNames.contains o then some fun _ => fun
    | [_, b] => some (.eq default b (.const default (.intConst 0)))
    | _ => none
  else if !Lambda.isDestructorName o then none
  else match F[Lambda.stripUnsafeDestructorSuffix o]? with
    | some f => match f.inputs, f.preconditions with
      | [(x, _)], p :: _ => some fun ty => fun
        | [a] => some (match testerAt ty p.expr with
          | some c => let c := subst [(x, a)] c
            ((decideClosed F c).map boolExpr |>.getD c) |> (isNot · true)
          | none => boolExpr true)
        | _ => none
      | _, _ => none
    | none => none

/-- The functions of `prog` with a body (taken from `body` when it gives one) that may apply an
    operator `unspec` covers, directly or through the functions with a body they apply,
    recursive ones included: the least set closed under that step, reached after at most one
    step per function. -/
def unspecFns (prog : Program) (unspec : UnspecFn)
    (body : String → Option Expression.Expr) : Std.HashSet String :=
  let one (f : Function) : List (String × List String) := match f.body with
    | some b => [(f.name.name, (Lambda.LExpr.getOps ((body f.name.name).getD b)).map (·.name))]
    | none => []
  let ops := prog.decls.flatMap fun
    | .func f _ => one f
    | .recFuncBlock fs _ => fs.flatMap one
    | _ => []
  let step (S : Std.HashSet String) : Std.HashSet String :=
    ops.foldl (fun S (n, os) =>
      if !S.contains n && os.any (fun o => (unspec o).isSome || S.contains o) then S.insert n
      else S) S
  let rec close : Nat → Std.HashSet String → Std.HashSet String
    | 0, S => S
    | k + 1, S => let S' := step S; if S'.size == S.size then S else close k S'
  close (ops.length + 1) {}

/-- The `EvalPrep` of `E` at `opts` under `ChoicePolicy.pickDefault` for a rerun that tracks
    picked values: with the program's choices resolved (`resolveChoices`) and, unlike stop mode,
    an application whose value Core leaves unspecified tracked as a picked value (`unspecCond`,
    for the operators the axioms of `E.program` do not constrain), as is an application of a
    function standing for one outside its preconditions (`guardFallbacks`) and an application of
    a function with a body that is not inlined (a recursive one) and may apply one of these
    (`unspecFns`). A run from it gives these applications their values and stops before a
    verdict, a guard, a precondition or the end of a body that reads one. -/
def markerPrep (opts : EvalOpts) (E : Env) : EvalPrep :=
  let P := EvalPrep.of { opts with choicePolicy := .pickDefault } E
  let body := fun n => P.F₀[n]?.bind (·.body)
  let base := unspecCond P.F₀ P.opts.axiomOps (guardFallbacks E.program)
  let inlined : Std.HashSet String := E.program.decls.foldl (init := {}) fun acc d => match d with
    | .func f _ => if f.body.isSome && !f.isRecursive then acc.insert f.name.name else acc
    | _ => acc
  let R := unspecFns E.program base body
  let unspec : UnspecFn := fun o => (base o).orElse fun _ =>
    if R.contains o && !inlined.contains o then some fun _ _ => some (boolExpr true) else none
  let prog := resolveChoices (evalDefaultChoice P.F) opts.callMode (opts.assumePolicy != .ignore)
    E.program (some unspec) (decideClosed P.F) body
  { P with π := contractStubTable (procTable prog),
           πMarked := lazyTable fun _ => withStepMarks prog }

/-- Whether the assertion failures of the runs `x` and `r`, by label, differ before the shorter
    list ends: neither list is a prefix of the other. -/
def failuresDiverge (x r : EvalCallResult) : Bool :=
  let a := x.failures.map (·.1)
  let b := r.failures.map (·.1)
  !(a.isPrefixOf b || b.isPrefixOf a)

/-- Whether the run `r` of `procName(inputs; out lhs)` may rest on a value it picked, as seen
    from the run from `Ps` and `strictE` and, when `r` finished and has outputs, from the probe
    of the procedure (`pickProbe`) run from `Pp`: the first observes something else than `r`
    (`EvalCallResult.obs`), or the probe finds an output that may hold a picked value or does
    not finish. Each of these runs replays `r`, once more with more run fuel when it runs out of
    run fuel and `r` did not (`rerunCovering`). For one that still runs out of it, only the
    assertion failures it collected before it stopped are compared with those of `r`
    (`failuresDiverge`): when they differ, `r` may rest on a picked value; when they do not, the
    answer is `none`, the replays ran out of run fuel before they could tell. -/
def pickedFromOf (Ps : EvalPrep) (E strictE : Env) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (r : EvalCallResult) (Pp : Thunk (Env × EvalPrep)) : Option Bool :=
  let strict := rerunCovering (callEvalIn Ps strictE procName lhs inputs) r fuel
  let outs : Option Bool := if r.halt.isSome || lhs.isEmpty then some false else
    match (procTable E.program procName).bind (pickProbe · (recordsOf E.program)) with
    | none => some true
    | some w =>
      let (E', P') := Pp.get
      let pr := rerunCovering
        (callEvalIn P' E' w.header.name.name (lhs ++ lhs.map pickedOf) inputs) r fuel
      if (pr.outputs.drop lhs.length).any (fun (_, v) =>
          v.any fun e => toString (Std.format e) == "true") then some true
      else if !pr.halt.isSome then some false
      else if !outOfSteps pr || failuresDiverge pr r then some true
      else none
  let strictOut := outOfSteps strict
  if outs == some true || (strict.obs != r.obs && (!strictOut || failuresDiverge strict r))
  then some true
  else if outs.isNone || strictOut then none
  else some false

/-- Whether the run `r` is marked as one that may rest on a picked value, from the answer `o`
    of a check of it (`pickedFromOf`, `mayRestOnPickedOf`): `o` when it tells; when the reruns
    ran out of run fuel before they could tell (`none`), marked when `r` finished or collected an
    assertion failure, which may rest on a picked value. A run whose only outcome is that it ran
    out of run fuel is not marked: each rerun has at least its run fuel, and its own stop already
    says it did not finish. -/
def markedOf (r : EvalCallResult) : Option Bool → Bool
  | some b => b
  | none => !outOfSteps r || !r.failures.isEmpty

/-- `pickedFromOf`, with `markedOf` applied. -/
def pickedFrom (Ps : EvalPrep) (E strictE : Env) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (r : EvalCallResult) (Pp : Thunk (Env × EvalPrep)) : Bool :=
  markedOf r (pickedFromOf Ps E strictE procName lhs inputs fuel r Pp)

/-- The `EvalPrep`s that track the applications whose value Core leaves unspecified
    (`markerPrep`): from `strictE`, and from the environment of the probes of the procedures
    `names` (`probeEnv E names`), with that environment. -/
def markerPreps (opts : EvalOpts) (E strictE : Env) (names : List String) :
    EvalPrep × Env × EvalPrep :=
  let E' := probeEnv E names
  (markerPrep opts strictE, E', markerPrep opts E')

/-- Whether the run `r` of `procName(inputs; out lhs)` at options `opts` from `E` may rest on a
    value it picked by default: the same call from `strictE` (`E`, or `E` without default bodies
    the caller added, such as those of `defineAdded`) under `ChoicePolicy.halt`, which stops
    before it reads a picked value or an application whose value Core leaves unspecified
    (`unspecOps`), observes something else (`EvalCallResult.obs`); or `r` finished and
    the probe of the procedure (`pickProbe`), run under `ChoicePolicy.halt`, finds an output that
    may hold a picked value or does not finish. The call from `strictE` runs from `Ps`, the
    `EvalPrep` of `{ opts with choicePolicy := .halt }` and `strictE` (`callEvalIn`), and the probe
    from `Pp`, by default `probePrep opts E [procName]`, built only when the probe runs
    (`pickedFrom`); and the same holds of the rerun that tracks the applications whose value
    Core leaves unspecified instead of stopping at them (`markerPreps`, `Pl`), which runs only
    when the first check holds. So the entry is marked when a verdict, a guard, a precondition or
    the end of a body of the rerun reads a value that was picked or that Core leaves
    unspecified, and not for such a value that no check reads. This is the design, not a
    theorem: no lemma relates the marker to the runs of the program. The answer is `none` when
    the replays ran out of run fuel before they could tell (`pickedFromOf`). -/
def mayRestOnPickedOf (Ps : EvalPrep) (opts : EvalOpts) (E strictE : Env) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (r : EvalCallResult)
    (Pp : Thunk (Env × EvalPrep) := .mk fun _ => probePrep opts E [procName])
    (Pl : Thunk (EvalPrep × Env × EvalPrep) := .mk fun _ => markerPreps opts E strictE [procName]) :
    Option Bool :=
  match pickedFromOf Ps E strictE procName lhs inputs fuel r Pp with
  | some false => some false
  | first =>
    let (Ls, E', Lp) := Pl.get
    match pickedFromOf Ls E strictE procName lhs inputs fuel r (.mk fun _ => (E', Lp)) with
    | some false => some false
    | some true => first
    | none => none

/-- `mayRestOnPickedOf`, with `markedOf` applied. -/
def mayRestOnPickedIn (Ps : EvalPrep) (opts : EvalOpts) (E strictE : Env) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (r : EvalCallResult)
    (Pp : Thunk (Env × EvalPrep) := .mk fun _ => probePrep opts E [procName])
    (Pl : Thunk (EvalPrep × Env × EvalPrep) := .mk fun _ => markerPreps opts E strictE [procName]) :
    Bool :=
  markedOf r (mayRestOnPickedOf Ps opts E strictE procName lhs inputs fuel r Pp Pl)

/-- `mayRestOnPickedIn` from the `EvalPrep` of `{ opts with choicePolicy := .halt }` and
    `strictE`. -/
def mayRestOnPicked (opts : EvalOpts) (E strictE : Env) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (r : EvalCallResult) : Bool :=
  mayRestOnPickedIn (EvalPrep.of { opts with choicePolicy := .halt } strictE) opts E strictE
    procName lhs inputs fuel r

end -- public section

end Program
end Core
