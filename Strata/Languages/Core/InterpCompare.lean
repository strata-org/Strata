/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProgramEvalM
public import Strata.Languages.Core.StatementEval
public import Lean.Data.Json

/-! # Comparing the two concrete interpreters

Core has two concrete interpreters: the statement interpreter `Statement.Command.runCall` (with
`Program.runEntry` and `Program.interpretEntries` over it), and `EvalM` (`runCoreEvalWith`,
`Program.callEval`), which follows the reference semantics (`runCoreEvalWith_sound`). This file
runs one call, or a program's entry points, through both and reports whether they agree. Both
run the same program: by default the program with its preconditions asserted
(`Program.checkedProgram`), as `Program.interpretEntriesEval` runs it; the declarations that
already carry those checks are kept as they are.

Two runs agree (`Obs.agrees`) when they collected the same assertion failures in the same order,
stopped on an assertion with the same label if either did, and produced the same output values
if both finished. Two runs that were both cut short (stopped for a reason other than an assertion
or finished with an output that is not a value) do not agree, whatever stopped each: neither
reached a verdict. A difference is classed (`Obs.diffKind`): both runs were cut short after the
same failures (`DiffKind.bothShort`); one run was cut short after a prefix of the other run's
failures, while the other was not, or was cut short after more failures (`DiffKind.legacyShort`,
`DiffKind.legacyRefused`, `DiffKind.evalMShort`, `DiffKind.evalMFalseAssume`); or another
difference (`DiffKind.other`). The statement
interpreter's cut-short runs are split by cause: it kept a term, an output that is not a value or a condition or expression it could not
reduce (`legacyShort`), or it stopped for another reason, such as an ill-formed call or a call
it cannot concretely execute (`Obs.refused`, `legacyRefused`). It keeps a term at an application
whose value Core leaves unspecified, such as a division by zero in a function body or contract
clause, whose precondition is a lemma and not a check of the run; `EvalM`, under
`ChoicePolicy.halt`, stops when it evaluates it (`Program.unspecOps`), so both runs are cut short
(`bothShort`). `EvalM`'s
cut-short runs that stop at a false
assumption are a class of their own (`evalMFalseAssume`): the statement interpreter does not emit
every assumption `EvalM` checks, such as the free preconditions of the entry procedure, which
the call semantics assumes.

A row also records whether `EvalM`'s observation may rest on a value it picked by default
(`Row.pickedDefault`, `evalMPicked`): the run reads, after the assertions it reports, an
application whose value Core leaves unspecified, which `EvalM` gives a default under
`ChoicePolicy.pickDefault` (its observation changes when `EvalM` gives every such application no
value), or it finished with an output
that may hold a picked value: an uninitialized variable, a `havoc`, or an output of a call run
as its contract (the ghost of the output that `Program.resolveChoices` tracks is set, in a run
of the probe `pickProbe`). Its assertion verdicts read no picked value: under
`ChoicePolicy.halt` a run stops before a check that may read one.

A row also records a failed precondition check that both runs reached after the same failures
(`Obs.sharedPrecondFailure`, `Row.cutAt`): past it the run applies a function outside its
domain, where the two interpreters may part.

When the environment variable `STRATA_COMPARE_ROUTES` names a file, `compareEntriesIfRequested`
and its call and entry forms append one JSON line per run to it, tagged with the value of
`STRATA_COMPARE_LABEL` (for instance the test file), or one line with the error when no
comparison ran; otherwise they do nothing. The test helpers that run the statement interpreter
call them, so running the tests with the variable set compares the two interpreters on every run
the tests make.

Key definitions: `Obs`, `Obs.agrees`, `DiffKind`, `Obs.diffKind`, `Obs.sharedPrecondFailure`,
`pickProbe`, `evalMPicked`, `compareCall`, `compareEntries`, `compareEntriesIfRequested`,
`compareCallIfRequested`, `compareEntryIfRequested`. -/

namespace Core
namespace InterpCompare

open Imperative

public section

/-- What a run observed: the labels of the assertion failures it collected, in order; the
    position among them of the first failure of a precondition check
    (`Program.isPrecondCheck`); the label of the assertion it stopped on; another reason it
    stopped, and whether the statement interpreter stopped there for a reason other than a
    condition or expression it could not reduce (an ill-formed call, a call it cannot concretely
    execute) or because an assumption is false; the values of the output targets when it
    finished, and whether each is a value. -/
structure Obs where
  failures : List String
  precondAt : Option Nat
  assertHalt : Option String
  stop : Option String
  refused : Bool := false
  falseAssume : Bool := false
  outputs : List String
  outputsAreValues : Bool
  deriving BEq, Lean.ToJson

/-- The position of the first failure whose metadata is that of a precondition check
    (`Program.isPrecondCheck`) among `failures`. -/
def precondAtOf (failures : List (String × Expression.Expr × MetaData Expression)) : Option Nat :=
  failures.findIdx? fun f => Program.isPrecondCheck f.2.2

/-- The label of the failed precondition check at which both runs stand at the same point: both
    collected the same failures up to it and it is the first failed precondition check of
    each. -/
def Obs.sharedPrecondFailure (a b : Obs) : Option String :=
  match a.precondAt, b.precondAt with
  | some i, some j =>
    if i == j && a.failures.take (i + 1) == b.failures.take (i + 1) then a.failures[i]? else none
  | _, _ => none

/-- Whether a run was cut short: it stopped for a reason other than an assertion, or finished
    with an output that is not a value. -/
def Obs.cutShort (o : Obs) : Bool :=
  o.stop.isSome || (o.assertHalt.isNone && !o.outputsAreValues)

/-- Whether two runs agree: same collected failures, same halting assertion, and the same
    outputs when both finished with values. Two runs that were both cut short (`Obs.cutShort`)
    do not agree (`DiffKind.bothShort`): neither reached a verdict. -/
def Obs.agrees (a b : Obs) : Bool :=
  !(a.cutShort && b.cutShort) && a.failures == b.failures && a.assertHalt == b.assertHalt &&
    match a.stop, b.stop with
    | none, none => a.assertHalt.isSome || a.outputs == b.outputs
    | _, _ => false

/-- How two runs that do not agree differ. -/
inductive DiffKind where
  /-- Both runs were cut short (`Obs.cutShort`) after the same failures, whatever stopped
      each: neither reached a verdict. -/
  | bothShort
  /-- The statement interpreter's run kept a term after a prefix of `EvalM`'s failures: it
      finished with an output that is not a value, or stopped on a condition or expression it
      could not reduce; and `EvalM`'s run was not cut short, or was cut short after more
      failures. -/
  | legacyShort
  /-- The statement interpreter's run stopped after a prefix of `EvalM`'s failures for another
      reason (`Obs.refused`), such as an ill-formed call or a call it cannot concretely execute,
      and `EvalM`'s run was not cut short, or was cut short after more failures. -/
  | legacyRefused
  /-- `EvalM`'s run was cut short after a prefix of the statement interpreter's failures, and
      the statement interpreter's run was not, or was cut short after more failures. -/
  | evalMShort
  /-- `EvalM`'s run stopped at a false assumption after a prefix of the statement
      interpreter's failures, and the statement interpreter's run, which did not stop there, was
      not cut short. -/
  | evalMFalseAssume
  /-- Another difference. -/
  | other
  deriving BEq, Repr, Lean.ToJson

/-- How the statement interpreter's run `l` and `EvalM`'s run `e` differ, when they do not
    agree. -/
def Obs.diffKind (l e : Obs) : Option DiffKind :=
  if l.agrees e then none
  else if l.cutShort && e.cutShort && l.failures == e.failures then some .bothShort
  else if l.cutShort && (!e.cutShort || l.failures.length < e.failures.length) &&
      l.failures.isPrefixOf e.failures then
    some (if l.refused then .legacyRefused else .legacyShort)
  else if e.cutShort && (!l.cutShort || e.failures.length < l.failures.length) &&
      e.failures.isPrefixOf l.failures then
    some (if e.falseAssume then .evalMFalseAssume else .evalMShort)
  else some .other

/-- The observation of a statement-interpreter run that ended in `E`, reading the targets
    `lhs`. -/
def legacyObs (E : Env) (lhs : List Expression.Ident) : Obs :=
  let failures := E.assertFailures.reverse.map (·.1)
  let precondAt := precondAtOf E.assertFailures.reverse
  match E.error with
  | none => { failures, precondAt, assertHalt := none, stop := none,
              outputs := lhs.map fun x => ((E.exprEnv.state.find? x).map fun v =>
                toString (Std.format v.2)).getD "<undefined>",
              outputsAreValues := lhs.all fun x => match E.exprEnv.state.find? x with
                | some v => Lambda.LExpr.isValue E.exprEnv.config.factory v.2
                | none => false }
  | some (.AssertFail label _ _) =>
    { failures, precondAt, assertHalt := some label, stop := none, outputs := [],
      outputsAreValues := true }
  | some e =>
    let msg := toString (EvalError.toFormat (P := Expression) e)
    let refused := !["did not reduce", "stuck redex"].any fun t => (msg.splitOn t).length > 1
    { failures, precondAt, assertHalt := none, outputs := [], outputsAreValues := true,
      stop := some (toString (EvalError.toFormat (P := Expression) e)), refused }

/-- The observation of an `EvalM` run. -/
def evalObs (r : Program.EvalCallResult) : Obs :=
  let failures := r.failures.map (·.1)
  let precondAt := precondAtOf r.failures
  match r.halt with
  | none => { failures, precondAt, assertHalt := none, stop := none,
              outputs := r.outputs.map fun (_, v) =>
                (v.map fun e => toString (Std.format e)).getD "<undefined>",
              outputsAreValues := r.outputs.all (·.2.isSome) }
  | some (.assertFailed arg) =>
    { failures, precondAt, assertHalt := some arg.label, stop := none, outputs := [],
      outputsAreValues := true }
  | some h => { failures, precondAt, assertHalt := none, stop := some h.describe, outputs := [],
                outputsAreValues := true,
                falseAssume := h matches .stuck (.assumptionFalseUnderReplay _) }

/-- One compared run: the procedure, both observations, whether they agree, how they differ
    (`Obs.diffKind`), the label of a failed precondition check both reached after the same
    failures (`Obs.sharedPrecondFailure`), whether `EvalM`'s observation may rest on a value it
    picked by default (`evalMPickedOf`), or else whether the runs that tell ran out of run fuel
    before they could (`pickedOutOfFuel`, with `pickedDefault` false), whether both runs ignored
    `assume`s, and the wall-clock
    nanoseconds of each run. Under ignored `assume`s neither run is a run of the reference
    semantics, which assumes them. -/
structure Row where
  proc : String
  legacy : Obs
  evalM : Obs
  agree : Bool
  diff : Option DiffKind
  cutAt : Option String
  pickedDefault : Bool
  pickedOutOfFuel : Bool
  ignoreAssumes : Bool
  legacyNs : Nat
  evalNs : Nat
  deriving Lean.ToJson

/-- `f ()` and the wall-clock nanoseconds its evaluation took. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

/-- The name of the probe of the procedure named `n` (`pickProbe`). -/
def probeName (n : String) : String := "$__pickProbe$" ++ n

/-- The name of the probe's output that holds whether the output `x` may hold a picked value. -/
def pickedOf (x : Expression.Ident) : Expression.Ident := ⟨"$__picked$" ++ x.name, ()⟩

/-- The probe of a procedure `p` without type parameters: a procedure named `probeName` with the
    inputs of `p`, its outputs, and for each output `x` a Boolean output `pickedOf x`, whose body
    calls `p` and sets `pickedOf x` to the ghost `Program.ghostOf x` that
    `Program.resolveChoices` keeps for `x`, or to whether a ghost map `Program.knownOf x i` of a
    map of `x` (`Program.Records.posOf`, under the datatypes `recs`) leaves a key unmarked: whether
    `x` may hold a picked value. -/
def pickProbe (p : Procedure) (recs : Program.Records := {}) : Option Procedure :=
  if p.header.typeArgs.isEmpty then
    let outs := p.header.outputs.keys
    let picks := outs.map fun x => (pickedOf x, (.bool : Lambda.LMonoTy))
    let ins := p.header.inputs.keys.map fun x => (HasFvar.mkFvar x : Expression.Expr)
    some { header := { p.header with name := ⟨probeName p.header.name.name, ()⟩,
                                     outputs := ListMap.ofList (p.header.outputs.toList ++ picks) }
           spec := default
           body := .structured (Statement.call p.header.name.name none
               (Program.callArgsOf p outs ins) #[] ::
             (p.header.outputs.toList.map fun (x, ty) =>
               let unmarked := (recs.posOf ty).zipIdx.map fun (t, i) =>
                 Program.isNot (.eq default (HasFvar.mkFvar (Program.knownOf x i))
                   (Program.boolMapE t true)) true
               Statement.set (pickedOf x)
                 ((Program.disj (HasFvar.mkFvar (Program.ghostOf x) :: unmarked)).getD
                   (HasFvar.mkFvar (Program.ghostOf x))) #[])) false }
  else none

/-- `E` with the probes (`pickProbe`) of its procedures named `names` added. -/
def probeEnv (E : Env) (names : List String) : Env :=
  let recs := Program.recordsOf E.program
  let ws := names.filterMap fun n => (Program.procTable E.program n).bind (pickProbe · recs)
  { E with program := { E.program with decls := E.program.decls ++ ws.map fun w => .proc w #[] } }

/-- `probeEnv E names` and its `Program.EvalPrep` at `opts` under `ChoicePolicy.halt`: what
    `evalMPicked` runs a probe from. With `P`, the `EvalPrep` of `E` at those options, the probes'
    one is `P` for the program with the probes (`Program.EvalPrep.withProgram`). -/
def probePrep (opts : EvalOpts) (E : Env) (names : List String)
    (P : Option Program.EvalPrep := none) : Env × Program.EvalPrep :=
  let E' := probeEnv E names
  (E', match P with
    | some P => P.withProgram E'.program
    | none => Program.EvalPrep.of { opts with choicePolicy := .halt } E')

/-- The names of the functions of the factory of `E`: the operators `evalMPicked`'s strict run
    gives no default. -/
def strictNames (E : Env) : List String :=
  E.exprEnv.config.factory.toArray.toList.map (·.name.name)

/-- Whether the assertion failures of the runs `x` and `r`, by label, differ before the shorter
    list ends: neither list is a prefix of the other. -/
def failuresDiverge (x r : Program.EvalCallResult) : Bool :=
  let a := x.failures.map (·.1)
  let b := r.failures.map (·.1)
  !(a.isPrefixOf b || b.isPrefixOf a)

/-- Whether the `EvalM` run `r` of `procName(inputs; out lhs)` at options `opts` from `E` may rest
    on a value it picked by default: the run from `strictE` (`E` without the default bodies
    `Program.defineAdded` gives) with no default for an application whose value Core leaves
    unspecified (`EvalOpts.axiomOps` naming every function of the factory) observes something
    else, or `r` finished and the probe of the procedure (`pickProbe`), run under
    `ChoicePolicy.halt`, finds an output that may hold a picked value or does not finish. The run
    from `strictE` runs from `Ps` (`Program.callEvalIn`), by default its `Program.EvalPrep`, and
    the probe from `Pp`, by default `probePrep opts E [procName]`, built only when the probe runs.
    Each of these runs replays `r`, once more with more run fuel when it runs out of run fuel and
    `r` did not (`Program.rerunCovering`). For one that still runs out of it, only the assertion
    failures it collected before it stopped are compared with those of `r` (`failuresDiverge`):
    when they differ, the run may rest on a picked value; when they do not, the answer is `none`,
    the replays ran out of run fuel before they could tell. -/
def evalMPickedOf (opts : EvalOpts) (E strictE : Env) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (r : Program.EvalCallResult)
    (Ps : Program.EvalPrep := Program.EvalPrep.of
      { opts with axiomOps := opts.axiomOps ++ strictNames E } strictE)
    (Pp : Thunk (Env × Program.EvalPrep) := .mk fun _ => probePrep opts E [procName]) :
    Option Bool :=
  let strict := Program.rerunCovering (Program.callEvalIn Ps strictE procName lhs inputs) r fuel
  let outs : Option Bool := if r.halt.isSome || lhs.isEmpty then some false else
    let probe (p : Procedure) := pickProbe p (Program.recordsOf E.program)
    match (Program.procTable E.program procName).bind probe with
    | none => some true
    | some w =>
      let picks := lhs.map pickedOf
      let (E', P') := Pp.get
      let pr := Program.rerunCovering
        (Program.callEvalIn P' E' w.header.name.name (lhs ++ picks) inputs) r fuel
      if (pr.outputs.drop lhs.length).any (fun (_, v) =>
          v.any fun e => toString (Std.format e) == "true") then some true
      else if !pr.halt.isSome then some false
      else if !Program.outOfSteps pr || failuresDiverge pr r then some true
      else none
  let strictOut := Program.outOfSteps strict
  if outs == some true || (evalObs strict != evalObs r && (!strictOut || failuresDiverge strict r))
  then some true
  else if outs.isNone || strictOut then none
  else some false

/-- `evalMPickedOf`, with a run whose replays ran out of run fuel before they could tell counted
    as one that may rest on a picked value. -/
def evalMPicked (opts : EvalOpts) (E strictE : Env) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (r : Program.EvalCallResult)
    (Ps : Program.EvalPrep := Program.EvalPrep.of
      { opts with axiomOps := opts.axiomOps ++ strictNames E } strictE)
    (Pp : Thunk (Env × Program.EvalPrep) := .mk fun _ => probePrep opts E [procName]) : Bool :=
  (evalMPickedOf opts E strictE procName lhs inputs fuel r Ps Pp).getD true

/-- Compare the call `procName(inputs; out lhs)` run by the statement interpreter in call mode
    `mode` from `E` with the same call run by `EvalM` (`Program.callEval`) at options `opts` from
    `evalE`, both at run fuel `fuel`; `strictE` is `evalE` without the default bodies
    `Program.defineAdded` gives (`evalMPicked`). The `EvalM` runs run from `P`, `Ps` and `Pp`, by
    default the `Program.EvalPrep`s of their options and environments (`Program.callEvalIn`,
    `probePrep`), so that a caller that compares several calls builds them once. -/
def compareCall (mode : CallMode) (E evalE : Env) (opts : EvalOpts) (procName : String)
    (lhs : List Expression.Ident) (inputs : List Expression.Expr) (fuel : Nat)
    (strictE : Env := evalE) (P : Program.EvalPrep := Program.EvalPrep.of opts evalE)
    (Ps : Program.EvalPrep := Program.EvalPrep.of
      { opts with axiomOps := opts.axiomOps ++ strictNames evalE } strictE)
    (Pp : Thunk (Env × Program.EvalPrep) := .mk fun _ => probePrep opts evalE [procName]) :
    IO Row := do
  let (l, legacyNs) ← timed fun _ => Statement.Command.runCall mode lhs procName inputs fuel E
  let (r, evalNs) ← timed fun _ => Program.callEvalIn P evalE procName lhs inputs fuel
  let lo := legacyObs l lhs
  let eo := evalObs r
  let picked := evalMPickedOf opts evalE strictE procName lhs inputs fuel r Ps Pp
  return { proc := procName, legacy := lo, evalM := eo, agree := lo.agrees eo,
           diff := lo.diffKind eo, cutAt := lo.sharedPrecondFailure eo,
           pickedDefault := picked.getD false, pickedOutOfFuel := picked.isNone,
           ignoreAssumes := opts.assumePolicy == .ignore, legacyNs, evalNs }

/-- Compare `entries`, entry points of the type-checked program `prog`, as
    `Program.interpretEntries mode prog entries fuel` runs them, with `EvalM` runs in call mode
    `mode` that collect assertion failures and ignore `assume`s, as the statement interpreter
    does there. Both run `prog` with its preconditions asserted (`Program.checkedProgram`) when
    `precondChecks` holds, and `EvalM` gives the functions the checks add the defaults of their
    output types (`Program.defineAdded`): the environments `Program.evalEntriesEnv` builds for
    `Program.interpretEntriesEval`. -/
def compareEntries (mode : CallMode) (prog : Program)
    (entries : List Procedure) (fuel : Nat) (precondChecks : Bool := true) :
    IO (Except Strata.Message (List Row)) := do
  match Program.evalEntriesEnv prog precondChecks with
  | .error e => return .error e
  | .ok (_, E0, E1) =>
    let E := Program.withInterpretedMaps
      { E0 with collectAllAssertFailures := true, ignoreAssumes := true }
    let opts : EvalOpts := { fuel := E0.exprEnv.config.fuel, assertPolicy := .collect,
                             assumePolicy := .ignore, callMode := mode, choicePolicy := .halt }
    let P := Program.EvalPrep.of opts E1
    let Ps := Program.EvalPrep.of { opts with axiomOps := opts.axiomOps ++ strictNames E1 } E0
    let Pp : Thunk (Env × Program.EvalPrep) :=
      .mk fun _ => probePrep opts E1 (entries.map (·.header.name.name)) (some P)
    let mut rows := #[]
    for p in entries do
      let (lhs, exprEnv) := Env.genVars (p.header.outputs.keys.map (·.name)) E.exprEnv
      rows := rows.push
        (← compareCall mode { E with exprEnv } E1 opts p.header.name.name lhs [] fuel E0 P Ps Pp)
    return .ok rows.toList

/-- Append the rows `rows`, tagged with `kind`, to the file `STRATA_COMPARE_ROUTES` names. -/
def logRows (path kind : String) (rows : List Row) : IO Unit := do
  let label := (← IO.getEnv "STRATA_COMPARE_LABEL").getD ""
  let h ← IO.FS.Handle.mk path .append
  for r in rows do
    h.putStrLn (Lean.Json.mkObj [("label", Lean.toJson label), ("kind", Lean.toJson kind),
      ("run", Lean.toJson r)]).compress

/-- Append a line recording that no comparison ran, with the message `e` of the failure that
    prevented it, tagged with `kind`, to the file `STRATA_COMPARE_ROUTES` names. -/
def logFailure (path kind : String) (e : Strata.Message) : IO Unit := do
  let label := (← IO.getEnv "STRATA_COMPARE_LABEL").getD ""
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn (Lean.Json.mkObj [("label", Lean.toJson label), ("kind", Lean.toJson kind),
    ("error", Lean.toJson (toString e))]).compress

/-- `compareEntries`, logged (`logRows`, or `logFailure` when no comparison ran) when
    `STRATA_COMPARE_ROUTES` is set; nothing otherwise. -/
def compareEntriesIfRequested (kind : String) (mode : CallMode)
    (prog : Program) (entries : List Procedure) (fuel : Nat) (precondChecks : Bool := true) :
    IO Unit := do
  let some path ← IO.getEnv "STRATA_COMPARE_ROUTES" | return
  match ← compareEntries mode prog entries fuel precondChecks with
  | .ok rows => logRows path kind rows
  | .error e => logFailure path kind e

/-- The options and the environment of the two runs compared from `E` in call mode `mode`:
    assertion failures collected or halting and `assume`s ignored or enforced as `E` does, and
    `E`'s program with its preconditions asserted when `precondChecks` holds
    (`Program.checkedProgram` at `F`). -/
def sides (mode : CallMode) (E : Env) (F : Lambda.Factory CoreLParams) (precondChecks : Bool) :
    Except Strata.Message (EvalOpts × Env) := do
  let program ← Program.checkedProgram E.program F precondChecks
  let assertPolicy : AssertPolicy := if E.collectAllAssertFailures then .collect else .halt
  let assumePolicy : AssumePolicy := if E.ignoreAssumes then .ignore else .enforce
  return ({ fuel := E.exprEnv.config.fuel, assertPolicy, assumePolicy, callMode := mode,
             choicePolicy := .halt },
    { E with program })

/-- `compareCall` of both runs from the environment `sides mode E F precondChecks` gives, logged
    (`logRows`, or `logFailure` when no comparison ran) when `STRATA_COMPARE_ROUTES` is set;
    nothing otherwise. -/
def compareCallIfRequested (kind : String) (mode : CallMode)
    (E : Env) (procName : String) (lhs : List Expression.Ident) (inputs : List Expression.Expr)
    (fuel : Nat) (F : Lambda.Factory CoreLParams := Core.Factory) (precondChecks : Bool := true) :
    IO Unit := do
  let some path ← IO.getEnv "STRATA_COMPARE_ROUTES" | return
  match sides mode E F precondChecks with
  | .error e => logFailure path kind e
  | .ok (opts, E') => logRows path kind [← compareCall mode E' E' opts procName lhs inputs fuel]

/-- `compareCallIfRequested` for the entry `p` (no inputs) as `Program.runEntry mode E p fuel`
    runs it: both runs write the outputs to the same fresh targets (`Env.genVars`). -/
def compareEntryIfRequested (kind : String) (mode : CallMode)
    (E : Env) (p : Procedure) (fuel : Nat) (F : Lambda.Factory CoreLParams := Core.Factory)
    (precondChecks : Bool := true) : IO Unit := do
  let some path ← IO.getEnv "STRATA_COMPARE_ROUTES" | return
  match sides mode E F precondChecks with
  | .error e => logFailure path kind e
  | .ok (opts, E') =>
    let (lhs, exprEnv) := Env.genVars (p.header.outputs.keys.map (·.name)) E'.exprEnv
    logRows path kind
      [← compareCall mode { E' with exprEnv } E' opts p.header.name.name lhs [] fuel]

end -- public section

end InterpCompare
end Core
