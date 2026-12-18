/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.MarkerLabels
import Strata.Languages.Core.NameSets
import Strata.Languages.Core.StatementType
import Strata.Languages.Core.CallWF
import Strata.DL.Lambda.LExprType

/-! # Call Elimination Transformation -/

public section

namespace Core
namespace CallElim

open Core.Transform
open Imperative

/-- Statistics keys tracked by the call elimination transformation. -/
inductive Stats where
  | visitedCalls

#derive_prefixed_toString Stats "CallElim"

/-- Prefix of the opaque types call elimination uses to instantiate a callee's contract. It is
    not reserved: when the program may use it, the types are named apart from the program's
    names with it, type parameters included. -/
@[expose] def callElimTyPrefix : String := "$__cety"

/-- Label prefix for call-elimination assert statements. -/
def callElimAssertPrefix : String := callElimPrefix ++ "Assert_"

/-- The phase name the precondition checks call elimination adds are marked with
    (`MetaData.markGenerated`): its origin map reports them on lines of their own. -/
@[expose] def generatedMark : String := "callElim"

/-- `c`, marked as a check call elimination generated when it is an assert or a check. -/
def markGeneratedAssert : Command → Command
  | .cmd (.assert l e md) => .cmd (.assert l e (md.markGenerated generatedMark))
  | .cmd (.check l e md) => .cmd (.check l e (md.markGenerated generatedMark))
  | c => c

/-- The callee instance whose contract replaces a call to `proc` with type arguments `tys`
    (`callElimCall`): the instance by `tys` when it exists and `tys` are determined (not
    `Lambda.LTys.undetermined`), else the instance by the substitution `S`. Its body is dropped,
    since only its signature and contract are read. -/
@[expose] def calleeInstance (proc : Procedure) (tys : List Expression.Ty) (S : Lambda.Subst) :
    Procedure :=
  match Procedure.instantiateTypes { proc with body := .abstract } tys,
      Lambda.LTys.undetermined tys with
  | some q, Bool.false => q
  | _, _ => Procedure.mapTys { proc with body := .abstract } (Lambda.LMonoTy.subst S) []

/--
The call elimination kernel: replace the call `procName(callArgs)` (with call-site metadata `md`)
by the callee's contract, as a flat sequence of commands: `init`s for the argument, output and
`old` temporaries, check-only assertions (`check`s) of the non-free preconditions, each
followed by its `assume` (`callElimPrePrefix`), and `assume`s of the free ones, in order,
`havoc`s of the call's outputs, and
`assume`s of the postconditions. It introduces no control flow, so the result can replace the
call in a structured body or in a CFG block alike. `vt` gives the declared types of the
variables in scope at the call, `taken` the type names the callee's opaque types must avoid,
and `takenVars` the names the temporaries and the labels of the generated assertions and
postcondition assumptions avoid: the program's internal names under `callElimPrefix`
(`CallElim.takenLabels`), its labels among them, so that no generated label is a label of the
program. The temporaries are named under the prefix `pfx`, and the opaque types under the prefix
`typfx`.
-/
def callElimCall (pfx typfx : String) (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes)
    (procName : String)
    (tyArgs : Option (List Expression.Ty)) (callArgs : List (CallArg Expression))
    (md : Imperative.MetaData Expression) : CoreTransformM (List Command) := do
  let lhs := CallArg.getLhs callArgs
  incrementStat s!"{Stats.visitedCalls}"

  let some p := (← get).currentProgram | throw (md.toDiagnostic "program not available")

  let some proc := Program.Procedure.find? p procName
    | throw (wellFormedCallsBreach "Call elimination" md
        (undeclaredProcedureMessage procName))
  if let some msg := callArgsError? procName proc callArgs then
    throw (wellFormedCallsBreach "Call elimination" md msg)

  -- Checks the call's type arguments against its arguments, and gives the type parameters the
  -- call does not determine fresh opaque types.
  let tySubst ←
    callTypeSubstOrBreach "Call elimination" md typfx taken vt proc callArgs tyArgs
  -- The instance of the callee the call runs when the type arguments determine it, else the
  -- instance by `tySubst` (`calleeInstance`).
  let cproc := calleeInstance proc (tyArgs.getD []) tySubst

  -- The callee's signature, instantiated.
  let instantiatedInputs : @Lambda.LMonoTySignature Unit := cproc.header.inputs
  let instantiatedOutputs : @Lambda.LMonoTySignature Unit := cproc.header.outputs
  let args := typedInputExprs instantiatedInputs callArgs

  -- Identify output parameters that also appear as input parameters
  -- and are referenced via "old" in postconditions.
  let postExprs := cproc.spec.postconditions.values.map Imperative.Check.expr
  let inputNames := instantiatedInputs.keys
  let outputNames := instantiatedOutputs.keys
  -- Inout params referenced via "old" in a postcondition, paired as
  -- (caller argument variable, callee parameter name). The variable is the
  -- `inout` argument at the parameter's input position, whose value on entry
  -- is the parameter's `old` value. The caller variable drives the
  -- snapshot init; the callee parameter drives the type lookup and the
  -- "old" substitution key that appears in the spec.
  let oldPairs := (inputNames.zip (CallArg.inputArgs callArgs)).filterMap
    fun (param, arg) => match arg with
      | .inoutArg v =>
        if outputNames.contains param && -- Inout param (an input that is also an output)
            postExprs.any (fun e => Lambda.LExpr.freeVars e |>.any
              (fun (id, _) => id == CoreIdent.mkOld param.name)) then
          some (v, param)
        else none
      | _ => none
  let oldVars := oldPairs.map (·.1)

  let genArgTrips :=
    genArgExprIdentsTrip pfx takenVars
      (Lambda.LMonoTySignature.toTrivialLTy instantiatedInputs) args
  let argTrips
      : List ((Expression.Ident × Expression.Ty) × Expression.Expr)
      ← genArgTrips

  let genOutTrips :=
    genOutExprIdentsTrip pfx takenVars
      (Lambda.LMonoTySignature.toTrivialLTy instantiatedOutputs) lhs
  let outTrips
      : List ((Expression.Ident × Expression.Ty) × Expression.Ident)
      ← genOutTrips

  -- Generate fresh variables for "old g" (one per modified variable in lhs).
  -- For input/output parameters, look up types from the callee's inputs.
  let oldParams := oldPairs.map (·.2)
  let genOldIdents ← genOldExprIdents pfx takenVars oldVars
  let oldTys ← oldParams.mapM fun param => do
    match instantiatedInputs.find? param with
    | some ty => pure (Lambda.LTy.forAll [] ty)
    | none => throw (Strata.Message.fromFormat f!"failed to find type for {Std.format param}")
  let oldTripsRaw := (genOldIdents.zip oldTys).zip oldVars
  let oldGVars := oldParams.map (fun p => CoreIdent.mkOld p.name)
  let oldTrips := (genOldIdents.zip oldTys).zip oldGVars

  -- initialize/declare the newly generated variables
  let argInit := createInitCmds argTrips md
  let outInit := createInitVarCmds outTrips md
  let oldInit := createInitVarCmds oldTripsRaw md

  -- Substitute "old g" in postconditions:
  -- For input-only parameters (not in outputs): old g == the argument value.
  let inputOnlyOldSubst : Map Expression.Ident Expression.Expr :=
    (instantiatedInputs.keys.zip args).filterMap fun (paramId, argExpr) =>
      let oldVar := CoreIdent.mkOld paramId.name
      if !outputNames.contains paramId &&
         postExprs.any (fun e => Lambda.LExpr.freeVars e |>.any
           (fun (id, _) => id == oldVar))
      then some (oldVar, argExpr)
      else none
  let oldSubst := createOldVarsSubst oldTrips ++ inputOnlyOldSubst

  -- Substitute the "old" actuals in the instantiated postconditions. Instantiating first
  -- matters: `substFvars` splices in caller-side expressions (`inputOnlyOldSubst` maps
  -- `old param` to the actual argument) whose type annotations — e.g. a caller's own type
  -- variable that happens to share the callee's spelling — must not be renamed.
  let postconditions : List Expression.Expr := cproc.spec.postconditions.values.map
    (fun c => Lambda.LExpr.substFvars c.expr oldSubst)

  -- generate havoc for output variables
  let havocs := createHavocCmds lhs md

  -- construct substitutions for argument and return
  let arg_subst : List (Expression.Ident × Expression.Expr)
                := (ListMap.keys instantiatedInputs).zip $ createTypedFvars argTrips.unzip.fst
  let ret_subst : List (Expression.Ident × Expression.Expr)
                := (ListMap.keys instantiatedOutputs).zip $
                    createTypedFvars (outTrips.map fun ((_, ty), x) => (x, ty))

  -- The preconditions as the call semantics emits them (`Imperative.Calls.preconditionEvents`),
  -- clause by clause: a non-free one is checked (a check-only assertion, `Cmd.check`), then
  -- assumed; the assumption's label is the check's with `callElimPrePrefix`, so it draws no
  -- generated name of its own, and it stands for that check (`MetaData.withAssumedChecks`). A
  -- free one, trusted at every call, is only assumed.
  let asserts ← cproc.spec.preconditions.toList.flatMapM fun (l, check) => do
    if check.attr == .Free then
      let newLabel ← genIdent l (fun s => s!"{callElimPrePrefix}{s}")
      pure [.cmd (.assume newLabel.toPretty
        (Lambda.LExpr.substFvars check.expr (arg_subst ++ ret_subst)) check.md)]
    else
      return (← createAssertCmds [(l, check)] (arg_subst ++ ret_subst) md
          callElimAssertPrefix takenVars).flatMap fun c =>
        match c with
        | .cmd (.check l e amd) =>
          [markGeneratedAssert (.cmd (.check l e amd)),
            .cmd (.assume (callElimPrePrefix ++ (l.drop callElimAssertPrefix.length).toString)
              e (amd.withAssumedChecks [Imperative.AssumedCheck.of l amd]))]
        | _ => [c]
  -- For postconditions, filter out input substitutions for inout params
  -- (already covered by ret_subst with post-call values).
  let arg_subst_filtered := arg_subst.filter fun (id, _) =>
    !(ListMap.keys instantiatedOutputs).contains id
  let assumes ← createAssumeCmds
                  (Procedure.Spec.updateCheckExprs postconditions cproc.spec.postconditions)
                  (ret_subst ++ arg_subst_filtered)
                  md
                  (if proc.body.isOpaque then callElimPostPrefix else callElimAssumePrefix)
                  proc.postconditionIsChecked
                  takenVars
  -- Update cached CallGraph
  let σ ← get
  match σ.cachedAnalyses.callGraph, σ.currentProcedureName with
  | .some cg, .some callerName =>
    let cg' ← (cg.decrementEdge callerName procName).mapError Strata.Message.fromString
    set { σ with
        cachedAnalyses := { σ.cachedAnalyses with
          callGraph := .some cg'}}
  | .some _, .none =>
    set { σ with
        cachedAnalyses := { σ.cachedAnalyses with callGraph := .none }}
  | _, _ => set σ

  -- A call that havocs outputs of a callee that is not opaque and has no postconditions gets one
  -- marked assumption `true` after the havocs (`callElimHavocPrefix`), as if the callee had
  -- `ensures true`, so that a path through the havocked outputs carries a call-elimination
  -- marker. A call without outputs havocs
  -- nothing and gets none, and so does a call to an opaque callee: callers know it only through
  -- its contract, which is the call semantics.
  let assumes ← if assumes.isEmpty && !proc.body.isOpaque && !lhs.isEmpty then do
      let havocMark ← genIdent "call" (fun s => s!"{callElimHavocPrefix}{s}")
      pure [.cmd (.assume havocMark.toPretty (Lambda.LExpr.true default) md)]
    else pure assumes
  return argInit ++ outInit ++ oldInit ++ asserts ++ havocs ++ assumes

/-- Call elimination on a single command: a `call` is replaced by its callee's contract
    (`callElimCall`); every other command is declined (`.none`). -/
def callElimCommand (pfx typfx : String) (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (c : Command) :
    CoreTransformM (Option (List Command)) :=
  match c with
  | .call procName tyArgs callArgs md =>
    .some <$> callElimCall pfx typfx taken takenVars vt procName tyArgs callArgs md
  | _ => return .none

/--
Call elimination on a single statement, given the declared types `vt` of the variables in scope,
the type names `taken` the opaque types of a call must avoid, and the variable names
`takenVars` its temporaries must avoid: a `call` statement is
rewritten by `callElimCommand`; every other statement returns `.none` so that `runStmtsRecTyped`
traverses into it.
-/
def callElimCmd (pfx typfx : String) (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (s : Statement) : CoreTransformM (Option (List Statement)) := do
    match s with
      | .cmd c => return (← callElimCommand pfx typfx taken takenVars vt c).map (·.map .cmd)
      | _ => return .none

/-- The internal names of `p` that start with `callElimPrefix` (`Program.internalNames`), among
    them every label of `p` that does. The assertions and assumptions call elimination
    generates avoid them, so that no generated label is a label of `p`. -/
@[expose] def takenLabels (p : Program) : List String :=
  (namesWithPrefix p.internalNames callElimPrefix).toList

/-- The prefix call elimination names the temporaries of `p` under: `callElimPrefix`, or its
    shortest extension by underscores that no internal name of `p` starts with
    (`Program.freshPrefix`). -/
@[expose] def chosenPrefix (p : Program) : String := p.freshPrefix callElimPrefix

/-- The prefix call elimination names the opaque types of `p` under: `callElimTyPrefix`, or its
    shortest extension by underscores that no internal name of `p` starts with
    (`Program.freshPrefix`). -/
@[expose] def chosenTyPrefix (p : Program) : String := p.freshPrefix callElimTyPrefix

/-- Call Elimination for an entire program by walking through all procedure
bodies, structured ones and the blocks of CFG ones. The temporaries are named under the prefix
`pfx` and the opaque types under the prefix `typfx`, by default `chosenPrefix p` and
`chosenTyPrefix p`, which no internal name of `p` starts with, so no temporary or opaque type is
a name of `p` and no name of `p` is collected for them to avoid. The labels of the generated
assertions and postcondition assumptions avoid `labels`, by default the program's internal
names under `callElimPrefix` (`takenLabels`); a caller that has walked the program already
passes them. -/
def callElim' (p : Program) (pfx : String := chosenPrefix p)
    (typfx : String := chosenTyPrefix p) (labels : List String := takenLabels p) :
    CoreTransformM (Bool × Program) :=
  let takenVars := ({} : Std.HashSet String).insertMany labels
  declareGeneratedTypes typfx {}
    (runProgramTyped (targetProcList := .none) (callElimCmd pfx typfx {} takenVars) p
      (cfgCmd := some (callElimCommand pfx typfx {} takenVars)))

/-- The names under and apart from which the call elimination phase draws its names in `p`, as
    `callElim' p (chosenPrefix p) (chosenTyPrefix p)` does: the prefix of the temporaries, the
    prefix of the opaque types, the opaque type names to avoid (none, since no name of `p` starts
    with that prefix) and the labels to avoid (`takenLabels`). -/
def phaseNames (p : Program) : String × String × Std.HashSet String × Std.HashSet String :=
  let names := p.internalNames
  (Strata.Name.freshPrefix names callElimPrefix, Strata.Name.freshPrefix names callElimTyPrefix,
    {}, ({} : Std.HashSet String).insertMany (namesWithPrefix names callElimPrefix).toList)

end CallElim

end Core

-- NB: workaround for the fact that Core is both a module and a dialect.
def coreCallElimCmd :=
  Core.CallElim.callElimCmd Core.CallElim.callElimPrefix Core.CallElim.callElimTyPrefix

end -- public section
