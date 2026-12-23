/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
import Std.Data.HashMap.AdditionalOperations

/-! # Erase procedures satisfying specific criteria -/

public section

namespace Core
namespace FilterProcedures

open Transform

/-- Statistics keys tracked by the filter procedures transformation. -/
inductive Stats where
  | visitedProcedures
  | erasedProcedures

#derive_prefixed_toString Stats "FilterProcedures"

/-- The names of the recursive functions of `prog` that the declarations a filter keeps reach:
    those the procedures `keepProc` keeps and the lemmas `keepLemma` keeps, any axiom or any
    `distinct` declaration mention, the functions named in `extra`, and those that the body,
    axioms, preconditions or measure of a function they reach mention, transitively. -/
@[expose] def reachedRecFunctions (prog : Program)
    (keepProc : Procedure → Imperative.MetaData Expression → Bool)
    (keepLemma : String → Imperative.MetaData Expression → Bool)
    (extra : List String := []) : Std.HashSet String :=
  let mentioned := extra ++ prog.decls.flatMap fun
    | .proc p md =>
      if keepProc p md then procCollect extractFunctionCallsFromExpr (fun _ => []) p else []
    | .lemma l md => if keepLemma l.name md then extractFunctionCallsFromExpr l.e else []
    | .ax a _ => extractFunctionCallsFromExpr a.e
    | .distinct _ es _ => es.flatMap extractFunctionCallsFromExpr
    | _ => []
  -- Every expression of a function counts, its measure and preconditions included: the
  -- function's termination checks mention the one and assume the others.
  let usesOf (f : Function) := (CoreIdent.toPretty f.name, f.exprs.flatMap extractFunctionCallsFromExpr)
  let fcg := buildCallGraph <| prog.decls.flatMap fun
    | .func f _ => [usesOf f]
    | .recFuncBlock fs _ => fs.map usesOf
    | _ => []
  let mentioned := (Std.HashSet.ofList mentioned).toList
  let reached := Std.HashSet.ofList (mentioned ++ fcg.getAllCalleesClosure mentioned)
  Std.HashSet.ofList <| prog.decls.flatMap fun
    | .recFuncBlock fs _ =>
      (fs.filter fun f => reached.contains (CoreIdent.toPretty f.name)).map (·.name.name)
    | _ => []

/--
Filter program to keep only target procedures, applying the specified transform
to them and pruning away all other procedures.
Caches the updated CallGraph (which is just dropping unreachable procedure
entries from the HashMap) to save computation.

A lemma listed in a procedure's `lemmas` is kept exactly when that procedure
is, and one listed in a function's `lemmas` is kept when the function is named
in `targetProcs`. So is the well-formedness procedure of a procedure's contract
(`PrecondElim.mkContractWFProc`) that the procedure lists in its `lemmas`: a procedure
marked as generated (`Procedure.isMarkedWFProc`) under a name `Procedure.isWFProcName`
recognizes. Another procedure listed there is kept only when it is needed anyway.
A lemma marked as a termination refusal (`Imperative.MetaData.isTerminationRefusal`) is
always kept, so that a recursive function that fails its termination check is still refused.
So is every termination check (`Imperative.MetaData.terminationObligation?`) of a recursive
function that the kept declarations reach (`reachedRecFunctions`). A program is verified against all of its
axioms, and a recursive function's definitional axioms are consistent only when it terminates,
so a run whose goals can see those axioms keeps the checks that would flag them.
Any other lemma, such as one the user wrote, is kept only when `keepUnlistedLemmas` is
true. Selective verification therefore checks only the requested procedures and
functions, their lemmas, the termination refusals and the termination checks of the recursive
functions they reach: its second pass, which sets `keepUnlistedLemmas` to false, drops every
other lemma.
-/
def run (prog : Program) (targetProcs : List String)
    (keepUnlistedLemmas : Bool := true) :
    CoreTransformM (Bool × Program) := do
  let cg := match (← get).cachedAnalyses.callGraph with
    | .some cg => cg
    | .none => prog.toProcedureCG
  let allNeededProcs := (targetProcs ++ cg.getAllCalleesClosure targetProcs).uniq
  let neededProcsSet := allNeededProcs.toArray.qsort (· < ·)
  let isNeededProc (procName : String) :=
    neededProcsSet.binSearch procName (· < ·) |>.isSome

  -- Create a program with target procedures + dependencies.
  let numProcsBefore := prog.decls.countP (fun | .proc _ _ => true | _ => false)
  let isNeeded (p : Procedure) := isNeededProc (CoreIdent.toPretty p.header.name)
  -- A kept procedure's well-formedness procedure, which it lists in `lemmas`, is
  -- kept with it. Only a generated one counts: marked, under a name `isWFProcName`
  -- recognizes. Such a procedure calls nothing and lists nothing, so keeping it needs
  -- no callees.
  let listedByNeeded := Std.HashSet.ofList <| prog.decls.flatMap fun
    | .proc p _ =>
      if isNeeded p then p.header.lemmas.filter (Procedure.isWFProcName p.header.name.name)
      else []
    | _ => []
  let keepProc (p : Procedure) (md : Imperative.MetaData Expression) :=
    isNeeded p || (listedByNeeded.contains p.header.name.name && Procedure.isMarkedWFProc md)
  let procLemmas := prog.decls.flatMap fun | .proc p _ => p.header.lemmas | _ => []
  let funcLemmas (f : Function) := if targetProcs.contains f.name.name then f.lemmas else []
  let keptLemmas := prog.decls.flatMap fun
    | .proc p md => if keepProc p md then p.header.lemmas else []
    | .func f _ => funcLemmas f
    | .recFuncBlock fs _ => fs.flatMap funcLemmas
    | _ => []
  let keepLemma (name : String) (md : Imperative.MetaData Expression) :=
    keptLemmas.contains name || md.isTerminationRefusal ||
      (keepUnlistedLemmas && !procLemmas.contains name)
  let reachedRecFns := reachedRecFunctions prog keepProc keepLemma
  let checksReachedTermination (md : Imperative.MetaData Expression) :=
    match md.terminationObligation? with
    | some (f, _, _) => reachedRecFns.contains f
    | none => false
  let prunedDecls := prog.decls.filter (fun decl =>
    match decl with
    | .proc p md => keepProc p md
    | .lemma l md => keepLemma l.name md || checksReachedTermination md
    | _ => true) -- Keep all other declarations
  let numProcsAfter := prunedDecls.countP (fun | .proc _ _ => true | _ => false)
  incrementStat s!"{Stats.visitedProcedures}" numProcsBefore
  incrementStat s!"{Stats.erasedProcedures}" (numProcsBefore - numProcsAfter)

  -- Update CallGraph so that filtered out procedures do not appear anymore
  let filter_cg (m : Std.HashMap String (Std.HashMap String Nat)) :=
    let m := m.filter (fun k _ => isNeededProc k)
    m.map (fun _ v => v.filter (fun k _ => isNeededProc k))
  let cg_new:CallGraph := {
    callees := filter_cg cg.callees
    callers := filter_cg cg.callers
  }

  modify (fun σ => { σ with
    cachedAnalyses := { σ.cachedAnalyses with callGraph := .some cg_new }})

  -- The program changed iff at least one procedure or lemma was filtered out.
  let changed := prunedDecls.length < prog.decls.length
  return (changed, { prog with decls := prunedDecls })

end FilterProcedures

/-- FilterProcedures pipeline phase: restricts the program to the target
    procedures and their transitive callees. Model-preserving because it
    only removes procedures without changing the semantics of the
    remaining ones.

    Its contract is declared, not proved: the argument for `wellFormedCalls` below needs the
    callee closure to be complete, and the filter computes it from the call graph cached in the
    transform state, which the contract's obligation lets be any graph. No phase leaves
    a stale graph behind: call elimination removes the edges it eliminates, procedure inlining
    only adds edges, and with no cached graph the filter builds one from the program. So the
    claim cannot be falsified through a pipeline, only by handing `runTransforms` an initial
    state with a wrong graph. -/
def filterProceduresPipelinePhase (procs : List String)
    (keepUnlistedLemmas : Bool := true) : PipelinePhase :=
  -- The filter removes procedures and lemmas and leaves the rest unchanged, so a
  -- fact that is checked one declaration at a time, like `noLoops`, still holds
  -- afterwards. `wellFormedCalls` checks each call against its callee, and still
  -- holds because the filter keeps every callee of a procedure it keeps: every call
  -- in the input names a declared procedure, so the callee closure is complete.
  modelPreservingPipelinePhase "filterProcedures" (maintainsIdentPrefixes := true)
    (requires := factSet![.typeAnnotated])
    -- `noAssertOnlyCheckAssume` is declared, like every fact of this phase: it keeps a sublist of
    -- the procedures, so it adds no `assert`. Proved outside the contract
    -- (`filter_keeps_everyProc`, in `noAssertsKept`).
    (preserves := factSet![.wellFormedCalls, .noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment,
                         .noBetaRedexes, .noPrecondsFromFuncs, .noNondetGuards,
                         .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .noInits, .exitsCovered,
                         .noCFGCycles, .opsResolved, .closedFunctionBodies,
                         .typesWellKinded, .typesWellKindedAtDeclared,
                         .triggerOpsInTriggers, .noAssertOnlyCheckAssume])
    fun prog => do
      let (changed, filtered) ← FilterProcedures.run prog procs (keepUnlistedLemmas := keepUnlistedLemmas)
      return (changed, filtered)

end Core

end -- public section
