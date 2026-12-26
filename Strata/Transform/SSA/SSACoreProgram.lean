/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.Passive.CoreProgram
public import Strata.Languages.Core.PipelinePhase
public import Strata.Transform.SSA.SSA
public import Strata.Transform.FuncsUnchanged

/-! # The SSA phase on Core procedures and programs

The SSA phase of `Imperative.WP.ssaEntry` lifted to Core procedures and programs: the SSA phase
of a procedure (`ssaLoopFree`, `ssaProc`: every parameter of `Procedure.entryParams` to a fresh
name, and every `old x` of `Procedure.oldAliases` to the entry name of `x`) and of a program
(`ssaProgram`), the SSA phase of a program with the names of a factory's functions reserved
(`Core.ssaProgramOf`), and the pipeline phase that runs it (`Core.ssaPipelinePhase`).

Key definitions: `ssaLoopFree`, `ssaProgram`, `Core.ssaPipelinePhase`. -/

namespace Core
namespace WP

open Imperative Imperative.BigStep Imperative.WP Lambda

public section

/-- **The SSA phase of a guarded statement list** `lay` of the procedure `p`: `ssaEntry` with the
    parameter types of `p`, its parameters (`Procedure.entryParams`) and the aliases `old x` of
    its in-out parameters (`Procedure.oldAliases`), the fresh names avoiding every identifier of
    `lay` and of the parameters of `p` and every name of `G`, operator applications on constants
    evaluated under the factory `fac`. -/
@[expose] def ssaLoopFree (fac : Lambda.Factory CoreLParams) (G : IdSet Expression)
    (p : Procedure) (lay : Statements) : Except String (Ren Expression × SOut Expression) :=
  ssaEntry fac G p.paramTys p.entryParams p.oldAliases lay

/-- The SSA phase of one procedure of a guarded program under the factory `fac`: an obligation
    procedure of the same name without parameters. An abstract procedure has no body to check,
    and call elimination has removed every call to it, so it produces no declaration (`none`). -/
@[expose] def ssaProc (fac : Lambda.Factory CoreLParams) (G : IdSet Expression) (q : Procedure) :
    Except String (Option Decl) := do
  match q.body with
  | .cfg _ _ => throw s!"SSA: procedure '{q.header.name.name}' has a CFG body"
  | .structured lay _ =>
    let (_, so) ← ssaLoopFree fac G q lay
    pure (some (Decl.obligationProc q.header.name so.out))
  | .abstract => pure none

/-- **The SSA phase of a program** under the factory `fac`: every procedure through `ssaProc`
    (an abstract procedure dropped), its fresh names avoiding the names of `reserved` and those
    the program declares (one hash set built once); every other declaration kept, in order. -/
@[expose] def ssaProgram (fac : Lambda.Factory CoreLParams) (reserved : List Expression.Ident)
    (mid : Program) : Except String Program := do
  let G := IdSet.ofList (avoidOf [] (reserved ++ declNames mid))
  let decls ← mid.decls.mapM fun d => match d with
    | .proc q _ => ssaProc fac G q
    | d => pure (some d)
  pure { mid with decls := decls.filterMap id }

-- The theorems that the phase keeps the program's functions stay beside the phase rather than
-- in a properties file: its contract (`preserves_ok`) is proved with them, in this file.
/-- `ssaProc` gives a procedure, which declares no function. -/
private theorem ssaProc_funcs {fac : Lambda.Factory CoreLParams} {G : IdSet Expression} {q : Procedure}
    {d : Decl} (h : ssaProc fac G q = .ok (some d)) : d.funcs = [] := by
  unfold ssaProc at h
  split at h
  · cases h
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Option.some.injEq] at h
      subst h; rfl
  · simp [pure, Except.pure] at h

/-- `ssaProgram` keeps the program's functions: it rewrites or drops procedures only. -/
private theorem ssaProgram_funcs {fac : Lambda.Factory CoreLParams} {reserved : List Expression.Ident}
    {mid p' : Program} (h : ssaProgram fac reserved mid = .ok p') :
    ∀ d' ∈ p'.decls, ∃ d ∈ mid.decls, d'.funcs = d.funcs := by
  unfold ssaProgram at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  · rename_i rs hrs
    simp only [Except.ok.injEq] at h
    subst h
    refine funcs_of_mapM_option (fun d d' hd => ?_) hrs
    split at hd
    · rw [ssaProc_funcs hd]; rfl
    · simp only [Except.ok.injEq, Option.some.injEq] at hd
      subst hd; rfl

end -- public section

end WP

open Strata

public section

/-- **The SSA phase of a program** (`Core.WP.ssaProgram`): each guarded procedure becomes an
    obligation procedure of the same name; operator applications on constants are evaluated
    under the factory of the WP pipeline on the program (`Core.wpFactory`), and the names the
    phase introduces avoid the names of the factory's functions and those the program
    declares. -/
def ssaProgramOf (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) : Except Message Program := do
  let factory ← wpFactory moreFns program
  let reserved := factory.toArray.toList.map (·.name)
  match WP.ssaProgram factory reserved program with
  | .ok p => return p
  | .error e => throw (Message.fromString e)

/-- `ssaProgramOf` keeps the program's functions. -/
private theorem ssaProgramOf_funcs {program p' : Program} {moreFns : Lambda.Factory CoreLParams}
    (h : ssaProgramOf program moreFns = .ok p') :
    ∀ d' ∈ p'.decls, ∃ d ∈ program.decls, d'.funcs = d.funcs := by
  unfold ssaProgramOf at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · rename_i q hq
      simp only [Except.ok.injEq] at h
      subst h
      exact WP.ssaProgram_funcs hq
    · cases h

/-- The transform of the SSA pipeline phase. -/
@[expose] def ssaTransform (moreFns : @Lambda.Factory CoreLParams) :
    Program → Transform.CoreTransformM (Bool × Program) :=
  liftDiagTransform (ssaProgramOf · moreFns) fun err =>
    { err with message := s!"❌ SSA error.\n{err.message}" }

/-- The SSA pipeline phase: each guarded procedure becomes an obligation procedure. It emits
    only `init`, `assume`, `assert`, `cover` and `ite *`, and no `set`; it drops the
    procedures' specifications, so it requires none. The obligation program declares its
    variables in place, so it does not establish `noInits`, and `commonSubexprElim`, which
    requires `noInits`, cannot follow it. It requires every `ite` arm to contain an obligation:
    it drops an arm without one and inlines the other arm, so a run through the dropped arm
    would be replayed by running the other arm's definitions. It keeps every obligation and
    emits an `ite *` only when both arms are nonempty, so its output keeps that fact. -/
def ssaPipelinePhase
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : PipelinePhase :=
  { modelPreservingPipelinePhase "ssa" (maintainsIdentPrefixes := true)
    (requires := factSet![.noCFGBodies, .noProcedureContracts, .typeAnnotated, .treeForm,
      .armsHaveObligations])
    (establishes := factSet![.staticSingleAssignment, .hasObligationForm])
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .noPrecondsFromFuncs, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered,
                         .armsHaveObligations, .onlySmtStrings, .closedFunctionBodies,
                         .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                         .triggerOpsInTriggers])
    (ssaTransform moreFns)
    with
    transform := ssaTransform moreFns
    establishes := factSet![.staticSingleAssignment, .hasObligationForm]
    -- `closedFunctionBodies`, `groundFunctionBodies`: proved, since it touches no function
    -- (`ssaProgramOf_funcs`). `typesWellKindedAtDeclared`, `opsCoreOrMonotyped`, `triggerOpsInTriggers`,
    -- which `stringsToSmt` requires after it, are not proved, like the phase's other facts.
    -- Believed true: the fresh variables it declares take the types of those they rename, and
    -- it writes no operator or trigger it did not read, but for constants it evaluates.
    unproved := funcsOnlyProved
    establishes_ok := by
      intro _ _ _ _ _ _ _ f hf hu
      have hr := readsOnlyFunctions_of_not_mem_funcsOnlyProved hu
      exfalso
      revert hf hr
      cases f <;> decide
    preserves_ok := by
      intro f _ hu p s _ hp b p' s' hrun
      exact ProgramFact.holds_of_funcs_subset (readsOnlyFunctions_of_not_mem_funcsOnlyProved hu)
        (liftDiagTransform_funcs (fun _ _ h => ssaProgramOf_funcs h) hrun) hp }

end -- public section

end Core
