/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.Passive.CoreProgram
public import Strata.Languages.Core.PipelinePhase
public import Strata.Transform.WP.WP
public import Strata.Transform.FuncsUnchanged

/-! # The WP phase on Core procedures and programs

The WP phase of `Imperative.WP.wpEntry` lifted to Core procedures and programs:

* the check of the syntactic conditions the WP phase relies on (`checkLoopFree`), on the
  contract-wrapped body of a procedure (`Procedure.contractWrapped`);
* the global names the procedures of a program avoid (`programGlobals`);
* the WP phase of a procedure (`wpLoopFree`, `wpProc`: same header, empty contract, the guarded
  program as body) and of a program (`wpProcsProgram`: one guarded procedure per procedure that
  is not an obligation unit, `isObligationUnit`, every other declaration kept), and the
  declaration phase and the WP phase of a program in sequence (`wpProgramWith`);
* the WP phase of a program with the names of a factory's functions reserved
  (`Core.wpProgram`), and the pipeline phase that runs it (`Core.wpPipelinePhase`).

Their properties are in `WPCoreProgramProps.lean`.

Key definitions: `checkLoopFree`, `wpLoopFree`, `wpProcsProgram`, `wpProgramWith`,
`Core.wpPipelinePhase`. -/

namespace Core
namespace WP

open Imperative Imperative.BigStep Imperative.WP Lambda

public section

/-- The syntactic conditions on a loop-free statement list `ss` of the procedure `p` under
    which the WP phase over-approximates it, checked: `ss` reads only variables of
    `p.entryScope`, `ss` is well scoped from `p.entryScope` with its assigned variables
    as locals (`Block.wellScopedB`: no loops, calls or nondeterministic guards, each `init`
    declares a name not in scope, each `set` and each read is of a name in scope), and every
    `exit` of `ss` targets an enclosing block (`Block.checkExitsCoveredByBlocks`). -/
@[expose] def checkLoopFree (p : Procedure) (ss : Statements) : Except String Unit :=
  let pre := s!"WP: procedure '{p.header.name.name}':"
  match (Block.freeVarsH ss).find? (!p.entryScope.contains ·) with
  | some x => throw s!"{pre} '{x.name}' is read but is neither a parameter nor a local in scope"
  | none =>
    if !Block.wellScopedH (Block.assignedVarsH ss) p.entryScope ss then
      throw s!"{pre} not well scoped (a local declared twice in a scope or named as a \
        parameter, or a variable read or assigned outside the scope of its declaration)"
    else if !Block.checkExitsCoveredByBlocks [] ss then
      throw s!"{pre} an 'exit' targets no enclosing block"
    else pure ()

/-- **The WP phase of a loop-free statement list** `ss` of the procedure `p` (for instance
    `p.contractWrapped body`): `ss` passes `checkLoopFree`, then `wpEntry` with the parameter types
    of `p`, the fresh names avoiding every identifier of `ss` and of the parameters of `p` and
    every name of `G` (the program's global names, which the variables of the output must not
    denote). -/
@[expose] def wpLoopFree (G : IdSet Expression) (p : Procedure) (ss : Statements) :
    Except String (WOut Expression) := do
  checkLoopFree p ss
  wpEntry G p.paramTys ss

/-- The WP phase of one procedure: the same header, an empty contract, the guarded program of
    its loop-free statement list as body with the same opaque flag, the same metadata. An
    abstract procedure has no body to check, and call elimination has removed every call to it,
    so it produces no declaration (`none`). -/
@[expose] def wpProc (G : IdSet Expression) (p : Procedure) (md : Imperative.MetaData Expression) :
    Except String (Option Decl) := do
  match p.body with
  | .cfg _ _ => throw s!"WP: procedure '{p.header.name.name}' has a CFG body; pass \
    --vcgen symexec (for an acyclic one) or --vcgen usp (or uwp) to verify it"
  | .structured body opq =>
    let w ← wpLoopFree G p (p.contractWrapped body)
    pure (some (Decl.proc {
        header := p.header,
        spec := { preconditions := [], postconditions := [] },
        body := .structured w.lay opq } md))
  | .abstract => pure none

/-- The global names the procedures of `wpProcsProgram reserved program` avoid: the names of
    `reserved` and those `program` declares, kept when they can equal an introduced name
    (`avoidOf`). -/
@[expose] def programGlobals (reserved : List Expression.Ident) (program : Program) :
    List Expression.Ident :=
  avoidOf [] (reserved ++ declNames program)

/-- Is the procedure an obligation unit: no type parameter, no parameter, an empty contract and a
    body that is one `assert`, one `check` or one `cover` (`lemmaUnit` states a `check` or a
    `cover`)? -/
@[expose] def isObligationUnit (p : Procedure) : Bool :=
  match p.header.typeArgs, p.header.inputs, p.header.outputs, p.spec.preconditions,
      p.spec.postconditions, p.body with
  | [], [], [], [], [], .structured [.cmd (.cmd (.assert _ _ _))] false
  | [], [], [], [], [], .structured [.cmd (.cmd (.check _ _ _))] false
  | [], [], [], [], [], .structured [.cmd (.cmd (.cover _ _ _))] false => true
  | _, _, _, _, _, _ => false

/-- **The WP phase of a program**: every procedure that is not an obligation unit
    (`isObligationUnit`) becomes its guarded procedure (`wpProc`, with the same header), an
    abstract procedure is dropped, and every other declaration is kept, in order. An obligation
    unit is already an obligation procedure, whose free variables are those of a lemma's
    obligation, not parameters. The names the procedures introduce avoid the names `program`
    declares (`declNames`) and the names of `reserved` (the functions of the factory the
    obligations are encoded with), as one hash set built once. -/
@[expose] def wpProcsProgram (reserved : List Expression.Ident) (program : Program) :
    Except String Program := do
  let G := IdSet.ofList (programGlobals reserved program)
  let decls ← program.decls.mapM fun d => match d with
    | .proc p md => if isObligationUnit p then pure (some d) else wpProc G p md
    | d => pure (some d)
  pure { program with decls := decls.filterMap id }

-- The theorems that the phase keeps the program's functions stay beside the phase rather than
-- in a properties file: its contract (`preserves_ok`) is proved with them, in this file.
/-- `wpProc` gives a procedure, which declares no function. -/
private theorem wpProc_funcs {G : IdSet Expression} {p : Procedure} {md : Imperative.MetaData Expression}
    {d : Decl} (h : wpProc G p md = .ok (some d)) : d.funcs = [] := by
  unfold wpProc at h
  split at h
  · cases h
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Option.some.injEq] at h
      subst h; rfl
  · simp [pure, Except.pure] at h

/-- `wpProcsProgram` keeps the program's functions: it rewrites or drops procedures only. -/
private theorem wpProcsProgram_funcs {reserved : List Expression.Ident} {program p' : Program}
    (h : wpProcsProgram reserved program = .ok p') :
    ∀ d' ∈ p'.decls, ∃ d ∈ program.decls, d'.funcs = d.funcs := by
  unfold wpProcsProgram at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i rs hrs
    simp only [Except.ok.injEq] at h
    subst h
    refine funcs_of_mapM_option (fun d d' hd => ?_) hrs
    split at hd
    · split at hd
      · simp only [Except.ok.injEq, Option.some.injEq] at hd
        subst hd; rfl
      · rw [wpProc_funcs hd]; rfl
    · simp only [Except.ok.injEq, Option.some.injEq] at hd
      subst hd; rfl

/-- The declaration phase of a program (`declObligationsProgramWith`), then its WP phase
    (`wpProcsProgram`). -/
@[expose] def wpProgramWith (reserved : List Expression.Ident) (declProgram : Program)
    (lemmaObls : List (Imperative.ProofObligation Expression)) (program : Program) :
    Except String Program := do
  let mid ← declObligationsProgramWith declProgram lemmaObls program
  wpProcsProgram reserved mid

end -- public section

end WP

open Strata

public section

/-- **The WP phase of a program** (`Core.WP.wpProcsProgram`): each procedure that is not an
    obligation unit becomes a guarded procedure of the same name and header; every other
    declaration is kept.  The names the procedures introduce avoid the names of the factory's
    functions and those the program declares. -/
def wpProgram (program : Program)
    (moreFns : Lambda.Factory CoreLParams := Lambda.FactoryG.default) : Except Message Program := do
  let factory ← Core.Factory.addFactory moreFns
  let reserved := factory.toArray.toList.map (·.name)
  match WP.wpProcsProgram reserved program with
  | .ok p => return p
  | .error e => throw (Message.fromString e)

/-- `wpProgram` keeps the program's functions. -/
private theorem wpProgram_funcs {program p' : Program} {moreFns : Lambda.Factory CoreLParams}
    (h : wpProgram program moreFns = .ok p') :
    ∀ d' ∈ p'.decls, ∃ d ∈ program.decls, d'.funcs = d.funcs := by
  unfold wpProgram at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · rename_i q hq
      simp only [Except.ok.injEq] at h
      subst h
      exact WP.wpProcsProgram_funcs hq
    · cases h

/-- The transform of the WP pipeline phase. -/
@[expose] def wpTransform (moreFns : @Lambda.Factory CoreLParams) :
    Program → Transform.CoreTransformM (Bool × Program) :=
  liftDiagTransform (wpProgram · moreFns) fun err =>
    { err with message := s!"❌ WP error.\n{err.message}" }

/-- The WP pipeline phase: each procedure that is not an obligation unit becomes a guarded
    procedure, every other declaration is kept (`--vcgen wp` runs it after
    `declObligationsPipelinePhase`, then `ssaPipelinePhase`). It requires a program without
    calls, since it rejects every call, and bodies whose every `exit` targets an enclosing
    block, which it checks of each procedure again (`WP.checkLoopFree`). It empties every
    contract, emits only guarded-form bodies whose every `ite` arm contains an obligation
    (`Imperative.WP.wpEntry_armsHaveObl`; each obligation unit it keeps is one `assert` or
    `cover`), emits no loop and no `exit`, keeps headers, touches no function and builds only
    annotated variables, literals and `ite`s. -/
def wpPipelinePhase
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : PipelinePhase :=
  { modelPreservingPipelinePhase "wp" (maintainsIdentPrefixes := true)
    -- `noAssertOnlyCheckAssume`: the soundness theorem of the `--vcgen wp` order reads the
    -- WP phase's input as a program without `assert` (`wpVCGenInput_noAsserts`).
    (requires := factSet![.noCFGBodies, .noCalls, .noLoops, .noNondetGuards, .typeAnnotated,
      .exitsCovered, .noAssertOnlyCheckAssume])
    (establishes := factSet![.noProcedureContracts, .treeForm, .armsHaveObligations])
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants, .noLoopMeasures,
                         .noPrecondsFromFuncs,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .onlySmtStrings,
                         .closedFunctionBodies, .groundFunctionBodies, .typesWellKindedAtDeclared,
                         .opsCoreOrMonotyped, .triggerOpsInTriggers])
    (wpTransform moreFns)
    with
    transform := wpTransform moreFns
    establishes := factSet![.noProcedureContracts, .treeForm, .armsHaveObligations]
    -- `closedFunctionBodies`, `groundFunctionBodies`: proved, since it touches no function
    -- (`wpProgram_funcs`). `typesWellKindedAtDeclared`, `opsCoreOrMonotyped`,
    -- `triggerOpsInTriggers`, which `stringsToSmt` requires after it, are not proved, like the
    -- phase's other facts. Believed true: the guarded bodies it builds write the types of the
    -- variables and expressions of the procedure, `bool`, and no operator or trigger it did not
    -- read. It does not keep `typesWellKinded`: a guarded body keeps the variables of a type its
    -- procedure declared locally, but not the declaration.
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
        (liftDiagTransform_funcs (fun _ _ h => wpProgram_funcs h) hrun) hp }

end -- public section

end Core
