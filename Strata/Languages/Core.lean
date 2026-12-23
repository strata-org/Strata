/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import StrataDDM
public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.PipelinePhasePrinter
public import Strata.Transform.ProcedureInlining
public import Strata.Languages.Core.IncrementalSolve
import Strata.Transform.CallElimPhase
import Strata.Transform.CFGLoopElim
import Strata.Transform.LoopElim
import Strata.Transform.InsertLoopInvariantAsserts
import Strata.Transform.FilterProcedures
import Strata.Transform.TerminationCheckPhase
import Strata.Transform.UnrollBoundedQuantifiers
import Strata.Transform.RecursiveFunctionAxiomsPhase
import Strata.Transform.IrrelevantAxiomsPhase
import Strata.Transform.HeapLowering.Hosted
import Strata.Transform.HeapLowering.ConcretePerField
import Strata.Transform.FunctionInlining
import Strata.Transform.PrecondElim
import Strata.Transform.SeqTotalize
import Strata.Transform.GenOpaqueTypeParams
import Strata.Transform.MonomorphizeFunctions
import Strata.Transform.StringsToSmt
import Strata.Transform.NondetElim
import Strata.Transform.BetaReduce
import Strata.Transform.LambdaLift
import Strata.Transform.CommonSubexprElim
import Strata.Transform.DeadDefElim
import Strata.Transform.Simplify
import Strata.Transform.EqualitySimplification
import Strata.Transform.ContextualRewrite
import Strata.Transform.FoldAxioms

/-! ## Strata Core Transform & Verification API

Translation between the generic Strata AST and the Core dialect AST,
Core program transformations, and Core program verification.

## Differences between Boogie and Strata.Core

1. Strata.Core does not have global variables.

2. Unlike Boogie, Strata.Core is sensitive to global declaration order. E.g.,
   a function must be declared before it can be used in a procedure.

3. Strata.Core does not (yet) support polymorphism.

4. Strata.Core supports `exit` statements that exit the nearest enclosing
   block with a matching label (or the nearest block if no label is given).
   Strata does not support arbitrary `goto` statements.

5. Strata.Core does not support `where` clauses and `unique` constants,
   requiring a tool like `BoogieToStrata` to desugar them.
-/

public section

/-
Several definitions below are wrappers `Strata.Core.X` around a root `Core.X` of the
same name (`typeCheck`, `runTransforms`, `verify`, ...). Inside `namespace Strata`,
`Core.X` resolves to the wrapper itself, so those wrappers reach the root function
through `_root_.Core.X`.
-/
namespace Strata

open Strata.CoreDDM

/-! ### Transformation between generic and dialect-specific representation -/

/--
Translate a program in the dialect-specific AST for Core into the generic Strata
AST. Usually useful as a step before serialization. Conversion goes through the
Core CST built by `Strata.programToCST`, then projects each `Command` back to
its underlying `Operation` via the DDM-generated `toAst`.
-/
def coreToStrataProgram (p : Core.Program) : StrataDDM.Program :=
  let (_finalCtx, cmds) := Strata.programToCST (M := SourceRange) p
  let ops := cmds.map (·.toAst) |>.toArray
  StrataDDM.Program.create Core_map "Core" ops

/-- `strataProgramToCore`, returning the heap route's migration warnings instead of
    printing them (`Core.translateSourceWithWarnings`). -/
def strataProgramToCoreWithWarnings (p : StrataDDM.Program)
    (ictx : Lean.Parser.InputContext := Inhabited.default) (heapApi : Bool := false)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    (options : Core.VerifyOptions := .default) :
    Except String Core.Program × List Message :=
  let (_, source, warnings) := Core.translateSourceWithWarnings p ictx heapApi moreFns options
  (source.mapError fun
    | .inl errors => s!"Core DDM translation errors:\n{String.intercalate "\n" errors.toList}"
    | .inr msg => toString (msg.format (some ictx.fileMap)), warnings)

/--
Translate a program in the generic AST for Strata into the dialect-specific AST
for Core. This can fail with an error message if the input is not a
well-structured instance of the Core dialect. With `heapApi` the opt-in heap is
also elaborated, so the error can then carry a heap admission diagnostic;
`moreFns` extends the type-checking factory; with `heapApi` and
`options.migrateDeclOrder` the program is migrated before it is elaborated
(`Core.translateSource`), and the migration warnings are printed. The optional `ictx`
attaches source-range metadata (file name) to the translated program and positions the
diagnostics — with the default empty context, reported positions are
meaningless, so callers with real source should pass theirs.
-/
def strataProgramToCore (p : StrataDDM.Program)
    (ictx : Lean.Parser.InputContext := Inhabited.default) (heapApi : Bool := false)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    (options : Core.VerifyOptions := .default) :
    Except String Core.Program :=
  let (source, warnings) := strataProgramToCoreWithWarnings p ictx heapApi moreFns options
  warnings.foldl (fun r w => dbg_trace Core.migrationWarningLine ictx.fileMap w; r) source
/-! ### Default Core factory

`Core.defaultFactory` is the default `Lambda.Factory` for the Core dialect: it
contains all built-in integer, boolean, real, string, regex, map, sequence,
and bitvector functions. Pass it as the `moreFns` argument when extending the
factory with additional functions (e.g., `Core.defaultFactory.append ...`).
-/

/-- The default `Lambda.Factory` for the Core dialect. -/
def Core.defaultFactory : Lambda.Factory Core.CoreLParams := Core.Factory

/-! ### Type checking and obligation building -/

private def elaborateSource (options : Core.VerifyOptions) (program : Core.Program)
    (moreFns : Lambda.Factory Core.CoreLParams) : Except Message Core.Program :=
  if options.heapApi then Core.Heap.Concrete.assembleForPipeline program moreFns
  else pure program

/--
Type-check a Core program. Returns the annotated program on success, or a
`Message` describing the error on failure. Under `options.migrateDeclOrder` the
program is first migrated (`Core.Program.migrateDeclOrder`), and under
`options.heapApi` it is then elaborated (`elaborateSource`), which type checks the
client; so the result is the elaborated program, not an annotation of the input.
-/
def Core.typeCheck (options : Core.VerifyOptions) (program : Core.Program)
    (moreFns : Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Except Message Core.Program := do
  let program ← elaborateSource options (program.migrateDeclOrder options) moreFns
  _root_.Core.typeCheck options program (moreFns := moreFns)

/--
Type-check a Core program, then run symbolic evaluation. Returns the list of
post-evaluation environments and accumulated statistics. Under
`options.migrateDeclOrder` the program is first migrated, then, under
`options.heapApi`, elaborated (`elaborateSource`).
-/
def Core.typeCheckAndEval (options : Core.VerifyOptions) (program : Core.Program)
    (moreFns : Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Except Message ((List Core.Env) × Statistics) := do
  _root_.Core.typeCheckAndEval options
    (← elaborateSource options (program.migrateDeclOrder options) moreFns) moreFns

/--
Type-check a Core program, then build the proof-obligation program suitable for
downstream phases (Common subexpression elimination, SMT encoding). Under
`options.migrateDeclOrder` the program is first migrated, then, under
`options.heapApi`, elaborated (`elaborateSource`).
-/
def Core.typeCheckAndBuildObligationProgram
    (options : Core.VerifyOptions) (program : Core.Program)
    (moreFns : Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Except Message (Core.Program × Statistics) := do
  _root_.Core.typeCheckAndBuildObligationProgram options
    (← elaborateSource options (program.migrateDeclOrder options) moreFns) moreFns

/-! ### Transformation of Core programs

Transform passes are values of `Core.PipelinePhase`. Build them with the
smart constructors below (e.g., `Core.passLoopElim`, `Core.passInlineAll`),
and chain them with `Core.runTransforms`. -/

/-- Run a chain of pipeline phases on a Core program. All phases share a
    single `CoreTransformState`, so fresh variable counters accumulate across
    phases and cached analyses (e.g., call graphs) can be reused. Returns the
    transformed program together with the final transform state (statistics,
    cached analyses, etc.).

    Optional knobs:
    * `initState` — initial transform state. Use this to inject a pre-built
      `Lambda.Factory`.
    * `pipelineCtx` — when provided, each phase is wrapped in
      `withRepeatedPhasePure` for telemetry.
    * `keepAllFilesPrefix` — when provided, the program after each phase is
      written to `{prefix}.{n}.{phaseName}.core.st` (1-indexed). Creates the
      parent directory if needed. -/
def Core.runTransforms (p : Core.Program) (phases : List Core.PipelinePhase)
    (initState : Core.Transform.CoreTransformState := .emp)
    (pipelineCtx : Option Strata.Pipeline.PipelineContext := none)
    (keepAllFilesPrefix : Option String := none)
    : EIO Core.Transform.Err (Core.Program × Core.Transform.CoreTransformState) :=
  _root_.Core.runTransforms p phases initState pipelineCtx keepAllFilesPrefix

/-- Inline procedure calls. By default inlines every non-recursive call. -/
def Core.passInlineAll : Core.PipelinePhase :=
  Core.withDirectCexLink (Core.procedureInliningPipelinePhase {})

/-- Inline only the named procedures' call sites. -/
def Core.passInlineMatching (procs : List String) : Core.PipelinePhase :=
  Core.withDirectCexLink (Core.procedureInliningPipelinePhase
    { doInline := fun _caller callee _ => callee ∈ procs })

/-- Inline every procedure call except calls to the named procedures. -/
def Core.passInlineExcept (procs : List String) : Core.PipelinePhase :=
  Core.withDirectCexLink (Core.procedureInliningPipelinePhase
    { doInline := fun _caller callee _ => callee ∉ procs })

/-- Materialize each loop's invariant/measure verification conditions as
    explicit assert/assume statements (run before `passLoopElim`). -/
def Core.passInsertLoopInvariantAsserts : Core.PipelinePhase :=
  Core.insertLoopInvCexLink Core.insertLoopInvariantAssertsPipelinePhase

/-- Replace each loop with assertions/assumptions about its invariants. -/
def Core.passLoopElim : Core.PipelinePhase :=
  Core.loopElimCexLink Core.loopElimPipelinePhase

/-- Replace each procedure call with assertions/assumptions about its contract. -/
def Core.passCallElim : Core.PipelinePhase :=
  Core.callElimCexLink Core.callElimPipelinePhase

/-- Cut the loops of CFG bodies at their headers, using the headers'
    `@[loopInvariant = (e)]` metadata (`true` when there is none), so that every
    CFG body becomes acyclic. Its counterexample link carries a unit the phase leaves
    unchanged (`unchangedLabelCexLink`), as in the default order of `--vcgen symexec`. -/
def Core.passCFGLoopElim : Core.PipelinePhase :=
  _root_.Core.unchangedLabelCexLink Core.cfgLoopElimPipelinePhase

/-- Keep only the named procedures and their transitive callees. -/
def Core.passFilterProcedures (procs : List String) : Core.PipelinePhase :=
  Core.filterProceduresCexLink (Core.filterProceduresPipelinePhase procs)

/-- Remove axiom declarations that are irrelevant to the named functions
    (based on call graph analysis). -/
def Core.passRemoveIrrelevantAxioms (funcs : List String) : Core.PipelinePhase :=
  Core.withDirectCexLink (Core.irrelevantAxiomsPipelinePhase funcs)

/-! ### The phases of the default order

A pipeline other than the default order is written as a list of phases, so every phase
the default order runs is named here. A phase absent from this surface cannot be named
by a caller, which is what makes adding one a deliberate act. -/

/-- Emit the termination obligations of recursive functions. -/
def Core.passTermCheck : Core.PipelinePhase :=
  Core.termCheckCexLink _root_.Core.termCheckPipelinePhase

/-- Emit the obligations that a function's preconditions hold at each use. A procedure's
    contract is checked as `options` says (`VerifyOptions.effectiveContractWF`). -/
def Core.passPrecondElim (options : Core.VerifyOptions := Core.VerifyOptions.default) :
    Core.PipelinePhase :=
  Core.precondElimCexLink (_root_.Core.precondElimPipelinePhase options.effectiveContractWF)

/-- Rewrite each checked sequence operation to its total twin, after `passPrecondElim` has
    emitted its bounds obligation. -/
def Core.passSeqTotalize : Core.PipelinePhase :=
  Core.unchangedLabelCexLink Core.seqTotalizePipelinePhase

/-- Replace the type parameters of procedures and lemmas by fresh opaque types. -/
def Core.passGenOpaqueTypeParams : Core.PipelinePhase :=
  Core.segmentTopCexLink _root_.Core.genOpaqueTypeParamsPipelinePhase

/-- Replace polymorphic functions with instances at the types used. -/
def Core.passMonomorphizeFunctions : Core.PipelinePhase :=
  Core.segmentInnerCexLink _root_.Core.monomorphizeFunctionsPipelinePhase

/-- Write every string of a carrier other than SMT-LIB's as an SMT-LIB string
    (`Core.stringsToSmtPipelinePhase`), the last phase of every default order. Its soundness
    theorem, that a pass with the phase implies the source obligation holds, is not proved yet,
    and the facts it requires are declared, not checked, by the phases before it. -/
def Core.passStringsToSmt : Core.PipelinePhase :=
  Core.stringsToSmtCexLink Core.stringsToSmtPipelinePhase

/-- `phases` with `passStringsToSmt` appended: it runs last, right before the verification back
    end, so that no phase rewrites the SMT-LIB strings it writes or the uninterpreted functions
    it reads terms through (`validatePipelineFromRepairing` moves it last in any order).
    Refused when `phases` has no `monomorphizeFunctions`, whose facts the phase requires. -/
def Core.withStringsToSmt (phases : List Core.PipelinePhase) :
    Except String (List Core.PipelinePhase) :=
  if phases.any (·.phase.name == Core.passMonomorphizeFunctions.phase.name) then
    .ok (phases.filter (·.phase.name != Core.passStringsToSmt.phase.name) ++ [Core.passStringsToSmt])
  else .error "withStringsToSmt: the phases have no monomorphizeFunctions, whose facts stringsToSmt requires"

/-- Partially evaluate the program: fold constants, substitute known values, expand calls
    whose expansion cannot compound, and drop definitions nothing reads. -/
def Core.passSimplify : Core.PipelinePhase :=
  Core.segmentInnerCexLink Core.simplifyPhase

/-- Substitute into each `assert`, `cover` and lemma goal the values that
    ground axioms, `assume`s and definitions give its terms, and fold. No
    default pipeline lists it. -/
def Core.passEqualitySimplification : Core.PipelinePhase :=
  _root_.Core.equalitySimplificationPhase

/-- Rewrite each `assert` goal under the facts on its path, and replace it by `true` when it
    rewrites to `true`. The default orders of `--vcgen symexec` and `--vcgen wp` run it after
    `betaReduce`. -/
def Core.passContextualRewrite : Core.PipelinePhase :=
  Core.headOnlyCexLink _root_.Core.contextualRewritePhase

/-- Fold every axiom without quantifiers, so that a later phase reads values that
    only appear once a field of a constructor application is selected. No default
    pipeline lists it. -/
def Core.passFoldAxioms : Core.PipelinePhase :=
  _root_.Core.foldAxiomsPhase

/-- Attach per-constructor axioms to recursive `@[cases]` functions, which symbolic
    evaluation otherwise generates. For a pipeline that runs `simplify` in its place.
    `Core.verify` rebuilds this phase from its own options, so whether it generates the
    axioms always matches whether the back end emits `define-fun-rec`. -/
def Core.passRecursiveAxioms (options : Core.VerifyOptions := Core.VerifyOptions.default) :
    Core.PipelinePhase :=
  Core.recursiveAxiomsPhase options

/-- Replace non-deterministic guards with havoc and assumption. -/
def Core.passNondetElim : Core.PipelinePhase :=
  Core.nondetElimCexLink _root_.Core.NondetElim.nondetElimPipelinePhase

/-- Reduce beta redexes, leaving terms in normal form. -/
def Core.passBetaReduce : Core.PipelinePhase :=
  Core.headOnlyCexLink _root_.Core.betaReducePipelinePhase

/-- Replace every abstraction by a function applied to what it captures, the lifted functions
    named apart from the functions of `moreFns`, the caller's factory extension. -/
def Core.passLambdaLift (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.headOnlyCexLink (Core.lambdaLiftPipelinePhase moreFns)

/-- `passLambdaLift`, run only on a program it has work to do on; every other program is
    returned unchanged. -/
def Core.passLambdaLiftIfNeeded
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.headOnlyCexLink (Core.lambdaLiftIfNeededPipelinePhase moreFns)

/-- Rename apart each variable named like a function or constant, establishing
    `varsNotFunctions`, which obligation extraction reads. -/
def Core.passSeparateVarNames : Core.PipelinePhase :=
  Core.unchangedLabelCexLink Core.separateVarNamesPipelinePhase

/-- Type check the program, annotating expressions with their types. -/
def Core.passTypeCheck (options : Core.VerifyOptions := Core.VerifyOptions.default) :
    Core.PipelinePhase :=
  Core.unchangedLabelCexLink (_root_.Core.typeCheckPipelinePhase options)

/-- Replace each type ascription `(e : T)` of a type-checked program by `e`; the verification
    pipelines run it right after type checking. -/
def Core.passEraseAscriptions : Core.PipelinePhase :=
  Core.unchangedLabelCexLink _root_.Core.eraseAscriptionsPipelinePhase

/-- Rewrite each `assert` of a type-checked program into a `check` followed by an `assume` of
    its condition; the verification pipelines run it right after type checking. -/
def Core.passDesugarAsserts : Core.PipelinePhase :=
  Core.unchangedLabelCexLink _root_.Core.desugarAssertsPipelinePhase

/-- The phases to run before the transform passes: type checking, which every pass relies on. -/
def Core.transformPrefix : List Core.PipelinePhase :=
  [Core.passTypeCheck Core.VerifyOptions.quiet]

/-- Partially evaluate the program into the passive form obligation extraction consumes. -/
def Core.passSymbolicEval (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.symbolicEvalCexLink (_root_.Core.symbolicEvalPipelinePhase options moreFns)

/-- Build the program-level declarations and the lemmas' obligation units, keeping every
    procedure, the first phase that `--vcgen wp` runs in place of `passSymbolicEval`. -/
def Core.passDeclObligations (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.declObligationsCexLink (_root_.Core.declObligationsPipelinePhase options moreFns)

/-- Build the guarded program of the WP phase, the phase that `--vcgen wp` runs after
    `passDeclObligations`. -/
def Core.passWP (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.wpCexLink (_root_.Core.wpPipelinePhase moreFns) (_root_.Core.wpReserved moreFns)

/-- Build the obligation program of the SSA phase from a guarded program, the phase that
    `--vcgen wp` runs after `passWP`. -/
def Core.passSSA (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.ssaCexLink (_root_.Core.ssaPipelinePhase moreFns) moreFns

/-- Rewrite the `init` right-hand sides and `assume` conditions of an obligation program under
    the guards known at each position, and its assertions and covers exactly, a component of
    `passWPLoop`. -/
def Core.passGuardFwd : Core.PipelinePhase :=
  Core.guardFwdPipelinePhase

/-- Substitute each definition of an obligation program whose name occurs once into the
    expression that reads it, a component of `passWPLoop`. -/
def Core.passDefInline : Core.PipelinePhase :=
  Core.defInlinePipelinePhase

/-- Erase the unread `init`s of an obligation program. -/
def Core.passDeadDefElim : Core.PipelinePhase :=
  Core.initErasureCexLink _root_.Core.deadDefElimPipelinePhase

/-- Generate obligations by symbolic execution (`--vcgen symexec`), in place of
    `passSymbolicEval`, merging where `policy` says (default: the preset `options.symExecMode`
    names), with the explorer's back-link (`Core.symExecCexLink`). -/
def Core.passSymExec (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    (policy : Option _root_.Core.SymExec.MergePolicy := none) : Core.PipelinePhase :=
  Core.symExecCexLink options moreFns policy

/-- Repeat beta reduction, guard forwarding, the inlining of single-use definitions, the erasure
    of unread definitions, guard propagation and the constructor fold on an obligation program
    until a round changes nothing, the phase that `--vcgen wp` runs after `passSSA`. -/
def Core.passWPLoop (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.initErasureCexLink (_root_.Core.wpRewriteLoopPipelinePhase moreFns)

/-- Rewrite the conditions of the assumptions, assertions and covers of an obligation program
    under the guard facts and guard values known at each position, a component of
    `passWPLoop`. -/
def Core.passGuardProp : Core.PipelinePhase :=
  Core.guardPropPipelinePhase

/-- Collapse a chain of conditionals over the testers of a name an obligation program defines as
    a constructor application, so the arms the chain does not take, and the functions only they
    name, are gone before axiom pruning reads the obligation; a component of `passWPLoop`. -/
def Core.passCtorFold (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Core.PipelinePhase :=
  Core.ctorFoldPipelinePhase moreFns

/-- Extract common subexpressions introduced by partial evaluation. -/
def Core.passCommonSubexprElim : Core.PipelinePhase :=
  Core.headOnlyCexLink _root_.Core.commonSubexprElimPhase

/-- Replace calls to the program's own non-recursive functions with their bodies, so a term
    carries the definition rather than an uninterpreted application. -/
def Core.passFunctionInlining : Core.PipelinePhase :=
  Core.withDirectCexLink _root_.Core.functionInliningPipelinePhase

/-- Replace a bounded index quantifier whose instance count is known with the conjunction or
    disjunction of its instances. In no default order: a pipeline that wants it names it, after
    `passBetaReduce`, because the eligibility matchers read a guard syntactically and a guard
    left under a redex states no range they recognize. -/
def Core.passUnrollBoundedQuantifiers : Core.PipelinePhase :=
  Core.withDirectCexLink _root_.Core.unrollBoundedQuantifiersPipelinePhase

/-- Optional layout that splits the checked concrete source heap into separately
    threaded field maps. Select it before transformations that rewrite the generated
    definitions or the client calls that its source view recovers. -/
def Core.passPerFieldModel : Core.PipelinePhase :=
  Core.Heap.Concrete.perFieldModelPhase

/-- The extra phases `--heap-api` makes nameable: just the optional per-field split.
    The default heap layout needs no phase of its own — source elaboration and
    ordinary Core type checking provide it. -/
def Core.heapApiPhases : List Core.PipelinePhase := [Core.passPerFieldModel]

/-- The passive VC phase `p` with the back-links of the default orders of `--vcgen usp` and
    `uwp` (`coreLinkedPhases`): its statement back-link (`passiveVCGenLink`, which gives it
    `passiveVCCexLink`) and its CFG back-link (`withSymExecCFGLink`), so a phase list that
    names it under those modes, with either generator, lifts its counterexamples. The run
    re-wires it with the reserved names of the functions it is given (`verifyPipeline`). Under
    another mode the phases around it have that mode's links, and `--cel-mode gating` is
    refused (`VerifyOptions.celGatingIssue?`). -/
def Core.passiveVCWired (p : Core.PipelinePhase) : Core.PipelinePhase :=
  _root_.Core.withSymExecCFGLink (_root_.Core.passiveVCGenLink Lambda.FactoryG.default p)

/-- Every phase a caller may name: the default order, plus the phases outside it that a caller
    may still ask for. A vocabulary rather than an order, so where a phase sits here says
    nothing about where it runs — procedure inlining is last in this list and belongs early in
    a pipeline.

    Pass the options of the run being resolved. Type checking and symbolic evaluation are built
    from them, and resolution hands back the phase values this list holds, so a vocabulary
    built from the defaults would run those two under the defaults.

    The same phases are nameable in every mode (`options.vcgen`): the
    default order, then each phase in `others` it leaves out, each name once. Among these are
    `assertNoCFGBodies`, which `--vcgen symexec` drops, the CFG loop phase
    (`cfgLoopElim`), which only `--vcgen symexec` and `--vcgen usp/uwp`
    run, the VC generation phases outside the mode's order, the passive one (`--vcgen usp/uwp`)
    included, and the components of `passWPLoop` other than beta reduction (`passGuardFwd`,
    `passDefInline`, `passDeadDefElim`, `passGuardProp`, `passCtorFold`), which are in no
    default order. The Lean modes run no VC generation phase; they name the same phases.
    `heapApi` makes the optional `perFieldModel` pass available by name. -/
def Core.nameablePhases (options : Core.VerifyOptions := Core.VerifyOptions.default) :
    List Core.PipelinePhase :=
  let defaults := Core.corePipelinePhases options
  let others := [Core.passInlineAll, Core.passUnrollBoundedQuantifiers, Core.passFunctionInlining,
      Core.passFoldAxioms, Core.passEqualitySimplification, Core.passContextualRewrite,
      Core.passDeclObligations options,
      _root_.Core.ProgramFact.assertPhase .noCFGBodies,
      Core.passWP, Core.passSSA, Core.passGuardFwd, Core.passDefInline, Core.passDeadDefElim,
      Core.passWPLoop, Core.passGuardProp, Core.passCtorFold, Core.passSymbolicEval options,
      Core.passSymExec options, Core.passCommonSubexprElim,
      Core.passCFGLoopElim,
      -- In the default orders of symbolic evaluation and WP, but not of `usp`/`uwp`.
      Core.passNondetElim] ++
    (if options.heapApi then Core.heapApiPhases else []) ++
    -- The passive VC phase, from the order of `--vcgen usp` (`uwp` when that is the mode),
    -- which knows the validation prefixes of the phases before it, with the back-links that
    -- order wires it with.
    (((Core.passiveVCGenPhases
        { options with vcgen := if options.vcgen == .uwp then .uwp else .usp }).filter
      fun p => p.phase.name == "passiveVC").map Core.passiveVCWired) ++
    [Core.passLambdaLiftIfNeeded]
  defaults ++ others.filter fun p => !defaults.any (·.phase.name == p.phase.name)

/-! ### Standard Core verification pipeline phases

The verification pipeline performs a sequence of program-to-program transforms
(`transformPipelinePhases`), whose initial shape checks decide what the rest
may assume about the program they are handed. `coreAbstractedPhases` exposes
only the abstracted view (names and assertion descriptions) used for diagnostics.
-/

/-- The program-to-program transform phases that start the verification pipeline, from type
    checking through loop elimination. See the underlying definition for ordering rationale. -/
def Core.transformPipelinePhases (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    : List Core.PipelinePhase :=
  _root_.Core.transformPipelinePhases options moreFns

/-- The full pipeline phases for program-to-program transforms, including
    type checking, symbolic evaluation, and common subexpression elim. -/
def Core.corePipelinePhases
    (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    : List Core.PipelinePhase :=
  _root_.Core.corePipelinePhases options moreFns

/-- The abstracted phases derived from the Core pipeline phases. -/
def Core.coreAbstractedPhases
    (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    : List Core.AbstractedPhase :=
  _root_.Core.coreAbstractedPhases options moreFns

/-- The name a phase is known by: the camelCase name shown in
    `--keep-all-files` output, in the dependency table, and accepted by
    `--phases`. -/
def Core.phaseName (p : Core.PipelinePhase) : String := p.phase.name

/-- Validate `phases` exactly as given against facts `entryFacts` assumed to hold on the input
    program, both that its phases compose and that what they establish covers what the
    verification back end requires of the program they produce. On failure, an explanatory
    diagnostic. `validatePipelineFrom` also repairs one kind of order this refuses. -/
def Core.validatePipelineFromExact (entryFacts : Core.ProgramFactSet)
    (phases : List Core.PipelinePhase) :
    Except String (Core.ValidatedPipeline entryFacts) :=
  (Core.ValidatedPipeline.ofListFromDelivering
    entryFacts "the verification back end" Core.backEndRequiredFacts phases).mapError
    (Core.withSeparateVarNamesHint entryFacts phases)

/-- The ways to run `monomorphizeFunctions` again after the last `termCheck` of `phases`, when
    `noPolymorphicFunctions` holds just before that `termCheck`, from `entryFacts` or an earlier
    phase, and no `monomorphizeFunctions` follows it: each is `phases` with
    `monomorphizeFunctions` inserted at one position after `termCheck`, earliest first, with
    the name of the phase it follows. `termCheck` declares its rank functions generic in their
    datatype's type parameters, so a later phase that needs `noPolymorphicFunctions` needs them
    specialized. Empty when `phases` is not of that shape. -/
def Core.remonomorphizeAfterTermCheck (entryFacts : Core.ProgramFactSet)
    (phases : List Core.PipelinePhase) : List (String × List Core.PipelinePhase) :=
  let names := phases.map Core.phaseName
  let mono := Core.phaseName Core.passMonomorphizeFunctions
  match (names.zipIdx.reverse.find? (·.1 == Core.phaseName Core.passTermCheck)).map (·.2) with
  | none => []
  | some i =>
    let monoBefore := match Core.ValidatedPipeline.ofListFrom entryFacts (phases.take i) with
      | .ok vp => decide (Core.ProgramFact.noPolymorphicFunctions ∈ vp.establishes)
      | .error _ => false
    if monoBefore && !(names.drop (i + 1)).contains mono then
      ((List.range (phases.length - i)).map (· + i + 1)).map fun j =>
        (names[j - 1]!, phases.take j ++ Core.passMonomorphizeFunctions :: phases.drop j)
    else []

/-- `phases` with `stringsToSmt` moved last when a phase follows it, and a warning saying so.
    The phase runs right before the verification back end: a later phase could rewrite the
    SMT-LIB strings it writes, or the applications of the uninterpreted functions it reads terms
    through (simplification folding two of them into one equality, say). The order is repaired
    rather than refused. -/
def Core.stringsToSmtLast (phases : List Core.PipelinePhase) :
    List Core.PipelinePhase × List String :=
  let isS (p : Core.PipelinePhase) := p.phase.name == Core.passStringsToSmt.phase.name
  match phases.find? isS with
  | some s =>
    if (phases.getLast?.map isS) == some true && phases.countP isS == 1 then (phases, [])
    else
      let rest := phases.filter (!isS ·)
      (rest ++ [s], [s!"Warning: moved phase `{Core.phaseName s}` to the end of the order, after \
        `{(rest.getLast?.map Core.phaseName).getD ""}`: it runs right before the verification back end, \
        so that no phase rewrites the SMT-LIB strings it writes."])
  | none => (phases, [])

/-- `validatePipelineFromExact`, repairing an order that does not validate because
    `noPolymorphicFunctions` holds before `termCheck` and nothing establishes it again after:
    validate it with `monomorphizeFunctions` run at the earliest position after `termCheck`
    where it validates (`remonomorphizeAfterTermCheck`), and return a warning saying so. The
    order is repaired rather than refused because it relied only on `termCheck` keeping
    `noPolymorphicFunctions`, which `monomorphizeFunctions` restores. -/
def Core.validatePipelineFromRepairingMono (entryFacts : Core.ProgramFactSet)
    (phases : List Core.PipelinePhase) :
    Except String (Core.ValidatedPipeline entryFacts × List String) :=
  match Core.validatePipelineFromExact entryFacts phases with
  | .ok vp => .ok (vp, [])
  | .error e =>
    let repaired := (Core.remonomorphizeAfterTermCheck entryFacts phases).findSome?
      fun (after, ps) =>
        match Core.validatePipelineFromExact entryFacts ps with
        | .ok vp => some (after, vp)
        | .error _ => none
    match repaired with
    | none => .error e
    | some (after, vp) =>
      .ok (vp, [s!"Warning: inserted phase \
        `{Core.phaseName Core.passMonomorphizeFunctions}` after `{after}`: \
        `{Core.phaseName Core.passTermCheck}` declares polymorphic rank functions, which a \
        later phase needs specialized."])

/-- Like `validatePipelineFromExact`, but repairing three kinds of order it refuses, with a
    warning for each repair: `stringsToSmt` is moved last when a phase follows it
    (`stringsToSmtLast`), `monomorphizeFunctions` is inserted after `termCheck` when a later phase
    needs it (`validatePipelineFromRepairingMono`), and `stringsToSmt` is removed when the other
    phases do not keep what it requires (the order then validates as without it). -/
def Core.validatePipelineFromRepairing (entryFacts : Core.ProgramFactSet)
    (phases : List Core.PipelinePhase) :
    Except String (Core.ValidatedPipeline entryFacts × List String) := do
  let (phases, moved) := Core.stringsToSmtLast phases
  match Core.validatePipelineFromRepairingMono entryFacts phases with
  | .ok (vp, ws) => return (vp, moved ++ ws)
  | .error e =>
    -- An order whose other phases do not keep what `stringsToSmt` requires runs without it, with
    -- a warning: the SMT encoder then refuses each obligation over a string of another carrier,
    -- as when no order ran the phase, and every other obligation keeps its verdict.
    let isS (p : Core.PipelinePhase) := p.phase.name == Core.passStringsToSmt.phase.name
    if !phases.any isS then throw e
    let rest := phases.filter (!isS ·)
    match Core.validatePipelineFromRepairingMono entryFacts rest with
    | .ok (vp, ws) =>
      return (vp, moved ++ ws ++ [s!"Warning: removed phase `{Core.phaseName Core.passStringsToSmt}`: \
        {e}. Obligations over a string type other than SMT-LIB's get an SMT encoding error."])
    | .error _ => throw e

/-- `validatePipelineFromRepairing` for a phase list that assumes nothing about its input. -/
def Core.validatePipelineRepairing (phases : List Core.PipelinePhase) :
    Except String (Core.ValidatedPipeline Core.ProgramFactSet.empty × List String) :=
  Core.validatePipelineFromRepairing Core.ProgramFactSet.empty phases

/-- Validate a phase list against facts `entryFacts` assumed to hold on the input program,
    both that its phases compose and that what they establish covers what the verification
    back end requires of the program they produce. It may insert `monomorphizeFunctions` after
    `termCheck` and move `stringsToSmt` last, as `validatePipelineFromRepairing` does, without a
    warning; the pipeline's `phases` show the order run. Use `validatePipelineFromExact` to validate the order
    exactly as given, or `validatePipelineFromRepairing` to get the warning. The
    result is indexed by `entryFacts`, so `verifyProgram` will require a proof that they hold
    of the program verified. This is the API-only path a Lean front end uses to skip phases
    whose facts it can prove of its own output. -/
def Core.validatePipelineFrom (entryFacts : Core.ProgramFactSet)
    (phases : List Core.PipelinePhase) :
    Except String (Core.ValidatedPipeline entryFacts) :=
  (Core.validatePipelineFromRepairing entryFacts phases).map (·.1)

/-- `validatePipelineFrom` for a phase list that assumes nothing about its input program. On
    failure, an explanatory diagnostic; on success, a `ValidatedPipeline` the type of which
    carries the composition proof, so an unchecked order cannot reach `verifyProgram`. -/
def Core.validatePipeline (phases : List Core.PipelinePhase) :
    Except String (Core.ValidatedPipeline Core.ProgramFactSet.empty) :=
  Core.validatePipelineFrom Core.ProgramFactSet.empty phases

/-- `phases` with `extra` inserted directly after the phase named `after`.
    Anchoring by name rather than by index is what lets a caller place a phase
    relative to one whose facts it needs — procedure inlining after
    `assertNoCFGBodies`, which establishes the structured bodies inlining
    requires. An anchor that is not in the list is an error rather than a
    silent placement, since the position is the point. -/
def Core.splicePhasesAfter (after : String) (extra : List Core.PipelinePhase)
    (phases : List Core.PipelinePhase) : Except String (List Core.PipelinePhase) :=
  match phases.findIdx? (fun p => Core.phaseName p == after) with
  | some i => .ok (phases.take (i + 1) ++ extra ++ phases.drop (i + 1))
  | none => .error s!"Cannot splice after phase '{after}': no phase of that name \
                      is in the list."

/-- The default order of `options` without contextual rewriting (`passContextualRewrite`),
    validated. A test of a later phase or of the solver back end runs in this order, so that each
    goal reaches what it tests as the VC generator writes it. -/
def Core.pipelineWithoutContextualRewrite
    (options : Core.VerifyOptions := Core.VerifyOptions.default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default) :
    Except String (Core.ValidatedPipeline Core.ProgramFactSet.empty) :=
  Core.validatePipeline ((Core.corePipelinePhases options moreFns).filter
    (Core.phaseName · != "contextualRewrite"))

/-! ### Resolving a phase list from names

A command that lets a user name phases needs to turn those names into phases,
resolving `assert<Fact>` forms, and to render what is available. These helpers do
that, so a command and the API agree on what a name means.

The flags themselves are deliberately not declared here. Whether phase selection
belongs to `verify` alone or to a shared set of commands is not settled, so
nothing advertises the flags yet; the rendered text names `--phases` and
`--display-phases` as the intended spelling for whoever wires them up. -/

/-- The name of the `assert` phase for a fact (`Core.ProgramFact.assertPhaseName`). -/
def Core.assertPhaseName (f : Core.ProgramFact) : String := f.assertPhaseName

/-- The `assert<Fact>` phase a name denotes, if any: for a fact `F` with an
    executable check, `assertPhaseName F` is `assertPhase F`. A fact without a
    check (`typeAnnotated`) has no assert form, so `none`. -/
def Core.assertPhaseFor (phaseName : String) : Option Core.PipelinePhase :=
  (Core.ProgramFact.all.find? fun f => phaseName == f.assertPhaseName).bind
    fun f => if h : f.check?.isSome = true then some (f.assertPhase h) else none

/-- The phase that checks `f` on the program and passes it through
    (`Core.ProgramFact.assertPhase`). -/
def Core.assertPhase (f : Core.ProgramFact) (hc : f.check?.isSome = true := by decide) :
    Core.PipelinePhase :=
  f.assertPhase hc

abbrev Core.PhaseFlagNames := Strata.Pipeline.PhaseFlagNames

/-- The phase list as its dependency table: a numbered row per phase in run order, a column
    per fact, and the back end as the final requirements-only row, so a caller assembling a
    list sees where each fact is established, required, preserved or dropped. -/
def Core.displayPhaseContractsText (phases : List Core.PipelinePhase) : String :=
  Core.phaseTable phases
    (consumer := some ("the verification back end", Core.backEndRequiredFacts))

/-- The merge modes the symbolic execution phase takes in a phase list, as `symExec:MODE`: the
    modes of `--vcgen symexec:MODE`. -/
def Core.symExecModeNames : String := "per-path, merged or merge-above:N (N ≥ 1)"

/-- The options common subexpression elimination takes in a phase list, as
    `commonSubexprElim:minTreeSize=N`. -/
def Core.cseOptionNames : String :=
  "minTreeSize=N: run only on a program with an expression whose tree has more than N nodes"

/-- The generators the passive VC phase takes in a phase list, as `passiveVC:GEN`. -/
def Core.passiveVCGenNames : String := "usp (strongest postconditions) or uwp (weakest preconditions)"

/-- The passive VC phase of `--vcgen usp` or `--vcgen uwp` (`vcgen`), as that order builds it
    from `options`, with the validation prefixes of the phases before it, and with the
    back-links that order wires it with (`passiveVCWired`). -/
def Core.passPassiveVC (vcgen : Core.VCGenMode)
    (options : Core.VerifyOptions := Core.VerifyOptions.default) : Option Core.PipelinePhase :=
  ((Core.passiveVCGenPhases { options with vcgen }).find? (·.phase.name == "passiveVC")).map
    Core.passiveVCWired

/-- Resolve a list of phase spellings against the phases `available`: a phase is found by its
    `spelling`, which is its name unless it was built with options. Also accepted are
    `assert<Fact>` forms, and the three families of phases whose options live in the name, when
    `available` holds a phase of the family: the passive VC phase, `passiveVC` (the one in
    `available`) or `passiveVC:GEN` (of `--vcgen GEN`, `GEN` being `usp` or `uwp`,
    `passPassiveVC`); symbolic execution, `symExec` (merging at every join)
    or `symExec:MODE` (under merge mode `MODE`, `MergeMode.ofString?`, the modes of `--vcgen
    symexec:MODE`), built from `options`; and common subexpression elimination,
    `commonSubexprElim` (on every program) or `commonSubexprElim:minTreeSize=N`
    (`commonSubexprElimPhase (minTreeSize := some N)`). A caller decides what is nameable: the
    option-derived pipeline, plus any phase outside it that it is willing to run. An unknown name,
    or options that name nothing, is a user error. -/
def Core.resolvePhases (available : List Core.PipelinePhase) (requested : List String)
    (hint : String := "") (options : Core.VerifyOptions := Core.VerifyOptions.default) :
    Except String (List Core.PipelinePhase) :=
  let symExecName := Core.phaseName (Core.passSymExec options)
  let cseName := Core.phaseName Core.passCommonSubexprElim
  -- A phase of the family named `base`, when `available` holds one: `bare` for `base`, and
  -- `withOptions o` for `base:o`, an error naming `what` comes after `base:` when that is `none`.
  let family (nm base : String) (bare : Core.PipelinePhase)
      (withOptions : String → Option Core.PipelinePhase) (what expected : String) :
      Option (Except String Core.PipelinePhase) :=
    if !available.any (Core.phaseName · == base) then none
    else if nm == base then some (.ok bare)
    else (nm.dropPrefix? s!"{base}:").map fun o => match withOptions o.toString with
      | some p => .ok p
      | none => .error s!"Invalid {what} in '{nm}': after '{base}:' comes {expected}."
  let passiveVC := available.find? (Core.phaseName · == "passiveVC")
  requested.mapM fun nm =>
    match available.find? (·.spelling == nm) with
    | some p => .ok p
    | none =>
      let fromFamily :=
        family nm cseName Core.passCommonSubexprElim
          (fun o => ((o.dropPrefix? "minTreeSize=").bind (·.toString.toNat?)).map fun n =>
            _root_.Core.commonSubexprElimPhase (minTreeSize := some n))
          "option" Core.cseOptionNames
        <|> family nm symExecName (Core.passSymExec { options with vcgen := .symexec .default })
          (fun m => (_root_.Core.MergeMode.ofString? m).map fun mode =>
            Core.passSymExec { options with vcgen := .symexec mode })
          "merge mode" Core.symExecModeNames
        <|> passiveVC.bind fun bare => family nm "passiveVC" bare
          (fun g => match g with
            | "usp" => Core.passPassiveVC .usp options
            | "uwp" => Core.passPassiveVC .uwp options
            | _ => none)
          "generator" Core.passiveVCGenNames
      match fromFamily with
      | some r => r
      | none =>
        match Core.assertPhaseFor nm with
        | some p => .ok p
        | none => .error (Strata.Pipeline.unknownPhaseName nm hint)

/-- The text describing the available phases: the default order as a pasteable
    `--phases` argument, each phase in its `spelling`, so that the order given back to
    `--phases` runs the same phases, and the phases available but not in that order. -/
def Core.displayPhasesText (flags : Core.PhaseFlagNames)
    (defaultPhases : List Core.PipelinePhase)
    (extras : List Core.PipelinePhase := []) : String :=
  let names := (defaultPhases ++ extras).map Core.phaseName
  let symExecName := Core.phaseName (Core.passSymExec)
  let cseName := Core.phaseName Core.passCommonSubexprElim
  Strata.Pipeline.displayPhasesText flags "phases" "requires and delivers"
    (defaultPhases.map (·.spelling)) (extras.map (·.spelling))
    ++ (if names.contains symExecName then
          s!"\n\n{symExecName} merges paths at every join; {symExecName}:MODE sets its merge mode, \
            MODE being {Core.symExecModeNames}."
        else "")
    ++ (if names.contains cseName then
          s!"\n\n{cseName} runs on every program; {cseName}:minTreeSize=N runs only on a program \
            with an expression whose tree has more than N nodes."
        else "")
    ++ (if names.contains "passiveVC" then
          "\n\npassiveVC:usp derives the verification conditions by strongest postconditions, \
            passiveVC:uwp by weakest preconditions."
        else "")

/-- Front-end phase: any translation from a source language to Core may
    introduce over-approximations. Until front-ends can validate models or
    determine that an assertion is unaffected, all sat results are converted
    to unknown. -/
def frontEndPhase : Core.AbstractedPhase where
  name := "FrontEnd"
  getValidation _ := .modelToValidate (fun _ _ => /- TODO -/ none)

/-! ### Analysis of Core programs -/

/-- The verifier of the Lean modes (`--vcgen lean-comp`, `--vcgen lean-step`): verifies
    `program` in the mode `options.vcgen` over the factory of the program, and reports a type
    error with the file map. -/
abbrev Core.LeanVerifier : Type :=
  Core.Program → Core.VerifyOptions → Option Lean.FileMap → EIO String Core.VCResults

/-- The verifier of the Lean modes that `Core.verifyProgram` calls, `none` until the module
    `Strata.Cli.LeanVCGen` installs it when it is initialized. That module imports the Lean modes'
    driver, which this module does not. -/
initialize Core.leanVerifier : IO.Ref (Option Core.LeanVerifier) ← IO.mkRef none

/--
Verify a Core program, including any external solver invocation that is
necessary.

The basic call form passes just `program` and `options`.

Verifying only some procedures requires two `filterProcedures` phases at specific
positions — one before the entry assertions, one after precondition elimination,
which targets the procedures generated from those named. `options.proceduresToVerify`
puts those phases into the phase list, so a caller supplying its own `pipeline`
gets the same filtering by building that pipeline from the options it verifies
with.

In a Lean mode of `options.vcgen`, no pipeline phase and no solver runs: a non-default
`moreFns`, `pipeline`, `externalPhases`, `entryFacts`, `mkDischarge`, `solver`, `mkSession` or
`options.vcDirectory` is refused, as are the options this mode does not apply: a check mode
other than deductive, a check level other than minimal, `checkOnly` and a path cap. The
verification is timed as the phase `leanVerification` of `pipelineCtx`.
-/
def Core.verifyProgram
    (program : Core.Program)
    (options : Core.VerifyOptions := .default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    (externalPhases : List Core.AbstractedPhase := [])
    (entryFacts : Core.ProgramFactSet := Core.ProgramFactSet.empty)
    (pipeline : Option (Core.ValidatedPipeline entryFacts) := none)
    (entryFactsHold : entryFacts.holds program :=
      by exact Core.ProgramFactSet.empty_holds _)
    (mkDischarge : Option Core.MkDischargeFn := none)
    (pipelineCtx : Option Pipeline.PipelineContext := none)
    (fileMap : Option Lean.FileMap := none)
    (solver : Option Core.CoreSMTSolver := none)
    (mkSession : Option Core.IncrementalSolve.SessionFactory := none)
    (heapPreparation : Core.HeapPreparation program moreFns := .needed)
    : EIO String Core.VCResults := do
  -- `--vcgen` dispatch: `Core.corePipelinePhases` returns the phases of the
  -- chosen generator, and all generators reach the same back end.

  if options.vcgen.isLean then
    let ignored := (if moreFns.toArray.isEmpty then [] else ["moreFns"]) ++
      (if pipeline.isSome then ["pipeline"] else []) ++
      (if externalPhases.isEmpty then [] else ["externalPhases"]) ++
      (if mkDischarge.isSome then ["mkDischarge"] else []) ++
      (if solver.isSome then ["solver"] else []) ++
      (if mkSession.isSome then ["mkSession"] else []) ++
      (if (Strata.Pipeline.factsOf entryFacts).isEmpty then [] else ["entryFacts"]) ++
      (if options.vcDirectory.isSome then ["options.vcDirectory"] else []) ++
      (if options.leanExport.isSome then ["options.leanExport"] else [])
    unless ignored.isEmpty do
      throw s!"--vcgen {options.vcgen.flagName}: {", ".intercalate ignored} \
        cannot be used with a Lean verification mode, which runs no pipeline phase and no solver \
        and states its certificates over the factory of the program"
    let unsupported :=
      (if options.checkMode = .deductive then [] else ["options.checkMode other than deductive"])
      ++ (if options.checkLevel = .minimal then [] else ["options.checkLevel other than minimal"])
      ++ (if options.checkOnly then ["options.checkOnly"] else [])
      ++ (if options.pathCap.isSome then ["options.pathCap other than none"] else [])
      ++ (if options.contractWF = .lemmas then [] else ["options.contractWF other than lemmas"])
      ++ (if options.stopOnFirstError then ["options.stopOnFirstError"] else [])
    unless unsupported.isEmpty do
      throw s!"--vcgen {options.vcgen.flagName}: {", ".intercalate unsupported} \
        cannot be used with a Lean verification mode, which checks validity only, by \
        certificates, finds no bugs, has no step before checking them to stop at, and runs no \
        symbolic evaluation"
    let some verifyInLean ← (Core.leanVerifier.get : BaseIO _) |
      throw s!"--vcgen {options.vcgen.flagName} is not available: the module \
        Strata.Cli.LeanVCGen, which installs it, is not imported"
    let run := verifyInLean program options fileMap
    return ← match pipelineCtx with
      | some pctx => pctx.withPhase "leanVerification" run
      | none => run
  let runVerification (tempDir : System.FilePath) : IO Core.VCResults :=
    EIO.toIO (fun dm =>
        let dm := if options.heapApi then dm else Core.Heap.Hosting.withHostedHint program dm
        IO.Error.userError (toString (dm.format fileMap)))
      (_root_.Core.verify program tempDir options moreFns externalPhases
        (entryFacts := entryFacts) (pipeline := pipeline) (entryFactsHold := entryFactsHold)
        (solver := solver) (mkDischarge := mkDischarge) (mkSession := mkSession)
        (pipelineCtx := pipelineCtx) (fileMap := fileMap)
        (heapPreparation := heapPreparation))
  let ioAction := match options.vcDirectory with
    | .some vcDir => IO.FS.createDirAll vcDir *> runVerification vcDir
    | .none => IO.FS.withTempDir runVerification
  IO.toEIO (fun e => s!"{e}") ioAction

/--
Convenience wrapper that translates a generic `Strata.Program` to `Core.Program`
and verifies it. Equivalent to `strataProgramToCore` followed by `verifyProgram`,
with DDM translation errors panicking and verifier diagnostics formatted using
`ictx.fileMap`.
-/
def Core.verify
    (env : StrataDDM.Program)
    (ictx : Lean.Parser.InputContext := Inhabited.default)
    (options : Core.VerifyOptions := .default)
    (moreFns : @Lambda.Factory Core.CoreLParams := Lambda.FactoryG.default)
    (externalPhases : List Core.AbstractedPhase := [])
    (pipeline : Option (Core.ValidatedPipeline Core.ProgramFactSet.empty) := none)
    (mkDischarge : Option Core.MkDischargeFn := none)
    (pipelineCtx : Option Pipeline.PipelineContext := none)
    (solver : Option Core.CoreSMTSolver := none)
    (mkSession : Option Core.IncrementalSolve.SessionFactory := none)
    : IO Core.VCResults := do
  -- Run the translation within a pure phase so that we can capture the timing
  -- properly, and unwrap the error outside of it.
  let translate (_ : Unit) :
      Except String (Σ p, Core.HeapPreparation p moreFns) × List Message :=
    match h : strataProgramToCoreWithWarnings env ictx options.heapApi moreFns options with
    | (.error msg, warnings) => (.error msg, warnings)
    | (.ok p, warnings) =>
      if enabled : options.heapApi then
        have checked : (strataProgramToCoreWithWarnings env ictx true moreFns options).1 = .ok p :=
          enabled ▸ congrArg Prod.fst h
        (.ok ⟨p, .prepared (Core.translateSourceWithWarnings_heapPrepared
          (Except.mapError_ok_h' checked))⟩, warnings)
      else (.ok ⟨p, .needed⟩, warnings)
  let (translated, warnings) ← show BaseIO _ from match pipelineCtx with
    | some pctx => pctx.withPhasePure "ddmToCore" translate
    | none => pure (translate ())
  -- A heap source is migrated at translation (`--migrate-decl-order`); its warnings are
  -- reported as `Core.verifyPipeline` reports those of the migration it runs itself.
  Core.reportMigrationWarnings pipelineCtx (some ictx.fileMap) warnings
  let ⟨program, prepared⟩ ← match translated with
    | .ok p => pure p
    | .error msg => throw (IO.userError msg)
  -- The caller-supplied `pipeline` (when present) assumes nothing at entry: a
  -- command line cannot prove entry facts, so this path is always empty-indexed.
  Core.verifyProgram program options moreFns
    (heapPreparation := prepared)
    (externalPhases := externalPhases)
    (pipeline := pipeline)
    (mkDischarge := mkDischarge)
    (pipelineCtx := pipelineCtx)
    (solver := solver)
    (mkSession := mkSession)
    (fileMap := some ictx.fileMap)
    |>.toIO (fun e => IO.Error.userError e)

/-- Convert a `Core.VCResult` to a `Diagnostic` if it should surface as a
diagnostic, looking up the file map for the obligation's source range. Returns
`none` for results that should not be surfaced (e.g. successful obligations). -/
def Core.VCResult.toDiagnostic (files : Map Strata.Uri Lean.FileMap) (vcr : Core.VCResult)
    (phases : List Core.AbstractedPhase := []) : Option Diagnostic := do
  let modelOption := toMessage vcr phases
  modelOption.map (fun dm => dm.toDiagnostic files)

end Strata

end -- public section
