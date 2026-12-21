/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.StatementSemantics
public import Strata.Languages.Core.Logic.LangDef
public import Strata.Transform.Specification
public import Strata.Languages.Core.WF
public import Strata.Languages.Core.Factory
public import Strata.Languages.Core.Options
public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.Logic.ContractToHoareTriple
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
public import Strata.DL.Lambda.FactoryWF
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.Factory

public section

/-! # Core-Level Specification

The entry condition of a Core procedure: `ProcEnvWF`, the well-formed program
state at its entry. `PhasePreservesContractTripleWhen`: a pipeline phase carries the
contract triple (`Core.Logic.Hoare.Procedure.contractTriple`) of a procedure of its output,
read over the factory the phase leaves, back to its input, read over the factory it starts
from. The axioms and distincts visible to a procedure
(`AxiomsBeforeProcedureDecl`) are in `Strata.Languages.Core.Logic.ContractToHoareTriple`.
What it means for a procedure to be correct, and for Core's verifier to be correct, is in
`Strata.Languages.Core.Analysis.ProcedureCorrectness`.
The `EventLang` bundles themselves (`EventLang.core`, `EventLang.coreBlock`,
`EventLang.coreCFG`) and their gates (`InitEnvWFParams`, `InitEnvWF`,
`BlockInitEnvWF`, `CFGInitEnvWF`) live in `Strata.Languages.Core.Logic.LangDef`.

A pipeline phase keeps programs well typed (`PhasePreservesWellTypedWhen`) when it turns every
program the typing relation `TypeSpec.ProgramWellTyped` accepts, in a context whose functions are
the factory of the state and which registers Core's built-in types, into one it accepts in the
context with its functions replaced by the factory the phase leaves, with no variable in scope
in either. The factory of the state it starts and ends in is well formed (`StateFactoryWF`).
-/

namespace Core.Specification

open Core Core.Logic Imperative Strata.Logic Imperative.Logic

/-! ## Well-formed program state at the entry of procedure -/

/-- The variables (paired with their declared monomorphic types) that must
    have been declared to make execution of the body of this procedure not
    stuck.

    inputs and outputs are included because the body refers to those variables
    without initialization.  Old snapshot variables for in-out parameters
    (those appearing in both inputs and outputs) are included because the body
    or spec of the procedure may refer to those with "old g".

    Each entry pairs the identifier with the type at which its initial value
    must be well-typed.  For an in-out parameter's old snapshot the type is the
    parameter's original declared type. -/
@[expose] def procVerifyInitIdents (proc : Procedure) :
    List (Expression.Ident × Lambda.LMonoTy) :=
  proc.header.inputs.toList ++
  proc.header.outputs.toList ++
  (proc.header.getInoutParams.toList).map (fun (id, ty) => (CoreIdent.mkOld id.name, ty))

/-- A well-formed initial environment for executing the procedure body.
    This captures the state after inputs, outputs, modified globals have been
    initialized and preconditions assumed.
    The well-formed environment also includes old snapshots in store, and the
    body is well formed to run from it under `params`.

    Procedure-correctness properties quantify over these environments, so they
    say nothing when `params` admits none. For example, with
    `declaredFuncs := fun _ => false`, `factoryDeclared` fails for every
    environment, and every procedure, even one with `ensures false`, satisfies
    them. Choose `params` so that it admits the program's entry environments. -/
structure ProcEnvWF (params : InitEnvWFParams) (proc : Procedure)
    (ρ : Imperative.Env Expression)
    extends WellFormedSemanticEval (P := Expression) ρ.factory where
  -- The verification env's store holds only values (true of reachable stores).
  -- The factory is read from the environment (`ρ.factory`).
  storeValues : Imperative.WellFormedStore ρ.store ρ.factory
  -- Every variable required by the body holds a value of its declared type
  -- in the initial verification environment.
  storeDefinedAndWellTyped : ∀ id ty, (id, ty) ∈ procVerifyInitIdents proc →
    ∃ v, ρ.store id = some v ∧
      HasVal.valueOfTy ρ.factory v (Lambda.LTy.forAll [] ty)
  -- When a procedure is called, the value of "old g" must be equal to "g"
  -- for in-out parameters.
  oldInoutMatchesInout : ∀ id ∈ ListMap.keys proc.header.getInoutParams,
    ρ.store id = ρ.store (CoreIdent.mkOld id.name)
  /-- The store binds only the formals and the `old` copies of the inout formals
      (`Procedure.entryScope`), as the frame a call builds does (`CallEntry.domIn_entryScope`).
      This loses no call: Core has no global variables, so a call frame binds nothing else. If
      globals are added, they must be admitted here and in `Procedure.entryScopeAsPredicate`.
      -/
  storeOnlyEntryScope : ρ.store.DomIn proc.entryScope
  -- Precondition holds in the body.
  preconditionsHold : ∀ (label : CoreLabel) (check : Procedure.Check),
    (label, check) ∈ proc.spec.preconditions.toList →
    Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  /-- A structured body, as the block the procedure's specifications wrap it
      in, is well formed to run from `ρ`. -/
  structuredBodyWF : ∀ ss opq, proc.body = .structured ss opq →
    Core.Logic.BlockInitEnvWF params [Stmt.block "" ss #[]] ρ
  /-- A CFG body is well formed to run from `ρ`. -/
  cfgBodyWF : ∀ cfg opq, proc.body = .cfg cfg opq → Core.Logic.CFGInitEnvWF params cfg ρ

/-! ## The factory of a pipeline state -/

/-- **The factory of a pipeline state is well formed**: each of its functions is well formed
    (`Lambda.FactoryWF`), and, about the factory as a whole, it holds every function of
    `Core.Factory` under its name (`holdsCore`), it is closed (`exprsClosed`: its functions
    mention only its functions), its concrete evaluators commute with renaming operators
    (`concreteEvalRenamesOps`), and the type parameters of its functions occur in their
    signatures and are the only type variables of their annotations (`typeParamsScoped`). Its
    functions are no constructors (`notConstr`; a program's datatypes add constructors to its
    own runtime factory, not to the state's), and have well-typed bodies and axioms
    (`bodiesTyped`, `axiomsTyped`) that hold no datatype value (`noDataLits`). The first three
    are about the factory as a whole (what it contains, what its functions mention, the names a
    renaming keeps), so they are not facts of a function's `Lambda.LFuncWF`; the others are facts
    of each function that not every well-formed function has, so they are kept out of `LFuncWF`
    too. A phase that adds functions to the
    factory keeps them: monomorphization instantiates a function at ground types only, because
    the annotations it reads the instantiations off are ground, and its copies keep the evaluator
    of the function they copy. A phase that reads a model of its input as a model of its output
    with operators renamed needs the renaming property, and, to read each copy as the function it
    copies, that the functions it copies are typed and no constructors. -/
structure StateFactoryWF (F : Lambda.Factory CoreLParams) : Prop extends Lambda.FactoryWF F where
  holdsCore : ∀ (nm : String) (f : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some f →
    F[nm]? = some f
  exprsClosed : F.ExprsClosed
  concreteEvalRenamesOps : F.ConcreteEvalRenamesOps
  typeParamsScoped : F.TypeParamsScoped
  notConstr : ∀ f ∈ F.toArray, f.isConstr = Bool.false
  bodiesTyped : ∀ f ∈ F.toArray, ∀ b, f.body = some b → b.HasTypeA [] f.output
  axiomsTyped : ∀ f ∈ F.toArray, ∀ a ∈ f.axioms, a.HasTypeA [] .bool
  noDataLits : ∀ f ∈ F.toArray, ∀ e ∈ f.body.toList ++ f.axioms, ∀ c ∈ e.getConsts,
    c.hasData = Bool.false

/-! ## Phases that keep programs well typed -/

/-- **A phase keeps programs well typed under `Pre`**: every successful run of `phase` on a
    program `p` well typed (`TypeSpec.ProgramWellTyped`) in the context `C`, with no variable in
    scope (the empty scopes `[]`, those the type checker types a program in), with `Pre C p`,
    returns a program well typed in `C` with its functions replaced by the factory the run
    leaves. The run starts from a state `s` whose generator is well formed (`CoreGenState.WF`),
    so that it never draws a name twice, and whose factory is well formed (`StateFactoryWF`); the
    functions of `C` are that factory, and `C` registers every type of `Core.KnownTypes` at its
    arity. The run ends in a state `s'` with the same properties, so that the results of
    consecutive phases compose, each phase starting from the factory the one before it left.

    Only the functions of the context change, for a phase that adds functions to the factory of
    the state; a phase that leaves the factory alone types its output in `C`. Declarations a
    phase adds to the program, such as types or functions, are typed by `ProgramWellTyped`
    itself, which extends the context declaration by declaration.
    Unlike the `…From` statements (`PhaseOverapproximatesFrom`), whose condition is on the state
    and the program only, `Pre` also takes `C`, which is not part of the state.

    Where the equality `C.functions = s.factory` holds: from one phase to the next,
    `PhasePreservesWellTypedWhen.comp` and `Analysis.PhasesRun.preservesWellTyped` supply it by
    `rfl`, so only the start of a chain needs it. There the verifier types the program in
    `Core.initTyContext` extended by the caller's extra functions (`moreFns`) and starts the
    pipeline from `Core.Factory.addFactory moreFns`. With no extra functions both are
    `Core.Factory`, the case the `HoareAfter*` tests use; relating the two for other `moreFns` is
    not done yet. `Core.Factory` is well formed (`StateFactoryWF.core`). -/
@[expose] def PhasePreservesWellTypedWhen
    (Pre : Lambda.LContext CoreLParams → Program → Prop) (phase : PipelinePhase) : Prop :=
  ∀ (C : Lambda.LContext CoreLParams) (p : Program)
    (s : Transform.CoreTransformState) (p' : Program) (s' : Transform.CoreTransformState),
    s.genState.WF → StateFactoryWF s.factory → C.functions = s.factory →
    Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes →
    Pre C p → TypeSpec.ProgramWellTyped C [] p → phase.Runs s p s' p' →
    TypeSpec.ProgramWellTyped { C with functions := s'.factory } [] p' ∧ s'.genState.WF ∧
      StateFactoryWF s'.factory

/-! ## Preservation of contract triples by a pipeline phase -/

/-- **`phase` carries contract triples back from its output, under `Pre`**: every successful
    run of `phase` on a program `p` well typed (`TypeSpec.ProgramWellTyped`) in the context `C`,
    with no variable in scope, with `Pre C p f`, returns a program `p'` in which the procedure
    named `f` meeting its contract (`Core.Logic.Hoare.Procedure.contractTriple`) at `params'`
    gives the procedure named `f` in `p` meeting its own at `params`, at every instance of its
    type parameters. The premises on the states, the context and typing are those of
    `PhasePreservesWellTypedWhen`: the run starts from a state whose generator is well formed
    (`CoreGenState.WF`) and whose factory is well formed (`StateFactoryWF`), the functions of `C`
    are that factory, and `C` registers `Core.KnownTypes`.

    Each contract is read over the factory of its state: the input's declarations extend the
    factory the run starts from, and the output's the factory it leaves. A phase that stores
    functions in the factory of the state rather than in the program, such as
    `monomorphizeFunctionsPipelinePhase` (`Core.Transform.setFactory`), needs this, since its
    output mentions functions that only the new factory has. The output's contract is read at
    `params'` and the input's at `params`, so a phase can reserve in its input's entries a
    prefix its output uses. Loop elimination and the insertion of loop invariant checks use
    none of the state and typing premises. A phase that substitutes types, such as
    `genOpaqueTypeParamsPipelinePhase`, needs the input to be well typed to read its contract
    through the substitution. -/
@[expose] def PhasePreservesContractTripleWhen
    (Pre : Lambda.LContext CoreLParams → Program → String → Prop)
    (params params' : InitEnvWFParams) (phase : PipelinePhase) : Prop :=
  ∀ (C : Lambda.LContext CoreLParams) (p : Program)
    (s : Transform.CoreTransformState) (p' : Program) (s' : Transform.CoreTransformState)
    (f : String),
    s.genState.WF → StateFactoryWF s.factory → C.functions = s.factory →
    Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes →
    Pre C p f → TypeSpec.ProgramWellTyped C [] p → phase.Runs s p s' p' →
    Core.Logic.Hoare.Procedure.contractTriple p' params' f s'.factory →
    Core.Logic.Hoare.Procedure.contractTriple p params f s.factory

end Core.Specification
