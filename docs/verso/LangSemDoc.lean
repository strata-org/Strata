/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import VersoManual

import Strata.DL.Imperative.Cmd
import Strata.DL.Imperative.CmdTrace
import Strata.DL.Imperative.CmdSemantics
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.Stmt
import Strata.DL.Imperative.StmtSemantics
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.KleeneStmt
import Strata.DL.Imperative.KleeneStmtSemantics
import Strata.DL.Imperative.CFGSemantics
import Strata.DL.Imperative.MetaData
import Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.LExprEvalSound
import Strata.DL.Lambda.LExprTypeSpec
import Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprResolveAnnotated
import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import Strata.Languages.Core.Procedure
import Strata.Languages.Core.Program
import Strata.Languages.Core.StatementSemantics
import Strata.Languages.Core.Typing.Spec.CommandTypeSpec
import Strata.Languages.Core.Typing.Spec.DatatypeTypeSpec
import Strata.Languages.Core.Typing.Spec.FunctionTypeSpec
import Strata.Languages.Core.Typing.Spec.ProcedureTypeSpec
import Strata.Languages.Core.Typing.Spec.ProgramTypeSpec
import Strata.Languages.Core.Typing.Spec.TypingSpec
import Strata.Languages.Core.Typing.Spec.NamesWF
import Strata.DL.Imperative.Logic.LangDef
import Strata.DL.Imperative.Logic.TraceInterp
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Transform.Specification
import Strata.Transform.CoreSpecification
import Strata.Languages.Core.Analysis.ProcedureCorrectness
import Strata.Transform.SpecHoareConnection
import Strata.Transform.SpecificationProps
import Strata.Transform.InsertLoopInvariantAssertsCoreCorrect
import Strata.Languages.Core.Logic.LangDef
import Strata.DL.Imperative.Logic.HoareTotalTemplate
import Strata.Languages.Core.Logic.ContractToHoareTriple
import Strata.Languages.Core.Logic.Separation
import Strata.Languages.Core.Logic.SeparationTotal
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic

open Lambda
open Imperative
open Core

-- This gets access to most of the manual genre
open Verso.Genre Manual

-- This gets access to Lean code that's in code blocks, elaborated in
-- the same process and environment as Verso
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.docstring.allowMissing false

#doc (Manual) "The Strata Core Language Semantics" =>
%%%
shortTitle := "Strata Core Semantics"
%%%

# Formal Semantics of Lambda

This section describes the formal semantics of the Strata Core building blocks.
The layers compose: `Lambda` expressions are reduced via small-step reduction
or interpreted via a denotational semantics. Commands use an expression
evaluator over a variable store. Statements thread configurations through
commands, managing control flow.

## Operational Semantics

The operational semantics of the {name LExpr}`LExpr` type are specified using
the small-step inductive relation {name Lambda.Step}`Lambda.Step`.
This relation is parameterized by a `Factory`, which describes built-in
functions via an optional body and/or evaluation function.

{docstring Lambda.Step}

Typically we will want to talk about arbitrarily long sequences of steps, such
as from an initial expression to a value. The
{name Lambda.StepStar}`Lambda.StepStar` relation describes the reflexive,
transitive closure of the {name Lambda.Step}`Lambda.Step` relation.

{docstring Lambda.StepStar}

The predicate {name Lambda.LExpr.isValue}`isValue` returns
`true` for `LExpr` that is a value: constants, closed abstractions, constructor
applications of values, etc. A quantifier is never a value.

{docstring Lambda.LExpr.isValue}

The theorem {name Lambda.value_not_step}`value_not_step`
confirms the intended relationship between the two notions: no reduction rule of
{name Lambda.Step}`Step` fires on a value. The converse fails: some normal forms are not
values, e.g. closed quantifiers.

### Soundness of Partial Evaluator of Lambda

Alongside the relational semantics, `Lambda` provides an executable partial
evaluator, {name Lambda.LExpr.eval}`LExpr.eval`. It takes a fuel bound `n` and
reduces an expression as far as that fuel allows, returning the resulting
expression together with an `EvalResult` that classifies the outcome as
`outOfFuel`, a `value`, or a `nonvalue`.

The theorem {name Lambda.eval_StepStar}`eval_StepStar` states the soundness of
evaluator with respect to the operational semantics. For every fuel
bound `n`, the expression `LExpr.eval n F env e` is reachable from `e` by zero
or more {name Lambda.Step}`Step`s (up to metadata — see below).

### Invariance under Metadata

The theorem {name Lambda.eval_eraseMetadata_invariant}`eval_eraseMetadata_invariant`
srates that expressions that agree up to metadata evaluate under
{name Lambda.LExpr.eval}`LExpr.eval` to results that again agree up to
metadata. This guarantees that the concrete metadata a front end chooses to
record can never change the computed value.

## Denotational Semantics

In addition to the operational semantics, Strata provides a denotational
semantics for `Lambda` (`LExpr.denote`) that interprets well-typed expressions
as Lean values. This enables reasoning about program meaning without stepping
through individual reductions.

The denotation maps monomorphic types to Lean types via _sorts_. A
{name Lambda.LSort}`LSort` is a ground monomorphic type — an `LMonoTy` with no
free type variables. The {name Lambda.SortDenote}`SortDenote` function interprets
sorts into Lean types: built-in sorts (bool, int, real, string, bitvec, arrow)
are mapped to their Lean counterparts, and all others are delegated to a
user-provided type constructor interpretation
({name Lambda.TyConstrInterp}`TyConstrInterp`).

The denotational style has three practical advantages over the small-step relation.
First, the substitution algorithm is not in the trusted base.
Second, `LExpr.denote` produces ordinary Lean terms, so proofs can work over
native Lean values instead of `LExpr` syntax, which can be quite verbose to
manipulate (the operational semantics always operates on `LExpr`).
Third, it gives a natural account of the `forall`/`exists` quantifiers: a quantified Lambda
expression is denoted directly by the corresponding Lean quantifier
(currently the rules in operational semantics are confined to computable expressions only).
The small-step semantics, in turn, doesn't require the expression to be type-annotated, and
remains the better tool for describing traditional programming-language concepts -
such as type safety and what counts as a value - which are naturally phrased in terms
of reduction and normal forms.

{docstring Lambda.LSort}

{docstring Lambda.SortDenote}

The denotation function `LExpr.denote` interprets a well-typed annotated
expression into a Lean value of the appropriate type. It is parameterized by
interpretations for type constructors, operators, and free variables. Each
Lambda construct is denoted into the corresponding Lean one; for example, an
if-then-else becomes a Lean if-then-else, a `forall` quantifier becomes a Lean
`forall`, and so on. Since Lambda allows unbounded quantification and equality
over arbitrary types, this denotation can be used only for reasoning, not for
computation. Validity of a Lambda expression means that `LExpr.denote` evaluates
to `true` under all possible interpretations.

### Consistency with Operational Semantics

The theorem `Step.denote_preserved` states that a single evaluation step
preserves the denotation of an expression. `StepStar.denote_preserved` lifts
this to `StepStar`, showing that denotation is preserved across arbitrary
reduction sequences.

## Type System

The syntax document introduces `Lambda`'s polymorphic, Hindley-Milner typing
relation {name Lambda.LExpr.HasType}`HasType`, which assigns type schemes
({name Lambda.LTy}`LTy`) under an `LContext` and a `TContext`. For the semantics,
the relevant relation is its annotated counterpart,
{name Lambda.LExpr.HasTypeA}`HasTypeA`.

In an annotated expression, every operator, free variable, and
abstraction/quantifier binder carries an explicit {name Lambda.LMonoTy}`LMonoTy`,
and `HasTypeA Δ e τ` checks that those annotations are mutually consistent — with
`Δ` the de Bruijn context giving the types of the enclosing bound variables.
Because the annotations already pin down every choice, the relation is
deterministic: a well-annotated expression has a unique - hence principal - type.
Equivalently, `HasTypeA` is the declarative counterpart of the decidable checker
`LExpr.typeCheck`, and the two are proved equivalent.

Type inference is implemented by `LExpr.resolve`, which elaborates a raw
expression — inferring types and filling in the annotations that `HasTypeA`
reads. The implementation is verified against *both* typing relations:

- `resolve_HasType` (in `LExprTypeSpec.lean`) shows that a successful
  type inference (`LExpr.resolve`) implies the input expression has the
  inferenced type under the `HasType` relation.
- `resolve_HasTypeA` (in `LExprResolveAnnotated.lean`) shows that the
  output expression has the inferenced type under `HasTypeA`.

The `HasTypeA` guarantee is the one that feeds the denotational semantics: it is
exactly the hypothesis `LExpr.denote` requires, so every expression that passes
the checker can be given a well-defined denotation.
Also, `Step.type_preserved` proves the type preservation of `Step` with respect
to `HasTypeA`.

# Formal Semantics of Imperative

## Command Semantics

The semantics of commands are specified in terms of how they interact with a
program state.

{docstring Imperative.Env}

Given a state, the {name InitState}`InitState` relation describes how a
variable obtains its initial value, and the
{name UpdateState}`UpdateState` relation describes how a variable's value can
change.

{docstring Imperative.InitState}

{docstring Imperative.UpdateState}

Given these state relations, the semantics of each command is specified by the
{name Imperative.EvalCmdE}`EvalCmdE` relation, which updates the store and emits
a chronological list of observations. Each assertion, assumption, or cover
captures its condition and the semantic snapshot where the command was
encountered.

{docstring Imperative.EventArg}

{docstring Imperative.Event}

{docstring Imperative.Trace}

The event payload type is a parameter of the command-evaluator interface, so a
custom command language may use its own observation type. The base Imperative
commands instantiate it with {name Imperative.Event}`Event P`.

{docstring Imperative.EvalCmdParamE}

For the base commands, the emitted trace is a deterministic function of the
command, factory, and input store.

{docstring Imperative.Cmd.emittedEvents}

The base-command rules are stated once over an abstract state, which they read and write only
through explicit store operations.

{docstring Imperative.EvalCmdStateE}

Core's base-command relation is the instance at the variable store itself.

{docstring Imperative.EvalCmdE}

The relation agrees with that deterministic trace.

{docstring Imperative.EvalCmdE.emitted_eq}

## Structured Statement Semantics

The semantics of the {name Stmt}`Stmt` type is defined in terms of
*configurations*, represented by the {name Imperative.Config}`Config` type.

{docstring Imperative.Config}

The {name Imperative.StepStmtE}`StepStmtE` relation describes how each type of
statement transforms configurations, labeling each transition with the events
emitted by its active command. It is parameterized by a command evaluator
(because statements are parameteric to the list of defined commands).
Administrative control-flow transitions emit the empty event list, and sequence
and block frames propagate the active inner step's events unchanged. The
expression factory is immutable during execution: it is carried in the
environment to evaluate expressions, and no statement step mutates it.

{docstring Imperative.StepStmtE}

The traced reflexive-transitive closure concatenates each step's event list in
execution order.

{docstring ReflTransTrace}

{docstring Imperative.StepStmtStarE}

For base Imperative commands, the active configuration also determines its next
event list.

{docstring Imperative.Config.emittedEvents}

## Control-Flow Graph Semantics

The unstructured control-flow graphs introduced in "The Strata Core Language
Syntax" are given a small-step, per-command operational semantics. Execution
state is tracked by a {name Imperative.CFGConfig}`CFGConfig`.

{docstring Imperative.CFGConfig}

The CFG step rules are stated once over bundled configuration operations, as the base-command
rules are.

{docstring Imperative.CFGConfigGeneric}

{docstring Imperative.StepCFGGeneric}

The {name Imperative.StepCFGE}`StepCFGE` relation takes one execution step over a
deterministic CFG, emitting the events of the command it runs. It is the instance of these rules
at Core's configurations.

{docstring Imperative.StepCFGE}

{docstring Imperative.StepCFGStarE}

## Well-Formedness of the `PureExpr` Evaluator

As described in "The Strata Core Language Syntax", instantiating `Imperative` needs
to provide the expression language `PureExpr`.
On top of it, the well-formedness conditions of the evaluator
`PureExpr.eval` must be provided (bundled as
{name Imperative.WellFormedSemanticEval}`WellFormedSemanticEval`) against its
factory of choice. See
`Strata/Languages/Core/InstWellFormedSemanticsEval.lean` for Strata Core's
discharge of these predicates.

{docstring Imperative.WellFormedSemanticEvalBool}

{docstring Imperative.WellFormedSemanticEvalVal}

{docstring Imperative.WellFormedSemanticEvalVar}

{docstring Imperative.WellFormedSemanticEvalExprCongr}

{docstring Imperative.WellFormedSemanticEvalInt}

{docstring Imperative.WellFormedSemanticEvalMono}

{docstring Imperative.WellFormedSemanticEvalRename}

{docstring Imperative.WellFormedSemanticEval}


# Formal Semantics of Core

Strata Core's expressions are `Lambda` expressions and its statements are
`Imperative` statements, so a Core program is evaluated by the `Lambda` and
`Imperative` semantics above, instantiated at Core's expression and command types.

## Type System

Core's well-typedness is specified declaratively, in three parts.

The typechecker spec describes the program as the user wrote it. Its judgments,
one per syntactic category, type expressions with the polymorphic `HasType`
relation of the Lambda type system above. They accept written type variables
and type aliases, and layer up from commands to the whole program
({name Core.TypeSpec.ProgramHasType}`ProgramHasType`). The type of a declared
variable may use only type variables the user can write: not the checker's
generated names (prefix `$__ty`) nor reserved rigid names. Functions, procedures
and lemmas are typed up to a renaming of their type parameters that start with a
reserved prefix.

The typing relation describes the programs the checker is meant to output. Its
judgments, such as {name Core.TypeSpec.ProgramWellTyped}`ProgramWellTyped`,
state the same rules over variable type scopes, without aliases or written type
variables, with expressions typed by `HasTypeA` and fully annotated.

The name conditions, such as {name Core.TypeSpec.ProgramNamesWF}`ProgramNamesWF`,
state what the typing relation leaves out about the names a program uses:
program-wide distinctness and clashes between variables and functions. The
checker is meant to produce programs that satisfy both the typing relation and
the name conditions.

### Commands

Core's commands are the imperative commands plus a procedure `call`. Procedure
bodies are typed by
{name Core.TypeSpec.CmdExtHasType}`CmdExtHasType`, which extends the
imperative commands' relation {name Core.TypeSpec.CmdHasType}`CmdHasType`
with `call`. Both relations read each expression's annotations through the
environment of written type variables in scope. A type variable written in a
variable declaration's type denotes one type until the end of its block, branch
or loop body: after `var x : a := …`, a later annotation `a` in the same block
means the same type.

{docstring Core.TypeSpec.CmdExtHasType}

{docstring Core.TypeSpec.CmdHasType}

### Datatypes

A mutual datatype declaration is well-typed when registering an alias-equivalent
copy of the block with `LContext.addMutualBlock` succeeds. The registered block
is compatible with the written one
({name Core.TypeSpec.DeclHasType.type_data}`DeclHasType.type_data`).

{docstring Core.TypeSpec.MutualADTWF}

### Functions

Function declarations (recursive or not) are governed by
{name Core.TypeSpec.FuncHasTypeExact}`FuncHasTypeExact`, applied to a renaming
of their reserved type parameters
({name Core.TypeSpec.FuncAlphaVariant}`FuncAlphaVariant`).

{docstring Core.TypeSpec.FuncHasTypeExact}

### Procedures

Procedure declarations are governed by
{name Core.TypeSpec.ProcHasTypeExact}`ProcHasTypeExact`, applied to a renaming
of their reserved type parameters
({name Core.TypeSpec.ProcAlphaVariant}`ProcAlphaVariant`); its `bodyTyped` field
defers to {name Core.TypeSpec.ProcBodyHasType}`ProcBodyHasType`,
which types structured bodies and places no obligation on CFG bodies.

{docstring Core.TypeSpec.ProcHasTypeExact}

### Programs

Program typing is layered: a single declaration
({name Core.TypeSpec.DeclHasType}`DeclHasType`), the declaration list
({name Core.TypeSpec.DeclsHasType}`DeclsHasType`, which threads the context so
each declaration is checked against those before it), and the whole program
({name Core.TypeSpec.ProgramHasType}`ProgramHasType`).

{docstring Core.TypeSpec.DeclHasType}

{docstring Core.TypeSpec.DeclsHasType}

{docstring Core.TypeSpec.ProgramHasType}

## Procedure Calls

Core extends the `Imperative` commands with a procedure `call`. A call is
executed by descending into the callee's body
({name Imperative.EvalCmdExtE.call_sem}`EvalCmdExtE.call_sem`).

The callee a call runs is the named procedure instantiated at the call's type
arguments ({name Imperative.Calls.typeInstantiatedCallee}`Calls.typeInstantiatedCallee`),
which the type checker records on the call. Instantiating substitutes the type arguments for
the procedure's type parameters throughout its signature, contract and body
({name Core.Procedure.instantiateTypes}`Procedure.instantiateTypes`), so a polymorphic
procedure runs at the types of the call. A call without type arguments runs a monomorphic
callee as it is, and a call whose type arguments do not instantiate the callee (a wrong
number of them, or none for a polymorphic callee) has no step. The steps below
are those of this instance.

1. Evaluate the input and inout argument expressions, and read the current values
   of caller-side `out` actuals.
2. Initialize a fresh callee frame: bind input and inout formals to the evaluated
   argument values, copy the `out` values into output-only formals, and snapshot
   each inout formal as `old g`.
3. In the initialized callee frame, for each precondition in order: assert it, if it is
   non-free, with the call site as its primary provenance; then assume it, free or not, with
   the clause's own metadata. A later precondition, and the body, may rely on an earlier one.
4. Run the callee body in that frame. The `old g` snapshots continue to hold the
   values that the inout formals had immediately before the call.
5. In the final callee frame, for each postcondition in order: assert it, if it is non-free,
   with the clause's own metadata; then assume it, free or not, with the call site as its
   primary provenance, which the code after the call relies on.
6. Update the caller's state with the final values of the callee output formals.

Concrete execution of the body of procedure is what makes procedure inlining keep every run
of the source: the inlined program runs the same body. Inlining drops the callee's contract,
though, so the inlined program also has runs that the source does not, where a contract
clause the call assumes in steps 3 and 5 is false.
A contract version of call semantics is also defined at
{name Imperative.EvalCmdExtContractE.call_sem}`EvalCmdExtContractE.call_sem`. It does not
execute the body: after asserting and then assuming the preconditions as in step 3, it
havocs all initialized callee output formals, including inouts, and assumes the postconditions,
of the same instance of the callee, with the call site as their primary provenance. A call to
an opaque callee has this meaning in the executable semantics too. In this semantics, procedure
inlining becomes an underapproximating transform because it replaces the values
of havoc'ed output variables with concrete values.

## Procedures

A procedure body is verified against its contract by assuming the preconditions
on entry and asserting the postconditions on exit. This is a partial
correctness reading: a procedure is correct when, *if* its body terminates, the
postconditions hold. Termination is not part of the obligation and is not checked
for procedures.

## Programs and Declaration Order

A Core program is a list of declarations, and the order is
significant. When the i-th declaration
is elaborated it can refer only to the declarations that precede it (the 1st
through (i−1)-th). A declaration therefore cannot mention a name introduced later
in the program, unless the referred declaration is in the same `rec` block.


# Formally Reasoning about Imperative and Strata Core

## The Language Bundle (`Strata.Logic.EventLang P EventT`)

Strata provides formal definitions for reasoning about Imperative and Strata
Core. The framework is built on a small, language-agnostic abstraction, the
{name Strata.Logic.EventLang}`EventLang P EventT` bundle
(`P` is a parameter for the pure-expression type `PureExpr`, and `EventT` is the
event alphabet). It packages exactly what a program logic or a transform
specification needs from a language: a one-step relation that emits events,
together with a trace-producing closure, `EventLang.traceStar`.

{docstring Strata.Logic.EventLang}

The `EventLang` structure itself belongs to no dialect, and the definitions in
this chapter quantify over an arbitrary `EventLang`. For the Imperative dialect
the instances live in the `Imperative.Logic` namespace: structured statements,
block bodies, deterministic control-flow graphs
({name Imperative.Logic.EventLang.cfgE}`EventLang.cfgE`), and Kleene statements
({name Imperative.Logic.EventLang.kleeneE}`EventLang.kleeneE`). The structured
constructors package `StepStmtE` for individual statements and statement lists.
Their command evaluator determines `EventT`.

{docstring Strata.Logic.EventLang.TerminatesAt}

{docstring Strata.Logic.EventLang.Terminates}

{docstring Imperative.Logic.EventLang.imperativeE}

{docstring Imperative.Logic.EventLang.imperativeBlockE}

Strata Core instantiates these as
{name Core.Logic.EventLang.core}`EventLang.core`,
{name Core.Logic.EventLang.coreBlock}`EventLang.coreBlock`, and
{name Core.Logic.EventLang.coreCFG}`EventLang.coreCFG`. The Core language
bundles use their own initial-environment well-formedness predicates
{name Core.Logic.InitEnvWF}`InitEnvWF`,
{name Core.Logic.BlockInitEnvWF}`BlockInitEnvWF`, and
{name Core.Logic.CFGInitEnvWF}`CFGInitEnvWF`.
Core's logic and analysis judgements are mostly all over `EventLang.coreBlock`
because it is more convenient than `EventLang.core` which is about a single
statement (but still can have nested sub-statements).

## Interpreting Event Traces

Operational semantics records snapshots but does not itself decide whether the
captured conditions hold. A {name Imperative.ConditionInterp}`ConditionInterp`
provides a semantic world shared by the conditions in a trace and a predicate
for interpreting each captured `EventArg` in that world.

{docstring Imperative.ConditionInterp}

{docstring Imperative.Event.neutral}

Only assumption events constrain the worlds considered later in a trace.

{docstring Imperative.Trace.AssumptionsHold}

A trace is reachable when one shared world satisfies all of its assumptions.

{docstring Imperative.Trace.Reachable}

Assertion validity is a partial-correctness property. Each assertion occurrence
must hold in every world satisfying the assumptions that precede that occurrence;
later assumptions cannot discharge an earlier assertion. The per-identifier
version restricts this check to matching assertion occurrences.

{docstring Imperative.Trace.AssertionsValidFromP}

{docstring Imperative.Trace.AssertionsValidFrom}

{docstring Imperative.Trace.AssertionsValid}

{docstring Imperative.Trace.AssertionValidFrom}

{docstring Imperative.Trace.AssertionValid}

Assertion satisfiability existentially selects one matching occurrence and one
world satisfying both its captured condition and all assumptions preceding that
occurrence.

{docstring Imperative.Trace.AssertionSatisfiableFrom}

{docstring Imperative.Trace.AssertionSatisfiable}

Cover satisfiability is existential rather than universal. For one `CoverId`, a
single trace satisfies the property only if it contains a matching cover
occurrence whose condition is satisfiable with the assumptions preceding that
occurrence. A language-level analysis can account for nondeterministic execution
by existentially selecting a reachable trace and then applying this predicate.

{docstring Imperative.Trace.CoverSatisfiableFrom}

{docstring Imperative.Trace.CoverSatisfiable}

The metatheory includes monotonicity results for changing accumulated
assumptions.

{docstring Imperative.Trace.AssertionValidFrom.mono_assumptions}

{docstring Imperative.Trace.CoverSatisfiableFrom.mono_assumptions}

## Hoare Logic

A partial-correctness Hoare triple `Strata.Logic.Hoare.TripleWith`
([`Logic/HoareTemplate.lean`](https://github.com/strata-org/Strata/blob/main/Strata/DL/Imperative/Logic/HoareTemplate.lean)),
states that every finite execution of `s` from an initial environment satisfying `Pre`,
finished or not, emits an assertion-valid trace under its supplied condition interpreter,
and that every run reaching a terminal or exiting (like `break` in C/Java) configuration
along a `Trace.Reachable` trace ends in an environment satisfying `Post`. So
`{True} assert false; while (true) {} {Post}` holds for no `Post`, although the program
never finishes. With the trivial postcondition, the triple is
`AllAssertsValidOnTracesWhen` over the admitted entries.

{docstring Strata.Logic.Hoare.TripleWith}

{docstring Strata.Logic.Hoare.TripleWith.true_iff_allAssertsValidOnTracesWhen}

For Imperative's structured statements, since Imperative doesn't fix command type
and wellformedness of the statement, the structural rules (`consequence`, `seq_append`,
`block`, `ite`, `while_rule`, ...) in `Imperative.Logic.Hoare` carry its
well-formedness side conditions as additional assumptions.

The Hoare rules of Strata Core ([`Core/Logic/Hoare.lean`](https://github.com/strata-org/Strata/blob/main/Strata/Languages/Core/Logic/Hoare.lean))
instantiate the Imperative template over its block language `EventLang.coreBlock`
with its own wellformedness conditions `Core.Logic.BlockInitEnvWF` and discharge
the side conditions. Core's expression evaluator is denotational:
`Core.Expression.eval` is `Lambda.LExpr.denoteEval`, which annotates each free
variable with the sort of its stored value, type checks the expression, and
interprets it with `Lambda.LExpr.denote` in the model that the runtime factory
carries (`Lambda.ModeledFactory`). Stores hold semantic values
(`Lambda.SemValue`), so a condition captured by an event is interpreted without
substitution: `Core.Logic.DenoteBasedInterp F` reads a condition captured under a
runtime factory over `F` as true when it evaluates to `true`. A Core triple
quantifies over its entry environments, and so over every model of `F`. In this
current denotation, Core `real` has
Lean domain `Rat`; these correctness statements are therefore about rational
semantics and do not claim adequacy with mathematical or SMT `Real`. Also, a
Core procedure can be translated into a Hoare triple.
[`Core/Logic/ContractToHoareTriple.lean`](https://github.com/strata-org/Strata/blob/main/Strata/Languages/Core/Logic/ContractToHoareTriple.lean),
`Procedure.contractTriple` reads a `spec { requires ...; ensures ...; }` as a triple
over the body — the `requires` clauses (including `free` ones, which the caller
guarantees) together with the typing of the inputs and outputs as precondition, and the
checked, non-`free` `ensures` clauses as
postcondition (`free` postconditions are assumed at call sites, not proved by the
body) — so that "this procedure meets its contract" is a single Hoare judgement.
For a polymorphic procedure, the judgement asks every instance of the procedure
(`Procedure.instantiateTypes`) to meet the instantiated contract, since a call may run
any of them; a monomorphic procedure has one instance, itself.
The precondition also assumes the axioms and `distinct` declarations that precede
the procedure, as the entry environments of `ProcedureAssertsValidOnTraces` do, and
a proved `Procedure.contractTriple` of a structured body gives that property
(`procedureAssertsValidOnTraces_of_contractTriple`): both validate the assertions of every
finite execution and the postconditions of every finished run. For a polymorphic procedure,
it does so through its instance at its own type parameters.
At a call, the axioms of a callee declared no later than the caller follow from the
caller's entry when they read no variable (`AxiomsBeforeProcedureDecl.callee`).
`StrataTest/Languages/Core/Tests/Logic/Hoare.lean` has examples of Hoare triples
derived from procedure contracts and their proofs,
`StrataTest/Languages/Core/Tests/Logic/HoareAxioms.lean` has contracts that rest on
an axiom or a `distinct` declaration, and
`StrataTest/Languages/Core/Tests/Logic/HoarePolymorphicProcedure.lean` proves, at every type,
the partial and total contracts of polymorphic procedures that call polymorphic and monomorphic
procedures and are called by monomorphic ones, of a polymorphic procedure with a CFG body, and of
one that calls a polymorphic function.

### Total Correctness

The partial triple owes no postcondition at a run that never finishes, so a program that
diverges or gets stuck, with valid assertions, meets every partial triple. Termination is
stated with the
must-termination predicate of `EventLang`: a configuration must terminate when it has
finished, or when it can step and every successor must terminate. It is inductive, so it
excludes infinite executions, and its progress premise excludes stuck ones.
`EventLang.Terminates s ρ₀` is must-termination of the configuration that starts `s` at
`ρ₀`, while `EventLang.TerminatesAt` above describes one finished run.

{docstring Strata.Logic.EventLang.MustTerminate}

An `assume` does not block a run: it emits its condition and the run continues, so a run
whose assumptions no single world satisfies is unreachable. Total correctness asks for
termination only of the executions an `assume` does not rule out, and for their assertions
to hold. Must-termination with valid assertions fixes a world of the condition
interpretation, follows only the steps whose `assume` events hold in it, and asks that the
assertions of every step it follows hold in it; `EventLang.TerminatesAndAssertsValid s ρ₀`
asks for it in every world. Its progress premise stays operational, so a configuration with
no step is still excluded.

{docstring Strata.Logic.EventLang.MustTerminateAndAssertsValid}

The total-correctness triple `Strata.Logic.HoareTotal.TripleWith`
([`Logic/HoareTotalTemplate.lean`](https://github.com/strata-org/Strata/blob/main/Strata/DL/Imperative/Logic/HoareTotalTemplate.lean))
asks for `TerminatesAndAssertsValid` from every admitted entry satisfying `Pre`, and for
`Post` at the end of every finished run whose trace is reachable. It amounts to the partial
triple together with `TerminatesAndAssertsValid`, since that condition gives the validity of
the assertions of every finite execution. Since only reachable runs owe `Post`, an `assume` may
feed the postcondition: `{True} havoc x; assume x > 0 {x > 0}` holds, and so does
`{True} assume false; while (true) {} {False}`, whose divergent run is
unreachable. The rules compose because the condition is per world: in a fixed world, the
prefix of a run whose assumptions hold there is reachable, so the intermediate assertion or
the loop invariant holds where the rest of the run starts. Because assertions are checked
step by step, a total triple validates the assertions of every finite execution, finished
or not, as the partial triple does. Checking them only on finished runs would let
`assume x > 0; assert false; assume x < 0; while (true) {}` meet any total triple: it has no
finished run, and it diverges only after an assumption that fails in every world reaching
the failing assertion.

{docstring Strata.Logic.HoareTotal.TripleWith}

{docstring Strata.Logic.HoareTotal.TripleWith.to_partial}

{docstring Strata.Logic.HoareTotal.TripleWith.of_partial_of_true}

{docstring Strata.Logic.HoareTotal.TripleWith.allAssertsValidOnTracesWhen}

The rules in `Imperative.Logic.HoareTotal` are the partial rules with a proof of
termination with valid assertions.
Rules that choose a branch also require that the condition evaluates to a Boolean, since a
run whose condition does not evaluate is stuck, and the loop rule takes a natural-number
measure that every iteration decreases. A loop's `decreases` clause can supply that measure,
read off the integer it evaluates to.

{docstring Imperative.Logic.HoareTotal.while_rule}

Strata Core instantiates it as `Core.Logic.HoareTotal.Triple`
([`Core/Logic/HoareTotal.lean`](https://github.com/strata-org/Strata/blob/main/Strata/Languages/Core/Logic/HoareTotal.lean)),
whose command rules are the partial ones together with the condition that the command can
execute (for an assignment, that the right-hand side evaluates to a value of the type of the
value the variable holds). `Procedure.contractTripleTotal` reads a procedure's contract under
total correctness, with the same precondition and postcondition as `Procedure.contractTriple`:
it is `contractTriple` together with termination with valid assertions of the body
(`Procedure.contractTripleTotal_iff`), for either body kind. `TripleUnstructured` has no proof
rules yet, so a procedure with a CFG body proves its total contract from its partial contract
and a direct proof of that termination.

The termination a Core total triple guarantees counts a call as one step: `call_sem` runs the
callee's body to completion inside a single command step, so a call steps as soon as some run
of the callee finishes. `Core.Logic.HoareTotal.Procedure.call_of_contract` is the partial call
rule together with the premises that make the call execute: the call's type arguments
instantiate the callee, and there are a callee entry store, a finished run of the body, and a
write-back. Both call rules state their premises of the instance the call runs. A finished run can come from the callee's
`contractTripleTotal` when no `assume` of its body can fail.
`StrataTest/Languages/Core/Tests/Logic/HoareTotal.lean` proves the total-correctness contracts
of two counting loops, the two examples above about `assume`, and that the program above
with a reachable failing assertion meets no total triple, and
`StrataTest/Languages/Core/Tests/Logic/HoareTotalCall.lean` applies `call_of_contract` to a
call of one of the loops.

{docstring Core.Logic.HoareTotal.Triple}

{docstring Core.Logic.Hoare.Procedure.contractTripleTotal}

### Separation Logic for a Heap Variable

`Core/Logic/SeparationUsingMapHeapLogic.lean`
([source](https://github.com/strata-org/Strata/blob/main/Strata/Languages/Core/Logic/SeparationUsingMapHeapLogic.lean))
reads a Core variable `h` of type `Map K V` as a heap, for a ground type `K` of addresses and a
ground type `V` of cell values one of which means "unallocated" (a `HeapKind`): `0` in a
`Map int int`, or `None()` in a `Map int (Option Cell)` for a datatype `Option`. An `AddrKind`
reads the addresses as the values of a Lean type, `Int` for `int` (`AddrKind.int`). Its cells
are what `select` reads off the map: a model of a factory need not interpret `select` as
applying a map, and only the axioms of `update` say how reads after a write behave. Heaps form
the partial commutative monoid `Strata.Util.Heap A` of partial maps from addresses of the Lean
type `A` to values: two heaps are disjoint when no address is allocated in both, and their
composition keeps the allocated cells of each. An
assertion speaks of an environment and of the heap fragment it owns, and `star P Q` splits
the owned fragment into disjoint parts owned by `P` and by `Q`.

A separation triple is a Core triple that holds under every frame, so the frame rule follows
from its definition. `Core.Logic.Separation` (`Strata/Languages/Core/Logic/Separation.lean`)
defines the assertions and the partial-correctness triple, over a parameter saying how an
environment holds its heap; `Core.Logic.SeparationTotal` (`SeparationTotal.lean`) the
total-correctness one, over the same assertions; and `SeparationUsingMapHeapLogic.lean` the
heap held in a map variable and its guarded commands.

{docstring Core.Logic.Separation.Triple}

{docstring Core.Logic.SeparationTotal.Triple}

{docstring Core.Logic.SeparationTotal.Triple.frame}

Core reads and writes of a map never fail, so a command that reaches a cell outside the
fragment it owns still runs, and may break a frame. A statement list that changes only the
cells of the fragment it owns, from any heap extending it, is a separation triple
(`SeparationTotal.Triple.of_local`). Guarded commands are such local actions: a load
`assert h[e] != u; x := h[e]` and a store `assert h[e] != u; h := h[e := v]`, where `u` is the
unallocated value, from a precondition that owns the cell `e`.

{docstring Core.Logic.SeparationTotal.Triple.of_local}

{docstring Core.Logic.SeparationTotal.Triple.store}

A contract states a separating conjunction with `Map.split(h, h1, h2, d)`, a polymorphic
function of `Core.Factory` whose axiom compares the three maps cell by cell, with `d` the value
of an unallocated cell: every cell is `d` in `h1` or in `h2`, and `h` holds the other one. With
`u` unallocated, `P ∗ Q` of the heap `h` is
`exists h1, h2 :: Map.split(h, h1, h2, u) && P(h1) && Q(h2)`. In every model it holds exactly
when the heap held at `h` splits into those held at `h1` and `h2`.

{docstring Core.Logic.Separation.mapSplit_opInterp}

`Map.sepConj(h, P, Q, u)` states `P ∗ Q` directly, for predicates `P` and `Q` on maps written
as `fun` terms: its axiom defines it as the existential above. Both functions are declared in
`Strata/Languages/Core/Logic/SeparationUsingMapHeap.lean`, read in any model in
`SeparationUsingMapHeapProps.lean`, and related to heap splits in
`SeparationUsingMapHeapLogic.lean`. The SMT encoder rejects functions with function-typed
parameters, so a program applying `Map.sepConj` is proved in Lean, not by a
solver.

{docstring Core.Logic.Separation.mapSepConj_opInterp}

`StrataTest/Languages/Core/Tests/Logic/SeparationTotal.lean` keeps a
`Map int (Option (Cell int string))`, for the prelude's datatypes `Cell` (an address or data)
and `Option`, and proves that a procedure
swapping two heap cells through calls to a `Load` and a `Store` procedure, whose contracts
require the cell to be allocated (`h[a] != None()`), terminates and leaves the rest of the heap
alone, by the frame rule: each call is a local action, proved with
`HoareTotal.Procedure.call_of_contract`. The swapping procedure's own contract states the
separating conjunctions with `Map.sepConj`, the rest of the heap named by an existential over
the entry heap `old(h)` and the final one, and the test proves that contract under total
correctness. A procedure's contract is read in the functions declared before it, the
constructors, testers and destructors of its datatypes included
(`Program.factoryBeforeProcedure`).

`StrataTest/Languages/Core/Tests/Logic/SeparationWithControlFlow.lean` sorts two cells of a
`Map int (Option (Cell int string))`: it reads them with calls to the prelude's `MapHeap.Load`
and, when their data are out of order (`cellLt`), swaps them with two calls to `MapHeap.Store`
inside an `if`; `SeparationTotal.Triple.ite` verifies both branches, and the frame rule keeps
every other cell.

{docstring Core.Logic.SeparationTotal.Triple.ite}

## Satisfiability and Validity of Assertions

To reason about assertion commands, Strata has two different notions of
properties: validity and satisfiability. Both quantify over traces produced by
an `EventLang`. Assertion validity is universal over all reachable finite
traces. Assertion satisfiability existentially selects a reachable trace and a
matching occurrence satisfiable under its preceding assumptions; cover
satisfiability follows the same existential trace pattern.

{docstring Imperative.Specification.AssertValidOnTracesWhen}

{docstring Imperative.Specification.AllAssertsValidOnTracesWhen}

{docstring Imperative.Specification.AssertSatisfiableOnTracesWhen}

{docstring Imperative.Specification.AssertSatisfiableOnTraces}

With the trivial postcondition, the event Hoare triple is `AllAssertsValidOnTracesWhen` over
the entries its precondition and gate admit
(`Strata.Logic.Hoare.TripleWith.true_iff_allAssertsValidOnTracesWhen`).

### Soundness and Completeness of Analysis

An analysis is defined by a relation between a program and an output, saying
which outputs are correct answers about the program. An analyzer is any function
producing outputs, and it implements the analysis when every output it produces
is correct:

{docstring Imperative.Analysis.MatchesAnalysis}

Soundness and completeness of a pass/fail analyzer are two such definitions:

{docstring Imperative.Analysis.Sound}

{docstring Imperative.Analysis.Complete}

Core's verifier is specified by {name Core.Specification.Analysis.CoreVerifierModel}`CoreVerifierModel`:

{docstring Core.Specification.Analysis.CoreVerifierModel}

What a pass claims is selected by the `VerificationMode`: in deductive mode,
that every entry procedure's assertions are valid; in bug-finding mode, that
they are satisfiable.

Fully proving the soundness of Core's verifier is an ongoing work.

## Correctness of Program Transformation

Transformations must not change what the verifier concludes. The definitions in
`Strata/Transform/Specification.lean` can relate different source and target
languages.

The analysis-specific
{name Imperative.Specification.Transform.AssertValidityPreservedWhen}`AssertValidityPreservedWhen`
predicate relates two `EventLang` values under one condition interpretation. It
states that, for source statements meeting a precondition, validity of each
target assertion on reachable traces implies the corresponding source validity,
so a verified output certifies the input.

The operational definitions are more general across analyses and support
horizontal and vertical composition. They are the primary specifications for
program transformations.

The `OverapproximatesTraces` family relates the chronological event lists
produced by source and target executions. The most general member carries
separate input/output environment relations, and may relate finite prefixes and
terminal or exiting runs by different trace relations; the others relate both by
one trace relation.

{docstring Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen}

{docstring Imperative.Specification.Transform.OverapproximatesTracesUptoWhen}

{docstring Imperative.Specification.Transform.OverapproximatesTracesWhen}

{docstring Imperative.Specification.Transform.OverapproximatesTraces}

Every law about the family is proved for the two-relation member and then
instantiated for the others, which relate prefixes and runs by one trace relation.
Weakening a relation preserves an overapproximation: the trace relations may be
coarsened
({name Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.mono_trace}`OverapproximatesTraces2UptoWhen.mono_trace`,
with its instance
{name Imperative.Specification.Transform.OverapproximatesTracesUptoWhen.mono_trace}`OverapproximatesTracesUptoWhen.mono_trace`), and so may the output
environment relation while the input environment relation is refined
({name Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.mono_env}`OverapproximatesTraces2UptoWhen.mono_env`).

{docstring Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.mono_trace}

{docstring Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.mono_env}

Validity of an assertion transports back from the target to the source through the
prefix trace relation, when it reflects that validity:
{name Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_assertValid}`overapproximatesTraces2UptoWhen_assertValid`
for one assertion
identifier and
{name Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_allAsserts}`overapproximatesTraces2UptoWhen_allAsserts`
for all
assertions, with the one-relation instances
{name Imperative.Specification.Transform.overapproximatesTracesUptoWhen_assertValid}`overapproximatesTracesUptoWhen_assertValid`,
{name Imperative.Specification.Transform.overapproximatesTraces_assertValid}`overapproximatesTraces_assertValid`
and
{name Imperative.Specification.Transform.overapproximatesTraces_allAsserts}`overapproximatesTraces_allAsserts`.
A transformation whose
target traces drop source events, such as loop elimination, cannot keep every assertion of a
source trace in one target trace; its prefix relation can still keep the last assertion of a
prefix
(`Trace.ReflectsLastAssertion`), which suffices through
{name Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_assertValid_of_reflectsLastAssertion}`overapproximatesTraces2UptoWhen_assertValid_of_reflectsLastAssertion`,
and, for a verifier run after the transformation, through
{name Imperative.Specification.Analysis.ValidOnTracesVerifier.of_overapproximatesTraces2UptoWhen_of_reflectsLastAssertion}`ValidOnTracesVerifier.of_overapproximatesTraces2UptoWhen_of_reflectsLastAssertion`.

{docstring Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_assertValid}

{docstring Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_assertValid_of_reflectsLastAssertion}

{docstring Imperative.Specification.Analysis.ValidOnTracesVerifier.of_overapproximatesTraces2UptoWhen_of_reflectsLastAssertion}

Trace overapproximation connects back to the event logic through
{name Imperative.Specification.Transform.overapproximatesTraces_triple}`overapproximatesTraces_triple`
(in `SpecHoareConnection.lean`): with equality as the trace relation, if a Hoare
triple holds on the target `T(st)`, the same triple holds on the source `st`.
The terminal or exiting simulation supplies the identical event trace and final
environment required by the target triple. It is an instance of
{name Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_triple_general}`overapproximatesTraces2UptoWhen_triple_general`,
which reads only
the run clauses: the run trace relation must reflect the validity of every assertion of a
run and carry its reachability forward to a target run whose assertions are valid, and the
output environment relation must carry the postcondition back. Its one-relation instance is
{name Imperative.Specification.Transform.overapproximatesTracesUptoWhen_triple_general}`overapproximatesTracesUptoWhen_triple_general`.
Inserting the checks of loop invariants needs reachability only on such target runs: an
inserted assumption of an invariant holds only where the inserted assertion before it does
({name Core.InsertLoopInvAsserts.triple_of_blockRel}`Core.InsertLoopInvAsserts.triple_of_blockRel`).

{docstring Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_triple_general}

Strata proves that sequentially chaining multiple transformations is correct
(vertical composition). Trace overapproximations compose their trace relations
explicitly.
{name Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.rel_comp}`OverapproximatesTraces2UptoWhen.rel_comp`
produces the relational composition of every relation of the stages: the prefix and run
trace relations and the input and output environment relations. Its instance
{name Imperative.Specification.Transform.OverapproximatesTraces.rel_comp}`OverapproximatesTraces.rel_comp`
composes the trace relations of stages relating equal environments, while
{name Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.comp_trans_eq}`OverapproximatesTraces2UptoWhen.comp_trans_eq`
and its instance
{name Imperative.Specification.Transform.OverapproximatesTracesUptoWhen.comp_trans_eq}`OverapproximatesTracesUptoWhen.comp_trans_eq`
handle a shared start, accepting stage-specific trace relations and a
transitive output state relation.

{docstring Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.rel_comp}

{docstring Imperative.Specification.Transform.OverapproximatesTraces.rel_comp}

{docstring Imperative.Specification.Transform.OverapproximatesTraces2UptoWhen.comp_trans_eq}

{docstring Imperative.Specification.Transform.OverapproximatesTracesUptoWhen.comp_trans_eq}

Composition across a statement list (horizontal composition):
{name Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_stmts}`overapproximatesTraces2UptoWhen_stmts`
lifts a per-statement trace overapproximation to the whole block
(`fun ss => ss.mapM T`). It requires the trace relations to relate empty traces
and respect chronological append; since a prefix of a list is a completed run of its first
statements followed by a prefix of the next one, the prefix relation must extend on the left
by traces related by the run relation. Its instance
{name Imperative.Specification.Transform.overapproximatesTraces_stmts}`overapproximatesTraces_stmts`
needs one trace relation relating empty traces and respecting append. Like the Hoare rules
above, it carries
well-formedness side conditions: the lift needs an environment invariant that
holds at block entry, is preserved as each statement runs, and implies the
per-statement source well-formedness. When no such statement-independent
invariant exists, the block-level result has to be proved directly instead.

{docstring Imperative.Specification.Transform.overapproximatesTraces2UptoWhen_stmts}

{docstring Imperative.Specification.Transform.overapproximatesTraces_stmts}
