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

This document defines the semantics. Proving facts about Core programs, and about the
analyses and transformations that run on them, is described in
[Formal Reasoning about Strata Core](https://github.com/strata-org/Strata/blob/main/docs/verso/FormalReasoningDoc.lean).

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
in the program, unless the referred declaration is in the same block: a `rec`
function block, a datatype block, or a procedure block (`rec procedure … procedure …;`),
whose members may call each other in any order. A call to a procedure placed later outside
the caller's block is a type error.

A declaration is also *affected* only by earlier blocks: its obligations assume the function
definitions, axioms and `distinct` declarations of earlier blocks, and nothing placed after
it. A member of a procedure block is affected by the same declarations as a procedure placed
at the start of its block, so an axiom placed after the block holds for no member of the
block.
