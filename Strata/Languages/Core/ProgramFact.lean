/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.CallWFProps
public import Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.Preconditions
import Strata.Util.Tactics
import all Strata.DL.Imperative.Stmt
public import Strata.Pipeline.FactSet
public import Strata.Languages.Core.NameMangling
public import Strata.Languages.Core.ShadowingBinders
public import Strata.Languages.Core.OnlySmtStrings

/-! # Program facts

A `ProgramFact` is a property of a program that the pipeline framework
tracks: a phase may require it of its input, establish it on its output, or
preserve it through its body. Every fact here happens to be a property of the
program's form, decidable by inspecting it, but nothing in the framework asks
for that: a fact such as termination would be a proposition with no check.

This module carries the fact enum, what it means for a list of facts to be
*canonical*, and what each fact says about a program. It is split from
`ProgramFactSet` because that module's tactic reflects on `ProgramFact.all` and so
must import this one at `meta` level.

The predicates the facts are built from live with the constructs they inspect:
the command-independent statement shapes in `Imperative.Stmt`, the ones that
mention a Core command in `Core.Statement`, the lifts to a body, declaration
and program in `Core.Procedure` and `Core.Program`, and the redex check in
`Lambda.LExprWF`. -/

namespace Core

public section

/-- Property of a program tracked by the pipeline framework.
    Closed enum, kept in sync with `ProgramFact.holds` and `ProgramFact.check?`
    below and the list `ProgramFact.all`.

    **Constraint: nullary constructors only.** The framework's
    expression-to-value reduction (`reduceFactList` in
    `ProgramFactSet.lean`) matches on the head constant of a `ProgramFact`
    expression and looks it up in `ProgramFact.all`. A parameterised
    constructor `| boundedDepth (n : Nat)` would have the same head for
    every `n` but represent distinct facts; the reflection layer would
    conflate them. If parameterised facts are ever needed, the
    reflection layer must be redesigned. -/
inductive ProgramFact where
  /-- Every call is well-formed (`Program.callsWellFormed`): it names a declared
      procedure, its arguments match the procedure's signature in number and mode,
      and its result variables are distinct. Established by `typeCheck` and by
      `assertWellFormedCalls`. -/
  | wellFormedCalls
  /-- Every procedure body is `.structured _` (not `.cfg _`).
      Required by the phases that handle only structured bodies. -/
  | noCFGBodies
  /-- No procedure body contains a `call` command, in a statement or in a
      CFG block. Established by call elimination, which replaces each call
      by its callee's contract. -/
  | noCalls
  /-- No procedure body contains a `loop` statement. Established by loop
      elimination and required by symbolic evaluation, which rejects a `loop`
      through its error channel. -/
  | noLoops
  /-- No `loop` carries invariants. Established by
      `InsertLoopInvariantAsserts`, which materializes them as
      `assert`/`assume` statements and clears the clause, and required by
      `LoopElim`, which throws on a loop that still carries one. -/
  | noLoopInvariants
  /-- No `loop` carries a `decreases` measure. Established and required by
      the same two phases as `noLoopInvariants`, for the same reason: the
      measure's verification conditions have to be materialized before the
      loop is dissolved. -/
  | noLoopMeasures
  /-- Initializer names are globally unique within each procedure body. Required
      by loop-initializer hoisting and structured-to-CFG lowering, which move
      declarations across structured scopes. -/
  | uniqueInits
  /-- No loop body contains an initializer at any nesting depth. Established by
      loop-initializer hoisting and required by structured-to-CFG lowering. -/
  | loopBodyNoInits
  /-- Every variable is written exactly once: no `set` (and so no `havoc`,
      which is a `set` to a nondeterministic value) overwrites a variable.
      This is the assignment half of SSA only: shadowing an outer `init`
      satisfies it, so if the SMT conversion needs distinct names, that is a
      separate fact.

      This is what the final SMT conversion needs — an SMT formula has no
      notion of a variable changing value — and it is what symbolic
      evaluation delivers: its output carries no assignment at all, each one
      having been resolved into the obligation's expressions on the way. The
      phases before it neither hold it nor claim it: they insert `havoc`s.

      A phase that emits a `havoc` or a `set` cannot preserve this fact, which
      is why `CallElim` (it havocs a call's outputs) and `LoopElim` (it havocs
      the variables a loop writes) leave it unclaimed. -/
  | staticSingleAssignment
  /-- No expression is an `.app` of an `.abs`. Established by `BetaReduce`
      and needed by the SMT encoder, which rejects an application of an
      abstraction: front-end lowerings introduce such a redex whenever they
      name an intermediate value with a `let`-style binding.

      This is a property of the encoder as it stands, not of SMT. SMT-LIB has
      `let`, and `SMT.Term` could grow a binder for it; until then the redex
      has to be contracted before encoding, and this fact is what says so.

      A phase that instantiates a contract, a precondition or a measure by
      substituting a call's actual arguments for its formals cannot preserve
      this fact: a function-typed formal that is applied, given an abstraction
      as its actual, leaves an application of an abstraction behind. That rules
      it out for `CallElim`, `PrecondElim` and `TerminationCheck` even though
      first-order programs are unaffected, and partial-evaluation inlining
      rules it out for symbolic evaluation. -/
  | noBetaRedexes
  /-- No expression the back end reads contains an abstraction: none of
      `Program.liveExprs`, the expressions of procedures, axioms, lemmas and
      `distinct` declarations, and the bodies and axioms of the functions they reach.
      Established by `LambdaLift`, which replaces each abstraction by a function
      applied to what it captures. The SMT encoder needs it: it encodes a function
      type as an array sort and has no term for an abstraction. A lambda in a
      function no obligation reaches, such as an inline function's body once every
      use is inlined, is never encoded, so it does not count. A program with no
      abstraction anywhere satisfies it at once, so the fact is stated as that or the
      live set's condition: the check then needs the live set only for a program with a
      lambda somewhere. A pipeline that does
      not run `lambdaLift` should end with `lambdaLiftIfNeeded` and then
      `assertPhase .noLambdas`: asserting the fact alone accepts the program but marks
      nothing, so a possibly spurious model of an obligation that quantifies over a
      function type is reported as a counterexample. -/
  | noLambdas
  /-- No function the program declares carries a precondition, at top level or in a
      recursive block (`Program.noFuncPreconditions`). Established by `PrecondElim`, which
      turns each into an `assert` at the call sites and a well-formedness check on the
      contracts, and by `assertNoPrecondsFromFuncs`. Required by the back end, which does not
      encode a precondition.

      It reads only the functions the program declares. The built-in operations with a
      precondition, such as `int.safeDiv`, `int.safeMod`, the safe bitvector operations and
      sequence access, are the factory's, so the fact says nothing about them: a program that calls
      `int.safeDiv` and declares no function has it. Whether their preconditions were
      asserted is `precondObligationsEmitted`. -/
  | noPrecondsFromFuncs
  /-- In every procedure body, each call of a built-in operator that carries a
      precondition, such as `Sequence.select` or `Int.SafeDiv`, is preceded in its block
      by an `assert` of that precondition at the call's arguments
      (`Program.builtinPrecondsAsserted`). Established by `PrecondElim`, which inserts
      those assertions. Required by `SeqTotalize`, which rewrites each checked sequence
      operation to its total twin: run before the assertions exist, the rewrite would
      leave nothing for `PrecondElim` to check, and the bounds obligations would be lost.
      `noPrecondsFromFuncs` cannot stand in for it, since `assertNoPrecondsFromFuncs`
      also establishes that fact and checks only the functions the program declares.

      Like `typeAnnotated`, this fact exposes no executable check (`check?` is `none`),
      so it has no `assert` form and `PrecondElim` is its only source: the property
      stated covers procedure bodies, while `PrecondElim` also checks the calls in
      contracts, function bodies and lemmas through the well-formedness lemmas it
      emits, which no check here recognizes.

      It is a declared trust assumption: `PrecondElim`'s contract leaves it unproved, as it
      leaves every fact it claims, and only a test (`StrataTest/Transform/PrecondElim.lean`)
      runs `Program.builtinPrecondsAsserted` on its output. It stands in for an ordering
      requirement ("`PrecondElim` ran earlier") that phases are meant to state directly;
      once they can, that requirement replaces this fact. -/
  | precondObligationsEmitted
  /-- No `ite` or `loop` guard is nondeterministic. Established by `NondetElim`,
      which replaces such a guard with a fresh boolean it initializes, and by a
      loop also havocs at the end of the body. Required by symbolic evaluation,
      which rejects a nondeterministic guard outright. -/
  | noNondetGuards
  /-- Every procedure body contains only `assume`, `assert`, `cover` and `init`,
      nested under `ite *` to any depth. Established by symbolic evaluation.
      Required by the back end, whose obligation extraction handles only bodies
      of this shape. Also required by `UnrollBoundedQuantifiers`. -/
  | hasObligationForm
  /-- No procedure carries a `requires` or `ensures` clause, free or checked.
      Established by symbolic evaluation, which assumes a procedure's
      preconditions and asserts its postconditions in the obligations it emits,
      and emits a procedure with an empty contract. Required by the back end:
      obligation extraction reads only procedure bodies, so a surviving
      `ensures` would go unchecked and a surviving `requires` would be dropped
      from the path condition. -/
  | noProcedureContracts
  /-- No procedure carries type parameters. Established by
      `GenOpaqueTypeParams`, which replaces each type parameter of a procedure
      by a fresh opaque type and clears `header.typeArgs`. Required by the back end: SMT has no
      procedure-level polymorphism to encode. -/
  | noPolymorphicProcedures
  /-- No lemma carries type parameters. Established by `GenOpaqueTypeParams`, which replaces
      each type parameter of a lemma by a fresh opaque type and clears its `typeArgs`, as it does
      for procedures. Required by `MonomorphizeFunctions`, which specializes the polymorphic
      functions a lemma uses at the types the lemma names: under a type parameter of the lemma,
      that would be a copy at a type variable. -/
  | noPolymorphicLemmas
  /-- No function carries type parameters, wherever it is declared. Established
      by `MonomorphizeFunctions`, which replaces a polymorphic function by
      copies at the instantiations reached from the program. Required by the back
      end, since an SMT function symbol has one signature. -/
  | noPolymorphicFunctions
  /-- Every type annotation the back end reads is present: no operation, free
      variable or quantifier carries a `none` type. Established by `typeCheck`,
      which annotates the program, and required by the back end, whose SMT
      encoder rejects an unannotated operation, free variable or quantifier.

      Unlike every other fact this one exposes no executable check
      (`check?` is `none`), so it has no `assert` form: confirming that
      annotations are *present* would not establish that they are *correct*,
      and a sound check means binding the type-checking algorithm to the
      typing rules, which is future work. `typeCheck` is therefore its only
      source. -/
  | typeAnnotated
  /-- No procedure body contains an `init`: every variable a body reads is free in it.
      Established by symbolic evaluation, whose obligation procedures only assume, assert
      and cover. Required by `CommonSubexprElim`, which names each shared subexpression in an
      `init` it prepends to the body: a subexpression that reads a variable declared by an
      `init` of the body would be evaluated before that declaration, and the SMT encoding
      would declare the variable twice. The obligation program of the SSA phase declares
      its variables in place, so it does not have this fact. -/
  | noInits
  /-- Every procedure body is in tree form: it contains only `init`, `set`, `assume`,
      `assert` and `cover`, nested under `ite *` to any depth, and every `ite *` is the last
      statement of its list. Established by the WP phase, whose output (a guarded program)
      has this shape. Required by the SSA phase, which translates exactly these statements
      and needs no join after an `ite *`. -/
  | treeForm
  /-- Every `exit` in a structured procedure body targets an enclosing `block` of the body
      (`Imperative.Block.exitsCoveredByBlocks []`), so no body can end by exiting.
      Established by `typeCheck`, which rejects an `exit` whose label names no enclosing
      block. Required by the WP phase, which resolves each `exit` at the enclosing block it
      targets, and which checks this of each procedure body again (`Core.WP.checkLoopFree`),
      failing on an `exit` that targets no enclosing block. -/
  | exitsCovered
  /-- Every arm of every `ite` of every procedure body, at any depth, contains an `assert` or a
      `cover` (`Imperative.Block.armsHaveChecks`). Established by the WP phase, whose guarded
      program opens an `ite` only for a run of obligations or for a branch both of whose arms
      carry one. Required by the SSA phase, which drops an arm without obligations and inlines
      the other one: a run through the dropped arm would be replayed by running the other
      arm's definitions, which need not agree with it. -/
  | armsHaveObligations
  /-- No CFG body has a cycle reachable from its entry (`Program.noCFGCycles`).
      Established by CFG loop elimination, which cuts each loop at its header, and
      required by passive VC generation, which needs an acyclic CFG. Structured
      loops are a separate matter (`noLoops`). -/
  | noCFGCycles
  /-- No variable of a procedure and no function formal has the name of a function or
      constant of the program (`Program.varsNotFunctions`). The typing rules let a variable
      shadow a function, since the expressions tell a variable from a function, but obligation
      extraction and the SMT encoding put the two in one namespace, where such a variable would
      denote the function. Established by `separateVarNames`, which renames such variables
      apart, and which the verification back end runs last, before it extracts obligations.
      Functions registered only in the pipeline's factory are outside the program, so the fact
      does not cover them; the phase renames variables named like those too. -/
  | varsNotFunctions
  /-- Every string of the program is an SMT-LIB string (`Program.onlySmtStrings`): no type,
      constant or operator mentions the code-point, UTF-16, byte or 32-bit unit strings.
      `stringsToSmt` writes those strings as SMT-LIB strings but does not establish the fact: it
      keeps a declaration it cannot translate as it is. The back end does not require it, as it
      does not require `varsNotFunctions`: the SMT encoder refuses the other strings per
      obligation. -/
  | onlySmtStrings
  /-- Every annotated operator of a procedure or a function resolves
      (`Program.OpsResolved`): an occurrence `.op o (some ty)` in a procedure (its body and its
      contract) names a function of the factory before the procedure
      (`Program.factoryBeforeProcedure`), and one in a function's body, measure or axioms a
      function of `Core.Factory` extended with the declarations before the function and with its
      own declaration (its recursive block included); `ty` is an instance of that function's
      signature. No executable check (`check?` is `none`). Established by `typeCheck` when it is
      given no factory and no extra functions: it checks each declaration in the context of
      `Core.Factory` and the declarations before it (a function's recursive block included), and
      annotates each operator with an instance of its signature.

      The phases that preserve it are those that leave the program's functions as they are and put
      into procedures only operators that resolve there: `filterProcedures` (it removes procedures
      and lemmas), `cfgLoopElim`, `insertLoopInvariantAsserts` and `loopElim` (their own operators
      are Core's Boolean ones, at their signatures), `precondElim` (it inserts into a procedure the
      precondition, at the call's instance, of a function the procedure calls, so declared before
      it, and adds lemmas) and `genOpaqueTypeParams` (it writes an opaque type for a procedure's
      type parameter, which keeps each annotation an instance, and adds type declarations), and
      `deadDefElim`, which a test order runs before `stringsToSmt` (it only deletes `init`s).
      `callElim` and `inlineProcedures` do not: they copy a callee's contract or body into its
      caller, and the callee may use a function declared after the caller. Nor does `termCheck`,
      which adds the bodiless functions `D..adtRank` before a recursive block without checking that
      the program declares no function of that name. Nor does `monomorphizeFunctions`: its copies of
      `Core.Factory`'s polymorphic functions (`$__mono#Sequence.select#cpString`) go into the
      runtime factory, not into the program, so they are in no `Program.factoryBeforeProcedure`.
      Since `monomorphizeFunctions` runs before `stringsToSmt` (`Strata.Core.withStringsToSmt`
      puts it last), and a front
      end may give `typeCheck` extra functions, `stringsToSmt` does not require it. -/
  | opsResolved
  /-- Every function's body and axioms are closed (`Program.ClosedFunctionBodies`): every
      free-variable occurrence of a function's body is `(x, some ty)` for an input `(x, ty)` of
      the function, at that type, and every free variable of a function's axiom is annotated. No
      executable check (`check?` is `none`). Established by `typeCheck`, which checks a function's
      body in the context of its inputs only (a Core program declares no global variable) and
      annotates every free variable, with its input's type in a body. Required by `stringsToSmt`,
      which reads a function's body as a function of its inputs.

      The phases between `typeCheck` and `stringsToSmt` in the default orders preserve it by
      construction. Those that add functions: `termCheck` adds the `D..adtRank` functions, without a
      body or axioms, and only adds lemma names to the functions it checks; `monomorphizeFunctions`
      replaces a polymorphic function by copies, each the function under one type substitution
      applied to its inputs, its body and its axioms alike (`LFuncDefined.applyTypeSubst`), and
      renames operators, which are not free variables. `precondElim` clears the functions'
      preconditions and adds lemmas. `filterProcedures`, `cfgLoopElim`, `callElim`,
      `inlineProcedures`, `insertLoopInvariantAsserts`, `loopElim` and `genOpaqueTypeParams` change
      procedures and lemmas only, and add none but type declarations; so do `deadDefElim`,
      `equalitySimplification` and `foldAxioms`, which test orders run before `stringsToSmt`
      (they rewrite procedure bodies, lemmas and top-level axioms). The phases that check a fact
      change nothing.

      `stringsToSmt` runs last (`Strata.Core.withStringsToSmt`), so the phases after
      `monomorphizeFunctions` keep the fact too: `nondetElim`, `wp`, `ssa` and
      `contextualRewrite` prove it, since they leave function declarations as they are
      (`ProgramFact.holds_of_funcs_subset`); the others declare it, each with its reason
      beside its contract. -/
  | closedFunctionBodies
  /-- No function's signature, and no annotation in its body or axioms, has a type variable
      (`Program.GroundFunctionBodies`). No executable check (`check?` is `none`). Established by
      `monomorphizeFunctions`, as `noPolymorphicFunctions` is: it replaces each polymorphic
      function by its copies at ground instantiations, each the function under the substitution
      of those types for its type parameters, which are the only type variables `typeCheck` lets
      a function's signature and annotations mention (it refuses a function typed at a type
      variable it does not declare). Required by `stringsToSmt`, which writes the types of a
      function's body as its signature's. `deadDefElim`, `equalitySimplification` and
      `foldAxioms` preserve it, as they do not change functions.

      The later phases keep it as they keep `closedFunctionBodies` (above). -/
  | groundFunctionBodies
  /-- Every type the program writes applies each type constructor at its arity
      (`Program.TypesWellKinded`): there are arities `ar` that agree with those `typeCheck`
      registers (`Program.ArityRegisters`: Core's built-in types at theirs, `Core.KnownTypes`,
      which gives `arrow` and `Map` 2, `Sequence` 1 and the string types 0, each type the
      program declares at top level at its declared arity, and no name the program does not
      declare, at top level or in a body, `Program.typeNames`) under which every type of every
      declaration (`Decl.writtenTypes`) is `LMonoTy.WellKinded`. The written types are a
      function's signature and the annotations of its body, axioms, preconditions and measure; a
      procedure's signature, the types of its `init`s and of its calls' type arguments, and the
      annotations of its contract and body expressions (binders included); the annotations of
      axioms, lemmas and `distinct` declarations; a synonym's definition and a datatype's field
      types. A `havoc` writes no type. One `ar` serves the whole program, so every type is
      used at one arity throughout. No executable check
      (`check?` is `none`). `stringsToSmt` requires the weaker `typesWellKindedAtDeclared`,
      which this implies (`Program.TypesWellKindedAtDeclared.of`).

      Established by `typeCheck`, which resolves every type it reads against the types it
      registers, refusing a constructor applied at another arity or not declared, and builds
      every annotation it writes from those types. This is declared, not proved: the typing
      theorems record that the types `typeCheck` resolves are well kinded in the context of their
      declaration (`signatureWellKinded` of functions and procedures, the types of `init`s and of
      calls' type arguments, a datatype's `argsWellKinded`; `Lambda.ResolvedTyWF.wellKinded`), but
      none states `Program.TypesWellKinded` of the program `typeCheck` returns, with one `ar` for
      all its declarations and the annotations of its expressions included. A program that
      declares one name, in two bodies or two sibling blocks, as two local types at two arities is
      accepted by `typeCheck` and does not have the fact.

      Preserved by construction by the phases between `typeCheck` and `stringsToSmt` in the
      default orders (the default, `wp` and `symexec` orders, the `uwp`/`usp` order, and the order
      of a Python front end that splices `inlineProcedures` after `assertNoCFGBodies`), with the
      same `ar` unless said otherwise. Those that write
      types: `termCheck` adds the functions `D..adtRank : D a₁ … aₖ -> int`, for a datatype `D`
      declared with the `k` parameters `aᵢ`, with axioms over `D`'s constructors at their types,
      and applies them at instances of `D` it reads off annotations; `callElim` declares the
      temporaries of a call at the callee's parameter types under the call's type instance, and
      copies the callee's contract under the same instance (a well-kinded type with well-kinded
      types substituted for its type variables is well kinded); `insertLoopInvariantAsserts`
      declares a measure's snapshot at `int`; `monomorphizeFunctions` replaces a polymorphic
      function by copies under substitutions of types it reads off annotations, and renames
      operators; `precondElim` writes expressions the program has, at a call's type instance,
      into procedures and lemmas. `callElim` (for a type parameter a call does not fix),
      `genOpaqueTypeParams` (for each type parameter of a procedure or lemma, and each type
      variable left in a lemma) and `inlineProcedures` declare, at top level, types without
      parameters and write them in place of type variables: their names avoid every type name
      the program declares (`Program.typeNames`, the types bodies declare included), so no type
      the program writes mentions them, and `ar` extended with them at `0` agrees with the
      registrations of the output. The others write no type: `filterProcedures` removes
      procedures and lemmas, `cfgLoopElim` and `loopElim` add `havoc`s and the program's
      invariants as `assert`s and `assume`s, and `assertNoCFGBodies` changes nothing. Outside
      the registered orders, `betaReduce`, which a test runs after `callElim` in the `usp`
      order, only contracts lambda applications, whose annotations are among the redex's; and
      `deadDefElim`, `equalitySimplification` and `foldAxioms` write the program's terms and
      annotations, or a function body's at an instance an axiom's annotations give.

      The phases after `monomorphizeFunctions` do not claim it: `stringsToSmt`, which runs after
      them, requires the weaker `typesWellKindedAtDeclared`, which they declare. -/
  | typesWellKinded
  /-- Every type the program writes is well kinded at the arities of the built-in types and of
      the types the program declares at top level (`Program.TypesWellKindedAtDeclared`): there
      are arities `ar` that give Core's built-in types (`Core.KnownTypes`) and each type the
      program declares at top level their arities, under which every type of every declaration
      (`Decl.writtenTypes`) is `LMonoTy.WellKinded`. Any other name, a type a body declares, is
      at one arity throughout, since `ar` is one function, but need not be declared anywhere.
      It is `typesWellKinded` without that requirement (`Program.TypesWellKindedAtDeclared.of`),
      which is what `stringsToSmt`'s translation reads: the arities of `Map`, `Sequence`,
      `arrow` and the string types, and of the program's datatypes. No executable check
      (`check?` is `none`). Required by `stringsToSmt` in place of `typesWellKinded`.

      The weaker form exists because the VC generators (`wp`, `symbolicEval`, `symExec`,
      `passiveVC`) drop a procedure's local type declaration (`type T;`) while keeping its
      variables of type `T`: their output names a type it does not declare, so it no longer has
      `typesWellKinded`, but it keeps this fact, `T` being at the one arity the body used it at.
      Every phase from `typeCheck` to `monomorphizeFunctions` that keeps `typesWellKinded`
      declares this fact beside it; `stringsToSmt` runs last (`Strata.Core.withStringsToSmt`),
      and the phases after `monomorphizeFunctions` declare only this one, each with its reason
      beside its contract. -/
  | typesWellKindedAtDeclared
  /-- Every operator is a `Core.Factory` function, or a function a datatype of the program
      generates, at an instance of its signature, or is used at one type
      (`Program.OpsCoreOrMonotyped`): each annotated operator occurrence `.op o (some ty)` of the
      program (`Program.opOccurrences`: in a procedure's contract and body, a function's body,
      axioms, preconditions and measure, an axiom, a lemma and a `distinct` declaration) either
      resolves in `Core.Factory` extended with the constructors, testers, destructors and
      eliminators of the program's datatypes (`OpResolves p.datatypeFactory o ty`), or `o` names
      no function of that factory and every occurrence of `o` in the program carries `ty`. The
      datatype functions are included because
      `monomorphizeFunctions` leaves a polymorphic datatype polymorphic: `Option`'s `Some` is
      used at many instances. No executable check (`check?` is `none`). Required by
      `stringsToSmt`, which writes an operator at the translation of its annotation: an instance
      of a signature stays an instance of the translated signature, and an operator of one type
      gets one translated type (the program's functions, those a front end gives `typeCheck`,
      `moreFns`, and the copies `monomorphizeFunctions` made).

      Established by `monomorphizeFunctions`, declared, not proved: type checking gives each
      user function one declared type, and monomorphization gives each instance its own name, so
      after monomorphization every operator occurrence is an instance of a `Core.Factory`
      signature, or of the signature of a function a datatype generates, or its name occurs at
      one annotation. `stringsToSmt` runs last (`Strata.Core.withStringsToSmt`), so the phases
      after `monomorphizeFunctions` keep the fact too, each declaring it with its reason beside
      its contract. -/
  | opsCoreOrMonotyped
  /-- The operators that build a quantifier's triggers occur only in triggers
      (`Program.TriggerOpsInTriggers`): `Triggers.empty`, `Triggers.addGroup`,
      `TriggerGroup.empty` and `TriggerGroup.addTrigger` (`triggerOpNames`) occur in no expression
      of the program (`Decl.allExprs`) outside the trigger argument of a quantifier. No executable
      check (`check?` is `none`). Required by `stringsToSmt`: triggers denote nothing, so the phase
      need not relate a trigger to its translation, but `TriggerGroup.addTrigger : a ->
      TriggerGroup -> TriggerGroup` is polymorphic, and its instances at `cpString` and at
      `u8String`, which a model of the source may read differently, have one signature at
      `string` in the target. The phase also keeps every expression that breaks the fact as it
      is (`Core.StringsToSmt.trExpr`); the requirement stays until a soundness proof of the
      phase shows that it is unused.

      Established by `typeCheck`, declared, not proved: the only syntax that produces these
      operators is a quantifier's trigger, and no front end writes them elsewhere
      (`Program.triggerOpsInTriggersB` decides it, for measurements). Preserved,
      declared, by the phases between `typeCheck` and `stringsToSmt`, which runs last
      (`Strata.Core.withStringsToSmt`), none of which builds a trigger operator outside a
      trigger. -/
  | triggerOpsInTriggers
  /-- No procedure body, structured or a CFG, contains an `assert` (`Program.noAsserts`): each
      checked condition is a `check`, assumed by what follows it only through an `assume`.
      `desugarAsserts` establishes it by rewriting each `assert` into a `check` followed by an
      `assume` of its condition, and the later phases keep it, since none emits an `assert`.
      The VC generators require it: they are given a program in which every assumption is
      explicit, so a pipeline that runs one on a program an `assert` may reach is rejected. The
      VC generators do not keep it, and the back end, which reads their output, does not
      require it. -/
  | noAssertOnlyCheckAssume
  deriving DecidableEq, Repr

/-! ### Adding a fact

Add a fact when some code already refuses to work without the property it names:
a transform that rejects input of the wrong shape, or a consumer downstream of the
pipeline that cannot accept anything else. Every fact above comes from such a
place.

Adding a constructor is deliberately not a local edit: a phase's `preserves`
is usually an explicit `factSet![…]` literal, so a new fact is claimed by
nobody until each phase's contract is revisited. That is the point — a fact
silently inherited by every phase would assert something no one checked. The
exception is a phase that changes nothing, which preserves `ProgramFactSet.all`
by construction.

### The lowering's preconditions

`Strata.DL.Imperative.Stmt` states five preconditions of the
structured-to-unstructured lowering. They are represented by
`noLoopInvariants`, `noLoopMeasures`, `noNondetGuards`, `uniqueInits`, and
`loopBodyNoInits`; the latter two connect the lowering to the loop-init-hoist
phase that establishes the required declaration shape.
The `ProgramFact.*_of_program` lemmas in `ProgramFactProps` turn these facts
into the matching `Block` conditions on each structured procedure body. -/

/-! ### Shapes the correctness proofs of the pipeline's phases cover

Checks on a program that the correctness proofs of the phases assume of their input. -/

namespace Specification.Analysis

open Lambda

/-- Every datatype block of `p` is one datatype without recursive constructor arguments,
    in the shape `LDatatype.argsWF` checks: what the proofs about the functions generated
    for datatypes cover. -/
@[expose] def DatatypesProvable (p : Program) : Bool :=
  p.decls.all fun
    | .type (.data block) _ => block.length == 1 && Lambda.MutualDatatype.NoRecursive block &&
        block.all Lambda.LDatatype.argsWF
    | _ => Bool.true


mutual
/-- Is every character of every string literal in the constant `c`, including the strings
    inside map and sequence literals and datatype values, in SMT-LIB's string alphabet (see `StrLitsInAlphabet`)? -/
@[expose] def ConstStrsInAlphabet : LConst → Bool
  | .strConst .smt str => Strata.Str.StrOf.all (· ≤ 0x2FFFF) str
  -- A string of another carrier is no SMT-LIB string, so it is not in the alphabet.
  | .strConst _ _ => false
  | .mapConst _ _ d ⟨es⟩ => ConstStrsInAlphabet d && EntriesStrsInAlphabet es
  | .sequenceConst _ ⟨es⟩ => ElemsStrsInAlphabet es
  | .dataConst _ _ _ ⟨es⟩ => ElemsStrsInAlphabet es
  | .intConst _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => true
/-- `ConstStrsInAlphabet` holds of the key and the value of every entry of a map literal. -/
@[expose] def EntriesStrsInAlphabet : List (LConst × LConst) → Bool
  | [] => true
  | (k, v) :: r => ConstStrsInAlphabet k && ConstStrsInAlphabet v && EntriesStrsInAlphabet r
/-- `ConstStrsInAlphabet` holds of every element of a sequence literal. -/
@[expose] def ElemsStrsInAlphabet : List LConst → Bool
  | [] => true
  | e :: r => ConstStrsInAlphabet e && ElemsStrsInAlphabet r
end

/-- Is every character of every string literal of `e` in SMT-LIB's string alphabet, the
    code points 0 to 0x2FFFF? Lean characters go up to 0x10FFFF. The bound is the SMT
    encoder's `Strata.SMT.StringLit.maxCodePoint`, written out here so that the check
    reduces in proofs: `maxCodePoint` is not exposed outside its module. The strings
    inside map and sequence literals count (`ConstStrsInAlphabet`). Every `SmtStr` literal is
    in the alphabet by construction, so no Core expression fails the check today. -/
@[expose] def StrLitsInAlphabet : Expression.Expr → Bool
  | .const _ c => ConstStrsInAlphabet c
  | .app _ f a => StrLitsInAlphabet f && StrLitsInAlphabet a
  | .abs _ _ _ e => StrLitsInAlphabet e
  | .quant _ _ _ _ tr e => StrLitsInAlphabet tr && StrLitsInAlphabet e
  | .ite _ c t e => StrLitsInAlphabet c && StrLitsInAlphabet t && StrLitsInAlphabet e
  | .eq _ e1 e2 => StrLitsInAlphabet e1 && StrLitsInAlphabet e2
  | .op _ _ _ | .bvar _ _ | .read _ _ _ => true

end Specification.Analysis

namespace MonomorphizeFunctions

open Lambda

/-- The type variables of the annotated operators of `e` are among `vs`. -/
@[expose] def opAnnotsWithin (vs : List TyIdentifier) (e : Expression.Expr) : Bool :=
  e.opAnnots.all fun a => a.2.freeVars.all (· ∈ vs)

/-- The type variables in `f`'s expressions are among its type parameters. -/
@[expose] def fnAnnotsWithin (f : LFunc CoreLParams) : Bool :=
  f.toFunc.exprs.all (opAnnotsWithin f.typeArgs)

/-- **Every instantiation the pass can make is ground**, as a Boolean: the operators of `p`'s
    lemmas, axioms and `distinct` declarations are annotated with ground types, and the
    expressions of every function `p` declares, and of every function of the factory `F`,
    mention only that function's type parameters (none for a monomorphic one). The pass reads
    instantiations off these annotations, so each copy it makes is at ground types. -/
@[expose] def groundInstantiationsB (F : Lambda.Factory CoreLParams) (p : Program) : Bool :=
  (p.decls.all fun d =>
    match d with
    | .ax a _ => opAnnotsWithin [] a.e
    | .lemma l _ => opAnnotsWithin [] l.e
    | .distinct _ es _ => es.all (opAnnotsWithin [])
    | .func f _ => fnAnnotsWithin f.toLFunc
    | .recFuncBlock fs _ => fs.all fun f => fnAnnotsWithin f.toLFunc
    | _ => true) &&
  F.toArray.toList.all fnAnnotsWithin

/-- Every type parameter of `f` occurs in its signature. The pass reads a call's instantiation
    off the signature, so a parameter outside it would be left a type variable. -/
@[expose] def sigVarsB (f : LFunc CoreLParams) : Bool :=
  f.typeArgs.all fun ta => decide (ta ∈ (LMonoTy.mkArrow' f.output (f.inputs.map
      Prod.snd)).freeVars)

/-- **Every type parameter of a function occurs in its signature**, for every function `p`
    declares and every function of the factory `F`. -/
@[expose] def sigTypeArgsB (F : Lambda.Factory CoreLParams) (p : Program) : Bool :=
  (p.decls.all fun d =>
    match d with
    | .func f _ => sigVarsB f.toLFunc
    | .recFuncBlock fs _ => fs.all fun f => sigVarsB f.toLFunc
    | _ => true) &&
  F.toArray.toList.all sigVarsB

end MonomorphizeFunctions

/-! ### Operators, free variables and types of functions -/

/-- The factory a declaration at position `k` of `p` is checked in, before its own functions are
    added: `Core.Factory` extended with the declarations before it (`Decl.addToRuntimeFactory`). -/
@[expose] def Program.factoryBeforeDecl (p : Program) (k : Nat) : Lambda.Factory CoreLParams :=
  (p.decls.take k).foldl Decl.addToRuntimeFactory Core.Factory

/-- The operator `o`, at the annotation `ty`, resolves in `F`: it names a function of `F`, and
    `ty` is an instance of that function's signature. -/
@[expose] def OpResolves (F : Lambda.Factory CoreLParams) (o : String) (ty : Lambda.LMonoTy) :
    Prop :=
  ∃ f, F.get? o = some f ∧ ∃ S, ty = f.instTy S

/-- **Every annotated operator resolves** (`ProgramFact.opsResolved`): an operator of a
    procedure, in its body or its contract, in the factory before the procedure; one of a
    function's body, axioms, preconditions or measure (`LFunc.exprs`) in `Core.Factory` with the
    declarations before the function and its own declaration (its recursive block included). -/
@[expose] def Program.OpsResolved (p : Program) : Prop :=
  ∀ (k : Nat) (d : Decl), p.decls[k]? = some d →
    (∀ (q : Procedure) (md : Imperative.MetaData Expression), d = .proc q md →
      ∀ e ∈ Statements.allExprs d.statements ++ d.ownExprs, ∀ a ∈ e.opAnnots,
        OpResolves (p.factoryBeforeProcedure q.header.name.name) a.1.name a.2) ∧
    (∀ f ∈ d.funcs, ∀ e ∈ f.exprs, ∀ a ∈ e.opAnnots,
      OpResolves (d.addToRuntimeFactory (p.factoryBeforeDecl k)) a.1.name a.2)

/-- `f`'s body is closed and its axioms annotated: every free-variable occurrence of the body is
    `(x, some ty)` for an input `(x, ty)` of `f`, and every free variable of an axiom carries a
    type. -/
@[expose] def Function.BodyClosed (f : Function) : Prop :=
  (∀ e ∈ f.body.toList, ∀ (x : Expression.Ident) (ty? : Option Lambda.LMonoTy),
    (x, ty?) ∈ Lambda.LExpr.freeVars e → ∃ ty, ty? = some ty ∧ (x, ty) ∈ f.inputs.toList) ∧
  (∀ ax ∈ f.axioms, ∀ (x : Expression.Ident) (ty? : Option Lambda.LMonoTy),
    (x, ty?) ∈ Lambda.LExpr.freeVars ax → ty?.isSome)

/-- **Every function's body is closed** (`ProgramFact.closedFunctionBodies`). -/
@[expose] def Program.ClosedFunctionBodies (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.BodyClosed

/-- Every annotation of `e` (of an operator, a free variable, a lambda or a quantifier) has no
    type variable. -/
@[expose] def annotsGround : Expression.Expr → Bool
  | .const _ _ | .bvar _ _ => true
  | .op _ _ ty | .read _ _ ty => ty.all (·.freeVars.isEmpty)
  | .abs _ _ ty e => ty.all (·.freeVars.isEmpty) && annotsGround e
  | .quant _ _ _ ty tr e => ty.all (·.freeVars.isEmpty) && annotsGround tr && annotsGround e
  | .app _ f a => annotsGround f && annotsGround a
  | .ite _ c t e => annotsGround c && annotsGround t && annotsGround e
  | .eq _ a b => annotsGround a && annotsGround b

/-- `f`'s input and output types, and the annotations of its body and axioms, have no type
    variable. -/
@[expose] def Function.Ground (f : Function) : Prop :=
  (f.output :: f.inputs.toList.map Prod.snd).all (·.freeVars.isEmpty) = true ∧
    ∀ e ∈ f.body.toList ++ f.axioms, annotsGround e = true

/-- **Every function is ground** (`ProgramFact.groundFunctionBodies`). -/
@[expose] def Program.GroundFunctionBodies (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.Ground

/-! ### Kinds of the types a program writes -/

/-- The type constructors a type declaration declares, with their arities: an abstract type and
    a synonym with their number of parameters, each datatype of a block with its number of type
    parameters. -/
@[expose] def TypeDecl.arities : TypeDecl → List (String × Nat)
  | .con tc => [(tc.name, tc.params.length)]
  | .syn ts => [(ts.name, ts.typeArgs.length)]
  | .data block => block.map fun d => (d.name, d.typeArgs.length)

/-- The type constructors `p` declares at top level, with their arities. -/
@[expose] def Program.declaredTypeArities (p : Program) : List (String × Nat) :=
  p.decls.flatMap fun
    | .type t _ => t.arities
    | _ => []

/-- **The arities `ar` agree with those `typeCheck` registers**: Core's built-in types at their
    arities (`Core.KnownTypes`), every type `p` declares at top level at its declared arity, and
    no other name than a built-in type or a type `p` declares, at top level or in a body
    (`Program.typeNames`). -/
@[expose] def Program.ArityRegisters (p : Program) (ar : String → Option Nat) : Prop :=
  (∀ (n : String) (k : Nat), (Core.KnownTypes : Lambda.KnownTypes)[n]? = some k → ar n = some k) ∧
    (∀ q ∈ p.declaredTypeArities, ar q.1 = some q.2) ∧
    ∀ (n : String) (k : Nat), ar n = some k →
      (Core.KnownTypes : Lambda.KnownTypes)[n]? = some k ∨ n ∈ p.typeNames

/-- The types a function writes: its input and output types, and the annotations of its body,
    axioms, preconditions and measure (`Lambda.exprAnnotTys`). -/
@[expose] def Function.writtenTypes (f : Function) : List Lambda.LMonoTy :=
  f.output :: f.inputs.map Prod.snd ++ f.exprs.flatMap Lambda.exprAnnotTys

/-- The types a procedure writes: its input and output types, and the types of its contract and
    body (`procCollect`): the annotations of their expressions, the types of `init`s and the type
    arguments of calls. -/
@[expose] def Procedure.writtenTypes (q : Procedure) : List Lambda.LMonoTy :=
  q.header.inputs.map Prod.snd ++ q.header.outputs.map Prod.snd ++
    procCollect Lambda.exprAnnotTys ([·]) q

/-- The types a declaration writes. -/
@[expose] def Decl.writtenTypes : Decl → List Lambda.LMonoTy
  | .func f _ => f.writtenTypes
  | .recFuncBlock fs _ => fs.flatMap Function.writtenTypes
  | .proc q _ => q.writtenTypes
  | .ax a _ => Lambda.exprAnnotTys a.e
  | .lemma l _ => Lambda.exprAnnotTys l.e
  | .distinct _ es _ => es.flatMap Lambda.exprAnnotTys
  | .type (.syn ts) _ => [ts.type]
  | .type (.data block) _ => block.flatMap fun d => d.constrs.flatMap fun c => c.args.map Prod.snd
  | .type (.con _) _ => []

/-- **Every type the program writes is well kinded** (`ProgramFact.typesWellKinded`): under
    arities that agree with those `typeCheck` registers. -/
@[expose] def Program.TypesWellKinded (p : Program) : Prop :=
  ∃ ar, p.ArityRegisters ar ∧ ∀ d ∈ p.decls, ∀ ty ∈ d.writtenTypes, Lambda.LMonoTy.WellKinded ar ty

/-- **Every type the program writes is well kinded at the arities of the built-in and declared
    types** (`ProgramFact.typesWellKindedAtDeclared`): `Program.TypesWellKinded` without the
    requirement that every name the arities give be a built-in type or one the program
    declares. -/
@[expose] def Program.TypesWellKindedAtDeclared (p : Program) : Prop :=
  ∃ ar : String → Option Nat,
    (∀ (n : String) (k : Nat), (Core.KnownTypes : Lambda.KnownTypes)[n]? = some k → ar n = some k) ∧
    (∀ q ∈ p.declaredTypeArities, ar q.1 = some q.2) ∧
    ∀ d ∈ p.decls, ∀ ty ∈ d.writtenTypes, Lambda.LMonoTy.WellKinded ar ty

/-! ### Operators used at one type -/

/-- The annotated operator occurrences of an expression, by name. -/
@[expose] def opNameAnnots (e : Expression.Expr) : List (String × Lambda.LMonoTy) :=
  e.opAnnots.map fun a => (a.1.name, a.2)

/-- The annotated operator occurrences of a declaration, by name: those of a procedure's
    contract and body, structured or a control flow graph (`procCollect`), and those of the
    expressions any other declaration carries (`Decl.ownExprs`): a function's body, axioms,
    preconditions and measure, an axiom, a lemma and a `distinct` declaration. -/
@[expose] def Decl.opOccurrences : Decl → List (String × Lambda.LMonoTy)
  | .proc q _ => procCollect opNameAnnots (fun _ => []) q
  | d => d.ownExprs.flatMap opNameAnnots

/-- The annotated operator occurrences of `p`, by name (`Decl.opOccurrences`). -/
@[expose] def Program.opOccurrences (p : Program) : List (String × Lambda.LMonoTy) :=
  p.decls.flatMap Decl.opOccurrences

/-- `Core.Factory` extended with the functions the datatypes of `p` generate (their
    constructors, testers, destructors and eliminators, `Decl.addToRuntimeFactory`), at the
    signatures they have for every instance of the datatype's parameters. -/
@[expose] def Program.datatypeFactory (p : Program) : Lambda.Factory CoreLParams :=
  (p.decls.filter fun d => d matches .type (.data _) _).foldl Decl.addToRuntimeFactory
    Core.Factory

/-- **Every operator is an instance of a `Core.Factory` or datatype function, or is used at one
    type** (`ProgramFact.opsCoreOrMonotyped`): an operator occurrence of `p` at the annotation
    `ty` resolves at `ty` in `Core.Factory` extended with the functions `p`'s datatypes generate
    (`Program.datatypeFactory`), or its name is not one of that factory and every occurrence of
    its name in `p` is at `ty`. -/
@[expose] def Program.OpsCoreOrMonotyped (p : Program) : Prop :=
  ∀ (o : String) (ty : Lambda.LMonoTy), (o, ty) ∈ p.opOccurrences →
    OpResolves p.datatypeFactory o ty ∨
      (p.datatypeFactory.get? o = none ∧ ∀ ty', (o, ty') ∈ p.opOccurrences → ty' = ty)

/-- Whether the operator `o` at the annotation `ty` resolves in `F`, decided by one-way matching
    of the signature of `o`'s function against `ty` (`LMonoTy.matchSubst`). `true` implies
    `OpResolves F o ty` (`opResolves_of_opResolvesB`). -/
@[expose] def opResolvesB (F : Lambda.Factory CoreLParams) (o : String) (ty : Lambda.LMonoTy) :
    Bool :=
  match F.get? o with
  | some f =>
    (Lambda.LMonoTy.matchSubst (Lambda.LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd)) ty).isSome
  | none => false

/-- The operator occurrences of `p` that break `Program.OpsCoreOrMonotyped` as `opResolvesB`
    decides resolution: an occurrence that does not resolve in `Program.datatypeFactory` and
    whose name is one of that factory or occurs at another annotation. No violation implies the fact
    (`Program.opsCoreOrMonotyped_of_violations_nil`). No phase checks the fact; this is what a
    measurement of it counts. -/
@[expose] def Program.opsCoreOrMonotypedViolations (p : Program) :
    List (String × Lambda.LMonoTy) :=
  let occ := p.opOccurrences
  occ.filter fun (o, ty) =>
    !opResolvesB p.datatypeFactory o ty &&
      ((p.datatypeFactory.get? o).isSome || occ.any fun (o', ty') => o' == o && ty' != ty)

/-! ### Trigger operators only in triggers -/

/-- Every expression of a declaration: those of a procedure body's statements (a control flow
    graph's are its blocks' commands, `Body.statements`), the contract, a function's body, axioms,
    preconditions and measure, and a control flow graph's guards and block metadata
    (`Decl.ownExprs`). -/
@[expose] def Decl.allExprs (d : Decl) : List Expression.Expr :=
  Statements.allExprs d.statements ++ d.ownExprs

/-- The operators that build a quantifier's triggers. -/
@[expose] def triggerOpNames : List String :=
  ["Triggers.empty", "Triggers.addGroup", "TriggerGroup.empty", "TriggerGroup.addTrigger"]

/-- Whether an operator that builds triggers (`triggerOpNames`) occurs in `e` outside the trigger
    argument of a quantifier. -/
@[expose] def triggerOpOutside : Expression.Expr → Bool
  | .op _ o _ => triggerOpNames.contains o.name
  | .quant _ _ _ _ _ e => triggerOpOutside e
  | .abs _ _ _ e => triggerOpOutside e
  | .app _ f a | .eq _ f a => triggerOpOutside f || triggerOpOutside a
  | .ite _ c t e => triggerOpOutside c || triggerOpOutside t || triggerOpOutside e
  | .const .. | .bvar .. | .read .. => false

/-- **The operators that build triggers occur only in triggers**
    (`ProgramFact.triggerOpsInTriggers`). -/
@[expose] def Program.TriggerOpsInTriggers (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ e ∈ d.allExprs, triggerOpOutside e = false

/-- `Program.TriggerOpsInTriggers`, decided (`Program.triggerOpsInTriggers_iff`). No phase checks
    the fact; this is what a measurement of it counts. -/
@[expose] def Program.triggerOpsInTriggersB (p : Program) : Bool :=
  p.decls.all fun d => d.allExprs.all fun e => !triggerOpOutside e

/-- Short, human-readable name for each fact. Used in diagnostic
    messages produced by the pipeline-composition check and by
    `canon_fact_set`. -/
def ProgramFact.name : ProgramFact → String
  | .wellFormedCalls => "wellFormedCalls"
  | .noCFGBodies => "noCFGBodies"
  | .noCalls => "noCalls"
  | .noLoops => "noLoops"
  | .noLoopInvariants => "noLoopInvariants"
  | .noLoopMeasures => "noLoopMeasures"
  | .uniqueInits => "uniqueInits"
  | .loopBodyNoInits => "loopBodyNoInits"
  | .staticSingleAssignment => "staticSingleAssignment"
  | .noBetaRedexes => "noBetaRedexes"
  | .noLambdas => "noLambdas"
  | .noPrecondsFromFuncs => "noPrecondsFromFuncs"
  | .precondObligationsEmitted => "precondObligationsEmitted"
  | .noNondetGuards => "noNondetGuards"
  | .hasObligationForm => "hasObligationForm"
  | .noProcedureContracts => "noProcedureContracts"
  | .noPolymorphicProcedures => "noPolymorphicProcedures"
  | .noPolymorphicLemmas => "noPolymorphicLemmas"
  | .noPolymorphicFunctions => "noPolymorphicFunctions"
  | .typeAnnotated => "typeAnnotated"
  | .noInits => "noInits"
  | .treeForm => "treeForm"
  | .exitsCovered => "exitsCovered"
  | .armsHaveObligations => "armsHaveObligations"
  | .noCFGCycles => "noCFGCycles"
  | .varsNotFunctions => "varsNotFunctions"
  | .onlySmtStrings => "onlySmtStrings"
  | .opsResolved => "opsResolved"
  | .closedFunctionBodies => "closedFunctionBodies"
  | .groundFunctionBodies => "groundFunctionBodies"
  | .typesWellKinded => "typesWellKinded"
  | .typesWellKindedAtDeclared => "typesWellKindedAtDeclared"
  | .opsCoreOrMonotyped => "opsCoreOrMonotyped"
  | .triggerOpsInTriggers => "triggerOpsInTriggers"
  | .noAssertOnlyCheckAssume => "noAssertOnlyCheckAssume"

/-- All known facts, in the order that defines canonical form. Verified
    complete by `ProgramFact.all_complete` and duplicate-free by
    `ProgramFact.all_nodup`.

    Marked `@[expose]` so that `FactsCanonical` — and hence every fact
    set's proof obligation — reduces in importing modules, which is what
    lets `canon_facts` discharge it statically. -/
@[expose] def ProgramFact.all : List ProgramFact :=
  [.wellFormedCalls, .noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
   .noLoopMeasures, .uniqueInits, .loopBodyNoInits, .staticSingleAssignment,
   .noBetaRedexes, .noLambdas, .noPrecondsFromFuncs, .precondObligationsEmitted,
   .noNondetGuards, .hasObligationForm,
   .noProcedureContracts, .noPolymorphicProcedures, .noPolymorphicLemmas, .noPolymorphicFunctions,
   .typeAnnotated, .noInits, .treeForm, .exitsCovered, .armsHaveObligations,
   .noCFGCycles, .varsNotFunctions, .onlySmtStrings, .opsResolved, .closedFunctionBodies,
   .groundFunctionBodies, .typesWellKinded, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
   .triggerOpsInTriggers, .noAssertOnlyCheckAssume]

/-- `ProgramFact` is a fact vocabulary: a closed enumeration with names, which
    is all the language-neutral pipeline machinery needs of it. Completeness and
    duplicate-freeness are `by decide` over the constructors. -/
instance : Strata.Pipeline.FactVocabulary ProgramFact where
  decEq := inferInstance
  all := ProgramFact.all
  all_complete := by intro f; cases f <;> decide
  all_nodup := by decide
  name := ProgramFact.name

---------------------------------------------------------------------

/-! ## Meaning of a fact

A fact is a `Prop` on programs, because what a phase's contract will
eventually have to *prove* is that Prop. A fact *may* also have an executable
check, `check?`, which is what an asserting phase runs and what a test can
evaluate; `holds_iff_check` ties the two together where one exists.

A check is a convenience, not a requirement. A future fact — termination, for
instance — can be a `Prop` no function decides, and a phase can still require
it, establish it or preserve it; only an asserting phase is out of reach,
since there is nothing to run. Where a check does exist, the fact's `Prop` should still be written the way a
proof about it will want to read, with the check proved equal to it, rather
than the `Prop` being bent into the shape of a `Bool`. -/

/-- The first abstraction in `e`, outermost and leftmost first. It descends only into a
    subterm that has one (`Expression.hasAbsShared`, which visits each shared subterm once),
    so a shared term costs one walk of its graph per level, not a walk of its tree. -/
def firstAbs? (e : Expression.Expr) : Option Expression.Expr :=
  if !Expression.hasAbsShared e then none else
  match e with
  | .abs .. => some e
  | .app _ f a => firstAbs? f <|> firstAbs? a
  | .quant _ _ _ _ tr b => firstAbs? tr <|> firstAbs? b
  | .ite _ c t f => firstAbs? c <|> firstAbs? t <|> firstAbs? f
  | .eq _ a b => firstAbs? a <|> firstAbs? b
  | _ => none

/-- The first lambda the back end would read in `p`, if any: the reason `noLambdas` fails. -/
def Program.firstLiveLambda? (p : Program) : Option Expression.Expr :=
  p.liveExprs.findSome? firstAbs?

/-- A lambda, named by its binder, or `_` for an unnamed one: its body may mention
    variables bound outside it, which print only in context. -/
def Program.showLambda (e : Expression.Expr) : Std.Format :=
  let name (n : String) := if n.isEmpty then "_" else n
  match e with
  | .abs _ n (some ty) _ => f!"fun {name n} : {ty} => …"
  | .abs _ n none _ => f!"fun {name n} => …"
  | _ => f!"{e}"

/-- Why `p` does not satisfy `noLambdas`, or `none` when it does: the first lambda the
    back end would read, by its binder, and its source range when it has one. -/
def ProgramFact.noLambdasOffender (p : Program) : Option String :=
  p.firstLiveLambda?.map fun e =>
    let m := Lambda.LExpr.metadata e
    let at_ := match m.uri with
      | some uri => s!" at {Std.format uri}:{m.range.start.byteIdx}-{m.range.stop.byteIdx}"
      | none => ""
    s!"the lambda `{Program.showLambda e}`{at_}"

/-- The facts the requirements of `stringsToSmt` added. The lemmas that a fact survives dropping
    declarations (`ProgramFact.holds_of_decls_subset`) do not cover them: `typesWellKinded`,
    `opsResolved` and `opsCoreOrMonotyped` read the whole program, and no phase that only drops
    declarations claims the others. -/
@[expose] def ProgramFact.isStringsToSmtFact : ProgramFact → Bool
  | .onlySmtStrings | .opsResolved | .closedFunctionBodies | .groundFunctionBodies
  | .typesWellKinded | .typesWellKindedAtDeclared | .opsCoreOrMonotyped
  | .triggerOpsInTriggers => true
  | _ => false

/-- Does `f` read only the program's procedures? Every fact does but those that also read
    functions, axioms or other expressions. Each fact is listed, so a new one has to be
    classified here. -/
@[expose] def ProgramFact.readsOnlyProcedures : ProgramFact → Bool
  | .noBetaRedexes | .noLambdas | .noPrecondsFromFuncs | .noPolymorphicLemmas
  | .noPolymorphicFunctions
  | .typeAnnotated | .varsNotFunctions | .onlySmtStrings | .opsResolved
  | .closedFunctionBodies | .groundFunctionBodies | .typesWellKinded | .typesWellKindedAtDeclared
  | .opsCoreOrMonotyped | .triggerOpsInTriggers => false
  | .wellFormedCalls | .noCFGBodies | .noCalls | .noLoops | .noLoopInvariants | .noLoopMeasures
  | .uniqueInits | .loopBodyNoInits | .staticSingleAssignment | .noNondetGuards
  | .hasObligationForm | .noProcedureContracts | .noPolymorphicProcedures | .noInits
  | .treeForm | .exitsCovered | .armsHaveObligations | .noCFGCycles
  | .precondObligationsEmitted | .noAssertOnlyCheckAssume => true

/-! ### Built-in precondition obligations

What `precondObligationsEmitted` states: each call of a built-in operator with a
precondition, in a procedure body, comes after an `assert` of the precondition at its
arguments, the assertion `PrecondElim` inserts ahead of the statement.

A call that does not determine a callee's type parameter gets a fresh type variable named with
`Lambda.precondTyVarPrefix`, apart from the names of `PrecondElim`'s input with that prefix
(`Lambda.collectWFObligations`). The output does not tell those names apart from the ones the
pass generated, so the obligations are recomputed apart from the procedure's type parameters
(`tyParams`), the only type variables of a type-annotated body, and are compared up to a
one-to-one renaming of the other type variables with that prefix, the ones the pass generated
(`Expression.canonPrecondTyVars`), per expression. A type parameter of the procedure keeps its
name, so obligations over two different type parameters never compare equal.

The renaming is per expression, since the pass and this check pick the generated names against
different taken sets. That is sound because `PrecondElim` asserts every obligation it emits as
it is, so an assertion over one generated variable stands for the obligation over that variable,
and a generated variable is unconstrained. It assumes that no built-in's precondition quantifies
over a type parameter that no argument determines: then an assertion over one generated variable
would count for an obligation over another. -/

/-- The preconditions, at their arguments, of the calls of built-in operators in `e`, in a
    procedure with the type parameters `tyParams`, which the fresh type variables avoid. -/
@[expose] def Expression.builtinPrecondObligations (tyParams : List String)
    (e : Expression.Expr) : List Expression.Expr :=
  (Lambda.collectWFObligations Core.Factory e (Std.HashSet.ofList tyParams)).map (·.obligation)

/-- `e` with its type variables whose names start with `Lambda.precondTyVarPrefix`, other than
    the procedure's type parameters `tyParams`, renamed in order of first occurrence in its
    annotations (`Lambda.annotTyVars`) to that prefix followed by `#0`, `#1`, …, each made
    fresh against `tyParams` (`Strata.Name.freshName`). Every such type variable is renamed and
    no new name is a type parameter, so no new name clashes with a kept one. Two expressions have
    the same canonical form exactly when one is the other with these type variables renamed
    one-to-one. -/
@[expose] def Expression.canonPrecondTyVars (tyParams : List String) (e : Expression.Expr) :
    Expression.Expr :=
  let vs := (Lambda.annotTyVars e).foldl (init := [])
    fun vs v =>
      if v.startsWith Lambda.precondTyVarPrefix && !tyParams.contains v && !vs.contains v then
        vs ++ [v]
      else vs
  if vs.isEmpty then e else
  let kept := Std.HashSet.ofList tyParams
  let S := vs.zipIdx.foldl (init := Strata.Util.HMap.empty) fun S (v, i) =>
    S.insert v (.ftvar (Strata.Name.freshName kept s!"{Lambda.precondTyVarPrefix}#{i}"))
  Lambda.LExpr.replaceUserProvidedType e (Lambda.LMonoTy.subst [S])

/-- The canonical forms (`Expression.canonPrecondTyVars`) of the expressions asserted so far,
    kept by structural hash (`Lambda.LExpr.hashExpr`), so that looking one up costs a bucket, not
    a scan of every assertion before it. -/
structure AssertedExprs where
  /-- The canonical forms, by their structural hash. -/
  buckets : Std.HashMap UInt64 (List Expression.Expr) := {}

/-- `prior` with the canonical form of the asserted `e`, in a procedure with the type parameters
    `tyParams`. Each assertion is put in canonical form once, here. -/
@[expose] def AssertedExprs.add (tyParams : List String) (prior : AssertedExprs)
    (e : Expression.Expr) : AssertedExprs :=
  let c := Expression.canonPrecondTyVars tyParams e
  { buckets := prior.buckets.alter (Lambda.LExpr.hashExpr c) fun l => some (c :: l.getD []) }

/-- Is the canonical form `c` among `prior`? -/
@[expose] def AssertedExprs.contains (prior : AssertedExprs) (c : Expression.Expr) : Bool :=
  (prior.buckets.getD (Lambda.LExpr.hashExpr c) []).contains c

/-- Is the obligation `o` among `prior`, or an implication `p ==> q` whose conclusion is, up to a
    one-to-one renaming of the type variables `PrecondElim` generated? `prior` holds the
    canonical forms of the asserted expressions (`Expression.canonPrecondTyVars tyParams`). A
    call on the right of a `&&` or a `==>` gets its precondition under the left side
    (`Lambda.collectWFObligations`); an `assert` of the precondition itself discharges it. -/
@[expose] def Expression.obligationAmong (tyParams : List String) (prior : AssertedExprs) :
    Expression.Expr → Bool
  | o@(.app _ (.app _ (.op _ f _) _) q) =>
    prior.contains (Expression.canonPrecondTyVars tyParams o) ||
      (f.name == "Bool.Implies" && Expression.obligationAmong tyParams prior q)
  | o => prior.contains (Expression.canonPrecondTyVars tyParams o)

/-- Is the precondition of every built-in call in `es` among the asserted `prior`, in a procedure
    with the type parameters `tyParams`, up to a one-to-one renaming of the type variables
    `PrecondElim` generated? `prior` holds the canonical forms of the asserted expressions
    (`Expression.canonPrecondTyVars tyParams`), each computed once, when it is asserted. -/
@[expose] def Expression.precondsAmong (tyParams : List String) (prior : AssertedExprs)
    (es : List Expression.Expr) : Bool :=
  es.all fun e => (Expression.builtinPrecondObligations tyParams e).all
    (Expression.obligationAmong tyParams prior)

/-- The expressions of a command that `PrecondElim` checks the calls of. -/
@[expose] def Command.precondExprs : Command → List Expression.Expr
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) => [e]
  | .cmd (.init _ _ .nondet _) | .cmd (.set _ .nondet _) => []
  | .cmd (.event _ _ e _) => [e]
  | .call _ _ args _ => CallArg.getInputExprs args

/-- The expression a statement asserts, if it is an `assert` or a `check`. -/
@[expose] def Statement.assertedExprs : Statement → List Expression.Expr
  | .cmd (.cmd (.assert _ e _)) | .cmd (.cmd (.check _ e _)) => [e]
  | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.cover ..)) | .cmd (.cmd (.init ..))
  | .cmd (.cmd (.set ..)) | .cmd (.call ..) | .block .. | .ite .. | .loop .. | .exit .. => []

mutual
/-- Is the precondition of every built-in call in `s`, outside its nested blocks, among
    `prior`, and does the same hold within each nested block, which also sees `prior`? The
    procedure has the type parameters `tyParams`, and `prior` holds the canonical forms of the
    assertions before `s` (`Expression.canonPrecondTyVars`). -/
@[expose] def Statement.builtinPrecondsAsserted (tyParams : List String)
    (prior : AssertedExprs) : Statement → Bool
  | .cmd c => Expression.precondsAmong tyParams prior c.precondExprs
  | .block _ b _ => Statements.builtinPrecondsAsserted tyParams prior b
  | .ite c t e _ =>
    Expression.precondsAmong tyParams prior (match c with | .det g => [g] | .nondet => []) &&
      Statements.builtinPrecondsAsserted tyParams prior t &&
      Statements.builtinPrecondsAsserted tyParams prior e
  | .loop g m inv body _ =>
    Expression.precondsAmong tyParams prior
        ((match g with | .det g => [g] | .nondet => []) ++ m.toList ++ inv.map (·.2)) &&
      Statements.builtinPrecondsAsserted tyParams prior body
  | .exit .. => true
  termination_by s => s.sizeOf
  decreasing_by all_goals term_by_mem

/-- `Statement.builtinPrecondsAsserted` for each statement of `ss`, where a statement also
    sees the assertions before it in `ss`. -/
@[expose] def Statements.builtinPrecondsAsserted (tyParams : List String)
    (prior : AssertedExprs) : List Statement → Bool
  | [] => true
  | s :: rest =>
    Statement.builtinPrecondsAsserted tyParams prior s &&
      Statements.builtinPrecondsAsserted tyParams
        ((Statement.assertedExprs s).foldl (AssertedExprs.add tyParams) prior) rest
  termination_by ss => Imperative.Block.sizeOf ss
  decreasing_by all_goals term_by_mem
end

/-- `Statements.builtinPrecondsAsserted` for a CFG block: each command sees the assertions
    before it in the block, and the branch condition sees all of the block's. The procedure has
    the type parameters `tyParams`. -/
@[expose] def BasicBlock.builtinPrecondsAsserted (tyParams : List String)
    (b : Imperative.BasicBlock String Command Expression) : Bool :=
  let (ok, prior) := b.cmds.foldl (init := (true, ({} : AssertedExprs)))
    fun (ok, prior) c =>
      (ok && Expression.precondsAmong tyParams prior c.precondExprs,
       match c with
       | .cmd (.assert _ e _) | .cmd (.check _ e _) => prior.add tyParams e
       | .cmd (.assume ..) | .cmd (.cover ..) | .cmd (.init ..) | .cmd (.set ..)
       | .call .. => prior)
  ok && match b.transfer with
    | .condGoto e _ _ _ => Expression.precondsAmong tyParams prior [e]
    | .finish _ | .nondetGoto .. => true

/-- In every procedure body of `p`, structured or CFG, is each call of a built-in
    operator with a precondition preceded by an assertion of that precondition, up to the names
    of the type variables `PrecondElim` generated (see the section docstring)? -/
@[expose] def Program.builtinPrecondsAsserted (p : Program) : Bool :=
  p.decls.all fun d => match d with
    | .proc q _ => match q.body with
      | .structured ss _ => Statements.builtinPrecondsAsserted q.header.typeArgs {} ss
      | .cfg g _ => g.blocks.all fun (_, b) => BasicBlock.builtinPrecondsAsserted q.header.typeArgs b
      | .abstract => true
    | _ => true

/-- Executable check for a fact, for the facts that have one. `none` means
    the fact is still perfectly usable in a contract — it just cannot be
    asserted, since there is nothing to run. -/
@[expose] def ProgramFact.check? : ProgramFact → Option (Program → Bool)
  | .wellFormedCalls  => some fun p => (illFormedCalls p).isEmpty
  | .noCFGBodies      => some Program.allStructured
  | .noCalls          => some (Program.allStatements Statements.noCalls)
  | .noLoops          => some (Program.allStatements Imperative.Block.noLoops)
  | .noLoopInvariants => some (Program.allStatements Imperative.Block.loopHasNoInvariants)
  | .noLoopMeasures   =>
    some (Program.allStatements Imperative.Block.noMeasureLoops)
  | .uniqueInits      =>
    some (Program.allStatements fun ss =>
      (Imperative.Block.initVars (C := Command) ss).eraseDups ==
        Imperative.Block.initVars (C := Command) ss)
  | .loopBodyNoInits  =>
    some (Program.allStatements Imperative.Block.loopBodyNoInits)
  | .staticSingleAssignment =>
    some (Program.allStatements Statements.staticSingleAssignment)
  | .noBetaRedexes    => some (Program.allExprs Lambda.LExpr.noBetaRedex)
  | .noLambdas        => some fun p =>
    p.allExprs (fun e => !Expression.hasAbsShared e) ||
      p.liveExprs.all fun e => !Expression.hasAbsShared e
  | .noPrecondsFromFuncs => some Program.noFuncPreconditions
  | .precondObligationsEmitted => none
  | .noNondetGuards => some (Program.allStatements Imperative.Block.noNondetGuards)
  | .hasObligationForm => some (Program.allStatements Statements.hasObligationForm)
  | .noProcedureContracts => some Program.noProcedureContracts
  | .noPolymorphicProcedures => some Program.noPolymorphicProcedures
  | .noPolymorphicLemmas => some Program.noPolymorphicLemmas
  | .noPolymorphicFunctions => some Program.noPolymorphicFunctions
  | .typeAnnotated => none
  | .noInits => some (Program.allStatements Statements.noInits)
  | .treeForm => some (Program.allStatements Statements.treeForm)
  | .exitsCovered => some (Program.allStatements (Imperative.Block.checkExitsCoveredByBlocks []))
  | .armsHaveObligations => some (Program.allStatements Imperative.Block.armsHaveChecks)
  | .noCFGCycles => some Program.noCFGCycles
  | .varsNotFunctions => some Program.varsNotFunctions
  | .onlySmtStrings => some Program.onlySmtStrings
  | .opsResolved => none
  | .closedFunctionBodies => none
  | .groundFunctionBodies => none
  | .typesWellKinded => none
  | .typesWellKindedAtDeclared => none
  | .opsCoreOrMonotyped => none
  | .triggerOpsInTriggers => none
  | .noAssertOnlyCheckAssume => some (Program.allStatements Imperative.Block.noAsserts)

/-- What a fact asserts about a program: the `Prop` that a phase claiming
    the fact will have to prove of its output. -/
@[expose] def ProgramFact.holds : ProgramFact → Program → Prop
  | .wellFormedCalls  => Program.callsWellFormed
  | .noCFGBodies      => fun p => Program.allStructured p = true
  | .noCalls          => fun p => Program.allStatements Statements.noCalls p = true
  | .noLoops          => fun p => Program.allStatements Imperative.Block.noLoops p = true
  | .noLoopInvariants =>
    fun p => Program.allStatements Imperative.Block.loopHasNoInvariants p = true
  | .noLoopMeasures   =>
    fun p => Program.allStatements Imperative.Block.noMeasureLoops p = true
  | .uniqueInits      =>
    fun p => Program.allStatements (fun ss =>
      (Imperative.Block.initVars (C := Command) ss).eraseDups ==
        Imperative.Block.initVars (C := Command) ss) p = true
  | .loopBodyNoInits  =>
    fun p => Program.allStatements Imperative.Block.loopBodyNoInits p = true
  | .staticSingleAssignment =>
    fun p => Program.allStatements Statements.staticSingleAssignment p = true
  | .noBetaRedexes    => fun p => Program.allExprs Lambda.LExpr.noBetaRedex p = true
  | .noLambdas        => fun p =>
    (p.allExprs (fun e => !Expression.hasAbsShared e) ||
      p.liveExprs.all fun e => !Expression.hasAbsShared e) = true
  | .noPrecondsFromFuncs => fun p => Program.noFuncPreconditions p = true
  | .precondObligationsEmitted => fun p => Program.builtinPrecondsAsserted p = true
  | .noNondetGuards =>
    fun p => Program.allStatements Imperative.Block.noNondetGuards p = true
  | .hasObligationForm =>
    fun p => Program.allStatements Statements.hasObligationForm p = true
  | .noProcedureContracts => fun p => Program.noProcedureContracts p = true
  | .noPolymorphicProcedures => fun p => Program.noPolymorphicProcedures p = true
  | .noPolymorphicLemmas => fun p => Program.noPolymorphicLemmas p = true
  | .noPolymorphicFunctions => fun p => Program.noPolymorphicFunctions p = true
  | .typeAnnotated => fun p => Program.allExprs Lambda.LExpr.fullyAnnotated p = true
  | .noInits => fun p => Program.allStatements Statements.noInits p = true
  | .treeForm => fun p => Program.allStatements Statements.treeForm p = true
  | .exitsCovered =>
    fun p => Program.allStatements (Imperative.Block.checkExitsCoveredByBlocks []) p = true
  | .armsHaveObligations =>
    fun p => Program.allStatements Imperative.Block.armsHaveChecks p = true
  | .noCFGCycles => fun p => Program.noCFGCycles p = true
  | .varsNotFunctions => fun p => Program.varsNotFunctions p = true
  | .onlySmtStrings => fun p => Program.onlySmtStrings p = true
  | .opsResolved => Program.OpsResolved
  | .closedFunctionBodies => Program.ClosedFunctionBodies
  | .groundFunctionBodies => Program.GroundFunctionBodies
  | .typesWellKinded => Program.TypesWellKinded
  | .typesWellKindedAtDeclared => Program.TypesWellKindedAtDeclared
  | .opsCoreOrMonotyped => Program.OpsCoreOrMonotyped
  | .triggerOpsInTriggers => Program.TriggerOpsInTriggers
  | .noAssertOnlyCheckAssume =>
    fun p => Program.allStatements Imperative.Block.noAsserts p = true

end -- public section

end Core
