# Program transformations

This directory holds Strata's program transformations (passes) and their correctness
proofs. Most passes rewrite Strata Core programs, and Core's verifier runs them as phases of a
pipeline (`Core.PipelinePhase`, in `Strata/Languages/Core/PipelinePhase.lean`). Each file's
header lists its key definitions and theorems.

A pass that introduces names (variables, labels, types) must make them fresh: distinct from
every name the program already uses, or it may capture one and change the program's meaning.
Each such pass names things under its own prefix in the `$__` namespace, which is reserved for
generated names, and the program records the prefixes of that namespace it may use
(`Program.usedIdentPrefixes`, collected by type checking). Before generating names, a pass that
already avoids the program's names checks its prefixes with `Transform.withClaimedPrefixes`.
When they are free, no name of the program starts with them, and the pass may number its names
without collecting the program's. When they conflict, the pass warns and must still generate
names the program does not use; the prefix only makes finding a fresh name faster, never
optional. Either way, the pass adds its prefixes to its output's record
(`Transform.recordIdentPrefixes`, which every pass that generates `$__` names uses), so that
the record keeps covering the program's names; `IdentPrefixCoverageTest` checks this after
every phase. A pass that still numbers names blindly carries a TODO saying where it must
generate them freshly. `docs/verso/TransformsDoc.lean` ("Reserved Prefixes and Fresh
Identifiers") describes this in more detail.

## Shared files

- `CoreTransform.lean` — `CoreTransformState`, the state every Core pass runs in, and the
  monad `CoreTransformM := ExceptT Err (StateM CoreTransformState)`. The state records the
  fresh-name generator (`genState`), the cached analyses such as the call graph
  (`cachedAnalyses`), the factory of functions a pass may use besides the program's own
  (`factory`), and per-pass counters for fresh prefixes. It also has the drivers that lift a
  statement-level rewrite to a whole program (`runStmtsRec`, `runProgram`, `runProgramUntil`).
  `CoreTransformProps.lean` holds their properties.
- `Specification.lean` — the trace-based correctness statements shared by passes: the
  `OverapproximatesTraces` family and `AssertValidityPreservedWhen`. `SpecificationProps.lean`
  holds their properties, such as the preservation of assertion validity.
- `SpecHoareConnection.lean` — transports a Hoare triple (`Strata.Logic.Hoare.TripleWith`)
  from the output of a pass back to its input along an `OverapproximatesTraces` statement.
  `CoreSpecHoareConnection.lean` specializes the transport to Core triples
  (`Core.Logic.Hoare.Triple`) for passes whose trace relation matches events one by one.
- `CoreSpecification.lean` / `CoreSpecificationProps.lean` — the Core instances of the
  shared statements.

The program-level statements used for whole pipelines (`PhaseOverapproximatesFrom`,
`PhaseReflectsLemmas`, `PhasePreservesDeductiveVerificationFrom`) are not here. They are in
`Strata/Languages/Core/Analysis/DeductiveVerification.lean`, with their properties in
`DeductiveVerificationProps.lean`.

## The files of a pass

A pass named `<Pass>` is laid out as follows.

1. **`<Pass>.lean`** holds the implementation, and it defines the pass's `PipelinePhase`, the
   form Core's pipeline runs, unless the phase's contract is proved (item 4) or the phase is
   kept in its own `<Pass>Phase.lean`, as `CallElimPhase.lean` does. Ideally the phase's
   `transform` is a program-level function of type
   `Core.Program → CoreTransformM (Bool × Core.Program)`, defined in the same file. The `Bool`
   says whether the program changed. Running in `CoreTransformM` is what keeps the fresh names
   a pass generates apart from those of other passes, and what keeps the cached analyses up to
   date. A pass should therefore draw fresh names from the state's generator rather than from a
   generator of its own, and it should update or drop the cached analyses it invalidates.
2. **`<Pass>Props.lean`** (optional) holds lemmas about the implementation that the proofs
   use: shape facts, well-formedness preservation, simulations of single statements, and so
   on.
3. **`<Pass>Correct.lean`** holds the top-level correctness statement, and
   **`<Pass>CoreCorrect.lean`** holds the statement over Core when `<Pass>Correct.lean` is
   stated for the generic Imperative dialect. For example, `LoopElimCorrect.lean` proves big-step
   simulations for any `PureExpr`, and `LoopElimCoreCorrect.lean` states the trace
   overapproximation and the Hoare-triple transport over `Core.Logic.EventLang.coreBlock`. A
   Core-level file may come with its own `<Pass>CoreProps.lean` for supporting lemmas. These
   files state only top-level results, so helper lemmas belong in a `*Props.lean` file.
4. **`<Pass>FactCorrect.lean`** proves the pass's phase contract, and holds only those
   statements: for every fact the phase claims and does not list in `unproved`, a `*_keeps`
   theorem for its `preserves` (`termCheck_keeps`: a fact that holds of the input holds of the
   output), and a `*_establishes` theorem for its `establishes`, of the shape
   `requires.holds p → (transform p).run s = .ok (b, p') → f.holds p'`. The lemmas about the
   implementation they rest on go in `<Pass>Props.lean`. A phase whose contract is proved
   cannot be defined in `<Pass>.lean`, which this file imports: a small **`<Pass>Phase.lean`**
   then assembles the `PipelinePhase` from the transform and those theorems, its
   `establishes_ok` and `preserves_ok` each applying one of them. A phase with
   `unproved := ProgramFactSet.all` needs neither file. `TerminationCheckPhase.lean` is an
   example. The proofs are fields of the phase, so a phase that drops a fact from `unproved`
   does not compile until the proof exists. Each fact left in `unproved` comes with a comment
   saying why it is not proved.
5. **A pass made of several files** goes in a subdirectory named after it, as `SSA/`,
   `Simplify/`, `WP/` and `Passive/` do. Each file there should cover one part of the pass, and
   its name should say which part.

## Correctness statements

A pass's top-level statement takes one of the following forms.

### `OverapproximatesTraces` and its variants (`Specification.lean`)

A statement about one statement list, usually a procedure body, and the list the pass turns
it into. `OverapproximatesTraces2UptoWhen Rtrace Rtrace_full Rin Rout` says that, from related
entries (`Rin`) admitted by the source's gate, every finite execution of the source has a
finite execution of the target with a trace related by `Rtrace`, and every finished run of the
source has a target run that finishes the same way, in an environment related by `Rout`, with
a trace related by `Rtrace_full`. `OverapproximatesTracesUptoWhen` uses one trace relation for
both, and `OverapproximatesTracesWhen` and `OverapproximatesTraces` fix the environment
relations to equality.

### `AssertValidityPreservedWhen` and the `assertValid` theorems (`Specification.lean`)

`AssertValidityPreservedWhen I L₁ L₂ T pre params₁ params₂` says that for each source `s`
admitted by the precondition `pre` that `T` turns into `s'`, an assertion valid on every trace
of `s'` (from entries admitted by `L₂.initEnvWF params₂ s'`) is valid on every trace of `s`
(from entries admitted by `L₁.initEnvWF params₁ s`). An `OverapproximatesTraces` statement whose
prefix relation reflects the validity of each assertion gives it
(`overapproximatesTraces2UptoWhen_assertValidityPreservedWhen`), and the results compose
(`assertValidityPreservedWhen_comp`). A Core pass states it as `assertValid`, with the pass's
gate as `pre` and the condition on the interpretation `I` as a hypothesis (for example
`Core.LoopElim.assertValid` and `deadDefElim_assertValid`).

### Hoare-triple transport (`triple`)

An `OverapproximatesTraces` statement with trace equality, or with a relation that matches
events one by one, carries a Hoare triple proved on the output back to the input
(`SpecHoareConnection.lean`, `CoreSpecHoareConnection.lean`), and so carries Core's
`Procedure.contractTriple`. A Core pass states its transport as `triple` in
`<Pass>CoreCorrect.lean`, for example `Core.LoopElim.triple`, and the
`StrataTest/Languages/Core/Tests/Logic/HoareAfter<Pass>.lean` tests use it to carry a contract
proved on the output back to the input.

### Per-procedure results over a program (`*_coreProgram`)

The statements above are about one statement list. A `*_coreProgram` theorem lifts them to the
program-level transform: when the pass turns `p` into `p'`, each structured procedure body `ss`
of `p` has a body `ss'` at the same declaration index of `p'`, and the overapproximation,
`assertValid` or `triple` statement holds between `ss` and `ss'` (for example
`Core.LoopElim.overapproximatesTraces_coreProgram`). The first two are stated for the
transformation sending only `ss` to `ss'` (`fun s => if s = ss then some ss' else none`;
`assertValidityPreservedWhen_single` builds the second). `validOnTracesVerifier_coreProgram` adds
that a verifier that is valid on traces and accepts `ss'` makes every assertion of `ss` valid.

### Passes that rest on callee contracts (call elimination)

Call elimination (`CallElim.lean`) replaces a call by its callee's contract: temporaries for the
arguments and the `old` values, for each precondition in order its assertion, when it is not free,
followed by its assumption, havocs of the call's results and assumptions of the postconditions. A
source run executes the callee's body instead, so the target over-approximates the source only when
every callee meets its contract. Its statements therefore take the callee's
`Procedure.contractTriple` as a premise, as the Hoare rule for calls (`Procedure.call_of_contract`)
does. The `free` clauses need no premise: a call's trace assumes every precondition, free ones
included, before the body, and every postcondition after it (`Calls.preconditionEvents`,
`Calls.postconditionEvents`), so the body runs where the contract's precondition holds, and the
target's assumptions of the free clauses are among the source's: like the call, the target assumes a
free precondition without asserting it. The callee's frame, which the Hoare rule takes as the gated
premise `bodyFrameFrom` (the frame from every entry the body's gate admits), follows from the
program being well formed: type checking
rejects a body that writes a variable other than its outputs and its locals
(`WF.WFProcedureProp.writesAllowed`), so it respects its frame from every entry its gate admits
(`Procedure.bodyFrameFrom_of_writesAllowed`). The output types, which the Hoare rule
takes as the premise `bodyOutputsTyped`, follow from the semantics: a run keeps every bound
variable at its type, and the callee's entry frame types the outputs
(`Procedure.outputAsPredicate_of_run`). The gate of the callee's body at the entry frames calls
build, over the callee's factory to which the proof restricts the call's runtime factory
(`Procedure.InitEnvWFHoldsAtEntry`), the entries `contractTriple` speaks of, follows from
the typing relation (`CallElim.initEnvWFHoldsAtEntry_of_wellTyped`): the frame binds exactly the
callee's formals and the `old` copies of its in-out formals, the names of the scopes the body is
typed in, so the body, instantiated at the call's ground type arguments, reads and writes only
bound variables and declares unbound ones at ground types. A structured body also has
annotations agreeing with the frame's values (`TypeSpec.StatementsWellTyped.entry_wf`) and
mentions only functions of the callee's factory
(`TypeSpec.ProgramWellTyped.procWellTyped_functions`, for a program typed from a context whose
functions are Core's built-ins); for a CFG body, the typing bounds the names of every block,
reachable or not (`TypeSpec.CFGWellTypedWith.vars_in_scope`). The statements ask that the gate's
parameters declare Core's built-ins and the functions of each callee's factory and reserve no
prefix of the callees' formals, `old` names and locals, and of the labels of structured callees
(`CallElim.CalleeNamesNotReserved`).

The trace relation is `Trace.ImpliesReachabilityAndAssertValidityPerWorld`
(`DL/Imperative/Logic/TraceRelations.lean`): in every world, the target's assumptions hold where the
source's assumptions and the target's assertions do (reachability), and the source's assertions hold
where the target's do (assertion validity). It relates a call's events (the assertion and assumption
of each precondition, its body's events, the assertion and assumption of each postcondition) to
those of its replacement (the assertion of each non-free precondition and the assumption of each
precondition, as the call's, and the assumption of each postcondition), it composes along runs, and
it gives the transport of validity and of Hoare triples.
A completed run of the target ends in an environment that extends the source's by the
temporaries (`Env.ExtendsWith isReserved`), as NondetElim's statements put it.
The proof has three layers:

- `Procedure.contractStep_of_contract` (`Languages/Core/Logic/HoareCall.lean`): a call to a
  callee that meets its contract is related to the call's contract semantics
  (`EvalCmdExtContractE`), at a runtime factory over any factory extending the callee's
  preceding factory (`Lambda.Factory.Extends`), so a caller may see more functions than its
  callees.
- `CallElimProps.lean`: the replacement commands replay a contract call
  (`contractCall_replay`, with `preconditionEvents_replay` for the preconditions), from a target
  store that agrees with the source's except at the
  temporaries (`StoreRel`); replacing calls by command lists in a statement list is simulated run
  by run (`callReplace_simulation`); and a successful run of `callElim'` replaces each call of a
  structured body in that way, with distinct temporaries (`callElim'_body_blockRel`). The same
  file has the typing of call sites and the target's gate, and the combination of these lemmas
  for one body, with the uniform typing of a typed body
  (`exists_uniformTyping_of_statementsWellTyped`) and of the stores along runs
  (`storeConforms_star`, in Core `StatementSemanticsProps`).
- `CallElimCorrect.lean`: `overapproximatesTraces_coreProgram` and `triple_coreProgram`, per
  structured procedure body of the executed pass. The source gate reserves `callElimPrefix`, the
  prefix of the temporaries, and the target keeps the base parameters. The gate gives that the
  body neither defines nor mentions a temporary. A temporary holding an `old` value must not be
  named like a formal of the callee: the pass avoids the program's variable names when `avoid`
  is set, and otherwise the statements ask that no formal of a callee have the prefix of the
  temporaries.

A call's arguments must have its callee's formal types for the replacement's `init`s to run and
for the callee's contract precondition to apply. The statements read this from Core's typing
relation: they ask the program to be well typed (`TypeSpec.ProgramWellTyped`, which
`Core.typeCheck_sound_output` gives the output of `Core.typeCheck`), the body's declarations and
call type arguments to be ground (`Statements.Ground`), and the entry store to bind the formals
of the procedure to values of their types and the `old` copies of its in-out formals to their
values, as `Procedure.contractPre` asks. The body is then typed in the scopes of its procedure
(`TypeSpec.StatementsWellTyped`), and has a typing `TyOf` giving each variable one type that the
entry store conforms to (`StoreConforms`), at whose types its `init`s declare their variables
(`Statements.InitsUniform`), with which its annotations agree, and which types each call at the
instances of its callee (`InstancesTyped`; `CallElim.exists_uniformTyping_of_statementsWellTyped`,
in `CallElimProps.lean`). Since `set`s and calls write back values of the type a variable holds,
every store a run reaches conforms to `TyOf` (`Core.storeConforms_star`). In a ground body
the call's type arguments determine the callee instance (`Statements.Ground.undetermined`).
The statements cover structured bodies; calls in CFG bodies are eliminated too, but are not covered
yet.

The replacement asserts the callee's preconditions and assumes its postconditions with the formals
replaced by the call's arguments and results, and each `old x` by a temporary holding `x` at the
call. A contract that read any other name would read it in the caller's store instead of the
callee's frame, so the statements ask the program to be well formed (`WF.WFProgramProp`), which
makes each callee well formed (`WF.WFProcedureProp`, which its instances keep): every free
variable of a precondition is a formal (`WF.WFPreProp.fvarsFormals`), and every free variable of
a postcondition is a formal or `old x` for an in-out formal `x`
(`WF.WFPostProp.fvarsFormalsOrOld`).

`CallElim.callElim'_of_callElimPipelinePhase` turns a successful run of `callElimPipelinePhase`
into the run of `callElim'` the statements take.

Limitations:

- Recursive procedures: the statements take the callees' `contractTriple` as premises, so for
  recursive procedures they do not chain into a proof of the program. That needs a contract
  triple indexed by call depth (induction on the nesting of calls).
- Polymorphic callers: the statements cover a caller body as written, with `Statements.Ground`.
  A polymorphic caller whose formals, locals or call type arguments mention its type parameter
  is covered only per instance, which needs a lemma that call elimination commutes with type
  instantiation.
- `WF.WFProgramProp` has no theorem deriving it from a successful type check
  (`Program.typeCheckWF` is commented out), so it is discharged by hand.
- Factories: `contractTriple` fixes the factory to `p.factoryBeforeProcedure` and quantifies
  over every model of it, so a state factory with further functions, and specifications over a
  class of models, are not covered.

### Procedure correctness from a verification statement (`ProcedureAssertsValidOnTraces`)

A pass that builds a statement to verify a procedure against its contract states that the
validity of that statement gives `ProcedureAssertsValidOnTraces`
(`Languages/Core/Analysis/ProcedureCorrectness.lean`): the procedure exists, every assertion its
body reaches is valid, and the non-free postconditions hold at the end of every run of the
body that finishes. `procBodyVerify_procedureCorrectOnTraces` (`ProcBodyVerifyCorrect.lean`)
is the example.

### The phase contract (`Languages/Core/PipelinePhase.lean`)

A statement about which program facts a phase delivers, not about its semantics: the
`establishes_ok` and `preserves_ok` fields of `PipelinePhase` prove that each fact the phase
claims and does not list in `unproved` holds of its output, given its `requires` on the input.
Pipeline validation relies on these claims to order phases. `<Pass>FactCorrect.lean` holds
the proofs.

### `PhaseOverapproximatesFrom` (`DeductiveVerification.lean`)

A statement about a whole `PipelinePhase`: whenever the phase turns `p` into `p'`, every entry
of `p` (a procedure entry, or the declarations entry that reads axioms, `distinct` declarations
and lemmas) has a corresponding entry of `p'` whose runs overapproximate its own up to
`ValidityReflected`. With `PhaseKeepsLemmaLabels` it preserves deductive verification
(`PhaseOverapproximatesFrom.preservesDeductiveVerification`), and a sequence of such phases
does too (`PhasesRun.preservesDeductiveVerification`).

### `PhaseReflectsLemmas` (`DeductiveVerification.lean`)

The statement for phases that rewrite the declarations entry: each lemma of `p` that is
asserted under the facts before it has a lemma of `p'` with the same name and metadata,
asserted under the facts before it, whose truth implies the original's (`DeclsReflect`). On
programs without procedures it gives `PhaseOverapproximatesFrom`
(`PhaseReflectsLemmas.overapproximates`). `MonomorphizeFunctionsCorrect.lean` is an example.
