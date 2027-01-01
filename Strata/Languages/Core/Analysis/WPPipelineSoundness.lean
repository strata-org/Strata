/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.DeductiveVerificationProps
public import Strata.Languages.Core.Verifier
public import Strata.DL.Imperative.Counterexample.Valuation
public import Strata.Transform.CallElim
public import Strata.Transform.CallElimPhase
public import Strata.Languages.Core.FactoryEvalSoundWF
public import Strata.Languages.Core.ObligationExtraction
public import Strata.Transform.ContextualRewriteCorrect
public import Strata.Transform.Simplify.Precondition
public import Strata.Languages.Core.Logic.ContractToHoareTriple
public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
public import Strata.Languages.Core.ObligationExtractionTyping
public import Strata.Transform.TerminationCheckPhase
public import Strata.Transform.PrecondElim
public import Strata.Transform.SeqTotalize
public import Strata.Transform.InsertLoopInvariantAsserts
public import Strata.Transform.LoopElim
public import Strata.Transform.MonomorphizeFunctions
public import Strata.Transform.GenOpaqueTypeParamsPreconditions
public import Strata.Transform.NondetElim
public import Strata.Transform.LambdaLift
public import Strata.Transform.ContextualRewrite
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Transform.CoreSpecification
public import Strata.DL.Lambda.AdtRankAxioms
import all Strata.Languages.Core.Verifier
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
public import Strata.DL.Lambda.TypeFactoryElimProps
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
import Strata.DL.Lambda.TypeFactorySubstOpaqueProps
public import Strata.Transform.MonomorphizeFunctionsProps
public import Strata.Languages.SMT.RegexMatchLang

/-! # Soundness of the default `--vcgen wp` pipeline: the statements

The statements whose proofs make the default `--vcgen wp` pipeline sound, from the program type
checking produces down to the verification conditions obligation extraction reads from the
pipeline's last program, which are Lambda formulas. The top-level statement says that when every
such verification condition is valid, the type-checked program meets its specification. How the
conditions are decided (their SMT encoding and the solver) is outside it. Each statement is a
definition of a `Prop` named `…Obligation`; none is proved here.

## Specifications

The top-level statement concludes that the type-checked program meets its specification
(`EntrySpecHolds`), in models with standard maps (`StandardModel`): each procedure
to be verified meets its contract (`contractTripleOverStd`: from every entry with a standard model
meeting its preconditions, the assertions of its body hold on every finite run, and
every terminating, reachable run ends in its postconditions), and the lemmas of the declarations
entry hold. Both are read over Core's built-ins, the caller's functions (`F₀`) and the program's
declarations: a procedure over those before it, the lemmas over all of them. Over Core's
built-ins alone, the contract from every entry in every model gives mainline's
`Procedure.contractTriple` (`Procedure.contractTripleOver_coreFactory`), whose entries bind only
the procedure's entry scope: its formals and the `old` copies of its in-out formals.
`contractTripleOverStd` and mainline's `contractTriple` are incomparable: the first asks the
triple from more entries, whatever names they bind, but only in standard models; the second asks
it in every model, but only from entries that bind only the entry scope. Both give the
standard-model triple from the entries that bind only the entry scope:
`contractTripleOverStd_coreFactory` derives it from `contractTriple`, and
`Procedure.contractTripleOverWhen_mono` from `contractTripleOverStd`. Each phase reads its input
over the factory of the state it
starts in and its output over that of the state it ends in; `monomorphizeFunctions` adds
specialized copies of functions to the state's factory, and relating each copy back to its
original is part of its obligation. Up to `wp`, a procedure's
specification is its contract; `wp` moves each postcondition into the body as an assertion, so
after it a procedure has no contract and its specification is the validity of its body's
assertions.

Each phase carries specifications back from its output to its input along a *route*
(`EntryRoute`): for each entry name of its input (`EntryName`), the names of the output's entries
that together give its specification, or `unchecked`, for a procedure a filter drops
(`RoutesSpecs`, `PhaseRoutesSpecsFrom`). It also says which lemmas it keeps on the declarations
entry: the filters do not keep the lemmas they drop. Most phases route each entry to the entry
with its name (`idRoute`); `declObligations` routes the declarations entry to itself and to each
lemma's obligation procedure. The obligations of the phases of a run, each with its own pre- and
postcondition (`PhaseSpec`), compose along it when each postcondition gives the next
precondition (`PhaseSpecsLinked`, `PhasesRunRouted`, `RoutedSpecsComposeObligation`); the
assembly composes the pipeline's phases this way.

## Runs and models

The verifier runs the phases as `runTransformsRecording` does (`PhasesRunRecording`): each phase
starts from the state the previous one ended in, with `identPrefixesTrusted` set to whether the
previous phase keeps the record of the claimed name prefixes and either the state trusted it or
it covers the previous output's internal names. The verifier runs type checking first, from the
start state, and the other phases from the state type checking ended in, with the record not
trusted and the type-checked program as the current one. The invariant asks that a state
trusting the record has a program whose record covers its internal names
(`Base.prefixesCovered`); no phase changes `identPrefixesTrusted`
(`TrustFlagKeptObligation`).

The verification conditions are read over the runtime factory of the state's factory extended
with all the last program's declarations. A procedure's specification is read over the runtime
factory of the declarations before it, and `declObligations` moves every function before the
procedures, so carrying specifications back needs every standard model of the declarations
before any procedure to expand to a standard model of all of them, agreeing on every type
constructor and operator the later declarations do not declare, at arguments and sorts that name
no type they declare (`ProcModelsExpand`, `ModelExpands`). This is trusted of
the output of `precondElim` and of the output of `monomorphizeFunctions`, and kept by the
invariant from the input of `seqTotalize` on (`BaseModels.modelsExpand`, in the segments from
`totalized` on). `precondElim` guards each
recursive body by its preconditions (`if pre then body else f$unguarded`, with `f$unguarded` a
fresh function without a body). Before `precondElim` a recursive body equation holds for every
input, also outside the
function's preconditions, where a valid program's function may satisfy it for no value, so the
models need not expand there.

## The obligations

Every phase but `typeCheck`, `callElim` and `stringsToSmt` has one obligation (`PhaseSound`)
with two parts: its specification-carrying statement (`PhaseRoutesSpecsFrom`, with `idRoute` or the
phase's own route), and its invariant post. The invariant
`Inv moreFns` is parameterized by the caller's functions, so that a phase built from `moreFns`
reads them as the state's factory does (`StartFactoryKept`); it is
indexed by the segment of the pipeline (`Segment`). Every obligation instantiates it at the empty
factory `Lambda.FactoryG.default` (no caller functions). The phases are those `corePipelinePhases`
builds for `vcgen := .wp`, up to `RunsAlike`: the verifier wraps each phase in a counterexample
back-link, which changes no run (`wpPhaseListWith`, `coreTypeCheckPhases_alike`,
`coreLinkedPhases_alike`; runs carried across by `PhasesRunRecording.of_rel₂`).

Each line names (a) the obligation to prove, (b) the mainline per-body theorem to prove it from,
at its path, or "none", and (c) its open premises. "Triple transport"
means a theorem carrying a Core Hoare triple (`Core.Logic.Hoare.Triple`) from a phase's output
body back to its input body, which is the per-body form of a contract.

1. `typeCheck`. (a) `TypeCheckSound`: from the start state over Core's factory, from a
   written program that uses no name the pipeline generates (`ProgramNamesNotGenerated`), marks
   no well-formedness procedure that calls (`MarkedProcsCallFree`) and has no CFG body (under
   `--procedures`; otherwise of the output), to `Inv .typed` with Core's factory, which
   includes that
   every contract clause, free or not, is a Boolean expression (`Base.contractsTyped`; type
   checking checks every clause as a Boolean condition, `checkCondition`). (b) Typing facts
   only: `Strata/Languages/Core/Typing/Soundness/Core.lean` (`typeCheck_sound`,
   `typeCheck_sound_output`, `typeCheck_callsWellFormed`); the statements
   `TypeCheckDeclFormulasTyped` (`Strata/Languages/Core/Analysis/DeductiveVerification.lean`)
   and `TypeCheckWPWellTyped` (`Strata/Transform/WP/WPCoreCorrect.lean`) are not proved. (c)
   `MonoBodiesTyped` and `Base.declsTyped` rest on those two statements.
1b. `desugarAsserts`. (a) `DesugarAssertsTypedSound`, shaped as `EraseAscriptionsSound`. (b)
   `Strata/DL/Imperative/BigStep/DesugarAssertsProps.lean` (`brun_desugarAsserts_iff`,
   `star_of_desugarAsserts`: same runs, same events). (c) None. The phases after it read
   programs without `assert` (`Program.noAsserts`, `desugarAssertsPhase_noAsserts`), which the
   phases up to the VC generator keep (`NoAssertsKeptObligation`, proved as `noAssertsKept`).
2. `eraseAscriptions`. (a) `EraseAscriptionsSound`: `.typed` → `.typed`, without CFG bodies;
   it also carries forward what call elimination later assumes, the free preconditions of every
   reached call and the contract of each procedure. (b) None
   (`Strata/DL/Lambda/DenoteEval/LExprDenoteAscription.lean`,
   `LExpr.denoteEval_eraseAscriptions_eq`, gives an erased well-typed expression its value in
   every model). (c) None.
3. `filterProcedures`, first (under `--procedures`). (a) `FilterProceduresFirstSound`:
   `.typed` → `.typed`, route `filterRoute`, kept lemmas `filterKeep`. (b) None. (c) The filter
   reads the call graph cached in the state (`FilterProcedures.run`), whose callee closures
   `Inv .typed` asks to be the program's, with every callee a key (`CallGraphCached`), and
   keeps a marked well-formedness procedure without its callees (`MarkedProcsCallFree`).
4. `assertNoCFGBodies`. (a) `AssertNoCFGBodiesSound`: `.typed` → `.structured`. (b)
   `Strata/Languages/Core/PipelinePhaseUnitsProps.lean` (`assertFactPhase_output`: the output
   is the input). (c) None.
5. `callElim`. (a) `CallElimModularSound`: contracts of the output's procedures in `V` and of
   the input's procedures outside `V` give the contracts of the input's procedures in `V`, under
   inline call semantics; plus the declarations entry; `.structured` → `.callFree` is not part of
   it. (b) Triple transport `Strata/Transform/CallElimCorrect.lean`
   (`CallElim.triple_coreProgram`), from `CallElim.overapproximatesTraces_coreProgram`, both for
   callees that meet their contracts; the call rule `Strata/Languages/Core/Logic/HoareCall.lean`
   (`Procedure.call_of_contract`) is the step of the induction. `CallElim.triple_coreProgram`
   asks its precondition to give `Procedure.entryScopeAsPredicate` and takes the callees' scoped
   `Procedure.contractTriple`, while `CallElimModularSound` asks the input's triple from every
   standard-model entry, whatever names it binds. The missing step: a type-checked body runs
   from an entry as from that entry restricted to the procedure's entry scope, with the other
   bindings carried along unchanged, since the body reads and writes only its formals and its
   locals and the gate makes its locals start unbound. No mainline lemma states this step; the
   call-elimination change proves it. (c) The invariant post of `callElim` (`noCalls`) is
   `CallElimInvariantSound`; `call_of_contract` takes `bodyFrame` and `bodyOutputsTyped` of the
   callee. Both statements take `CalleesDeclaredBefore` of the input.
6. `termCheck`. (a) `TermCheckSound`: `.callFree` → `.callFree`. (b) None
   (`Strata/Transform/TerminationCheckFactCorrect.lean`, `termCheck_keeps`, is about facts).
   (c) None.
7. `precondElim`. (a) `PrecondElimSound`: `.callFree` → `.callFree`. (b) None. (c) That
   the standard models of its output expand (`ProcModelsExpand`) is the trusted premise of
   the top-level statement.
8. `seqTotalize`. (a) `SeqTotalizeSound`: `.callFree` with expanding models →
   `.totalized`. (b) None. (c) None.
9. `filterProcedures`, second (under `--procedures`). (a) `FilterProceduresSecondSound`:
   `.totalized` → `.totalized`, route `filterRoute`, kept lemmas `filterKeep`. (b) None. (c) As 3.
10. `insertLoopInvariantAsserts`. (a) `InsertLoopInvariantAssertsSound`: `.totalized` →
   `.totalized`. (b) Triple transport
   `Strata/Transform/InsertLoopInvariantAssertsCoreCorrect.lean` (`triple_coreProgram`), from
   `overapproximatesTraces_coreProgram`. (c) The source gate reserves `prefixesReserved`
   with prefixes apart from `measurePrefix`, while `contractTriple` quantifies over every gate.
11. `loopElim`. (a) `LoopElimSound`: `.totalized` → `.loopFree`. (b) Triple transport
    `Strata/Transform/LoopElimCoreCorrect.lean` (`triple_coreProgram`), from
    `overapproximatesTraces_coreProgram`. (c) None beyond `noCalls`.
12. `genOpaqueTypeParams`. (a) `GenOpaqueTypeParamsSound`: `.loopFree` → `.monomorphic`. (b)
    None. (c) Whether a run at a fresh opaque type stands for the runs at every instance, which
    `contractTriple` quantifies over (`Procedure.instantiateTypes`); its post establishes what
    Simplify needs (`SimplifyReady`), from `MonoBodiesTyped` and `ProgramFuncsWF` once no
    procedure is polymorphic.
13. `monomorphizeFunctions`. (a) `MonomorphizeFunctionsSound`: `.monomorphic` →
    `.specialized`, given expanding models of its output.
    (b) `Strata/Transform/MonomorphizeFunctionsCorrect.lean`:
    `monomorphizeFunctions_reflectsLemmas`, for the declarations entry of programs without
    procedures; `monomorphizeFunctionsPipelinePhase_preservesContractTriple`, on programs
    without calls or polymorphic procedures or lemmas, carries mainline's scoped
    `Procedure.contractTriple` of an output procedure, in every model and at the parameters
    `declareCopies params`, back to the input procedure's. (c) That theorem does not apply as
    is: it carries the triple in every model from the entries that bind only the entry scope,
    while `MonomorphizeFunctionsSound` carries it in standard models from every entry, whatever
    names it binds (`contractTripleOverStd`). Beyond it, the phase needs the step item 5 names (a
    type-checked body runs from an entry as from that entry restricted to the procedure's entry
    scope) and its argument over standard models, but no callee step, as `Inv .monomorphic`
    asks the input to have no calls (`ProgramFact.noCalls`). That the standard models of its
    output expand (`ProcModelsExpand`) is a trusted premise of the top-level statement, which
    `MonomorphizeFunctionsSound` takes for its postcondition; so is that the copies its input
    names are placed before the declarations naming them (`MonoCopiesPlacedBeforeAt`), which it
    takes for its precondition, is an obligation of the pipeline from the type-checked program
    (`MonoCopiesPlacedObligation`); `MonoPre`; the copies the phase adds
    to the state's factory must be read as their originals; it drops the polymorphic functions
    it specializes and rewrites the functions mentioning one, so its post keeps only the
    `MonoStable` functions of the start factory (`StartFactoryKept _ true`).
14. `simplify`. (a) `SimplifySound`: `.specialized` → `.specialized`. (b) Triple transport
    `Strata/Transform/SimplifyCorrect.lean` (`checkedBody_triple`); the phase-level
    `simplifyPhase_over`. (c) `SimplifyEvalSoundWF` of the factory the run builds from the
    program and the typing of the bodies over it come from `SimplifyReady`; the `BodyFragment`
    half of `BodyWF` from `noCalls` and `noLoops`; `EntryRel`.
15. `nondetElim`. (a) `NondetElimSound`: `.specialized` → `.simplified`. (b) Triple
    transport `Strata/Transform/NondetElimCoreCorrect.lean` (`triple`), from
    `overapproximatesTraces`. (c) Prefix disjointness of the gate (`prefixesDisjoint`),
    while `contractTriple` quantifies over every gate.

16. `declObligations`. (a) `DeclObligationsSound`: `.simplified` → `.lemmaFree`, route
    `declObligationsRoute`. (b) None (`Strata/Transform/Passive/DeclObligationsCoreCorrect.lean`,
    `declObligationsPipelinePhase_ok`, says what the phase computes). (c) The obligation
    procedure of a lemma has the lemma's name (`WP.lemmaUnit`), and lemma names are distinct
    (`Base.lemmaNamesNodup`); the phase moves every function before the procedures, so a
    procedure's contract is read over more functions in the output, which
    `BaseModels.modelsExpand` carries back.
17. `wp`. (a) `WPSound`: `.lemmaFree` → `.contractFree`, its post including the body
    shape `WPOutShape`, which the phase claims (`establishes`) and no theorem proves; the step
    where postconditions become assertions. (b) `Strata/Transform/WP/WPCoreCorrect.lean`
    (`wpLoopFree_runsOverapproximate`), which relates prefixes by `LastFailureReflected`; no
    triple transport. (c) The terminal clause is not proved; the typing premise
    `Statements.WellTyped` rests on `TypeCheckWPWellTyped`.
18. `ssa`. (a) `SSASound`: `.contractFree` → `.passive`. (b) Triple transport
    `Strata/Transform/SSA/SSACoreCorrect.lean` (`ssa_triple`), from
    `ssaLoopFree_overapproximatesTraces`. (c) `'@'` in no reserved prefix of the gate;
    the entry renaming `SSAEntryRel`.
19. `wpLoop`. (a) `WPLoopSound`: `.passive` → `.passive`. (b)
    `Strata/Transform/WPRewriteLoopCorrect.lean` (`loopBody_overapproximatesTraces`) and
    (`loopProgram_over`); no triple transport. (c) None.
20. `betaReduce`. (a) `BetaReduceSound`: `.passive` → `.passive`. (b)
    `Strata/Transform/BetaReduceCorrect.lean` (`betaReduce_overapproximatesTraces`); no triple
    transport. (c) Axioms and function bodies, which the phase also rewrites, are not covered.
21. `contextualRewrite`. (a) `ContextualRewriteSound`: `.passive` → `.passive`. (b) Triple
    transport `Strata/Transform/ContextualRewriteCorrect.lean` (`contextualRewrite_triple`);
    phase-level `contextualRewritePhase_overapproximates`. (c) `FactoryFacts` and `AxiomsOk`
    of the factory the run builds from the program; `StructuredOk` of the body.
22. `lambdaLift`, with the caller's functions. (a) `LambdaLiftSound`: `.passive` →
    `.lifted`. (b) None (TODO at
    `Strata/Transform/LambdaLiftCorrect.lean`). (c) None stated.
23. `separateVarNames`. (a) `SeparateVarNamesSound`: `.lifted` → `.final`. (b) None (TODO
    at `Strata/Transform/SeparateVarNames.lean`). (c) None stated.
24. `stringsToSmt`, last. (a) `StringsToSmtObligationsSound`, on the verification conditions:
    from `.final`, if those of its output have no counterexample, those of its input have none.
    (b) None. (c) It replaces each term it cannot write as an SMT-LIB string by an application
    of a fresh function without body or axioms (`<root>.Abs.<k>`), declared first in the output
    program; the verification conditions that read such a function are flagged
    (`stringsToSmt.unconstrained`), so the encoder reports unknown, not unsatisfiable, for them.

Then `ObligationExtractionRuntimeSound`: from the validity of the verification conditions
of `stringsToSmt`'s input to the specification of its every entry. (b) None. (c) The procedures
of that program have no contract and no variable named like a function (`Inv .final`).
`ExtractedObligationsWellTypedObligation`: those verification conditions type-check over the
program's runtime factory, so the top-level statement asks only that they have no
counterexample (`ObligationNoCexOver`). Every segment's invariant has the program well typed
over the state's factory (`TypedOverState`), from type checking on, so each phase's (a) also
asks that its output stays well typed; from `.passive` on, where a procedure reads the entry
values of its variables as free variables it declares nowhere, it is the program with each
procedure closed over some of its variables (`closeProcs`) that is well typed.

## Phases that rewrite each procedure on its own

A phase whose every run keeps the state's factory and every declaration but the procedures, and
rewrites each procedure on its own (`ProcedureWise`, same name and metadata) by a rewrite that
carries its contract back, and either leaves the program unchanged or runs call-free to call-free
(so one map of procedures serves both sides), gets its obligation's specification part from
`procedureWiseLift_holds` with `ProcedureWise.shift_id_of_std`, in
`WPPipelineSoundness/ProcedureWiseLift.lean`. Its
premise on each procedure, `ProcedureContractReflectedStd` (defined in the same file), asks of the
rewrite of each body the per-body result in `OverapproximatesTraces2UptoWhen` form, with one
relation for prefixes and one for completed runs, and: the prefix relation reflects the validity
of each prefix's last assertion (`LastAssertReflected`), which gives the contract's assertion half,
since every completed run is a prefix too; the run relation keeps reachability, which with the
exit relation gives the postcondition half; the entry relation relates every entry with a standard
model meeting the precondition to one with a standard model meeting the output's; the exit
relation survives the procedure block's projection of the final store through the entry store,
and carries the output's postcondition back. Classified
from the code:

- Lifted: `assertNoCFGBodies` (identity; `assertFactPhase_output`); `insertLoopInvariantAsserts`
  and `loopElim` (statement rewrites of each body through `Transform.runProgramUntil`;
  `overapproximatesTraces_coreProgram` at
  `Strata/Transform/InsertLoopInvariantAssertsCoreCorrect.lean` and
  `Strata/Transform/LoopElimCoreCorrect.lean`); `nondetElim` (`nondetElimDecl` rewrites each
  structured body; `overapproximatesTraces`, `Strata/Transform/NondetElimCoreCorrect.lean`);
  `wpLoop` (`WPLoop.wpLoopDecl` rewrites each structured body; `loopBody_overapproximatesTraces`,
  `Strata/Transform/WPRewriteLoopCorrect.lean`, with `loopProgram_over`).
- Not lifted: `typeCheck` (annotates every declaration); `eraseAscriptions` (also rewrites
  functions, axioms, lemmas and `distinct` declarations); `callElim` (a caller's rewrite reads its
  callees' contracts); `termCheck` (adds lemmas, rank functions and axioms); `precondElim` (adds
  lemmas and procedures, and extends the state's factory); `seqTotalize` (rewrites functions,
  axioms, lemmas and `distinct` declarations); `genOpaqueTypeParams` (adds type declarations and
  closes lemmas' type variables); `monomorphizeFunctions` (adds and specializes functions);
  `simplify` (also rewrites lemmas, `runSimplify`); `declObligations` and the two filters (route
  entries); `wp` (moves postconditions into the body, so the contract is not carried by a
  postcondition mapping, and drops abstract procedures, `wpProcsProgram`); `ssa` (replaces each
  procedure by an obligation procedure with new metadata, `Decl.obligationProc`, and drops
  abstract procedures); `betaReduce` (also reduces functions, axioms, lemmas and `distinct`
  declarations); `contextualRewrite` (also rewrites lemma goals, `rewriteDecl`); `lambdaLift`
  (adds functions); `separateVarNames` (also renames function formals, `renameShadowingBinders`).

## `callElim`: a modular statement

At a call, Core's event semantics runs the callee's body (`EvalCommandE`, rule `call_sem`); after
call elimination the caller asserts the callee's preconditions, havocs its outputs and assumes its
postconditions, so no route carries a caller's contract back on its own.
`CallElimModularSound` states instead: when every procedure of the output named in `V`
meets its contract, and every procedure of the input not in `V` meets its contract, every
procedure of the input named in `V` meets its contract under the inline semantics. Its proof is by
induction on the height of the run's derivation (partial correctness, so a recursive call needs
no termination argument). The pipeline composes at `callElim` thus: the segment after it carries
the specifications of the last program, which obligation extraction gives, back to the procedures
of `callElim`'s output whose route is checked; these are the contracts the modular statement asks
of its output; it gives the contracts of its input, and the segment before it carries them back to
the output of `typeCheck`.

## What the top-level statement leaves out of `Core.verify`

- It is stated over `PhasesRunRecording` runs, not over `runTransformsRecording` itself.
- It trusts that the functions and datatypes of the outputs of `precondElim` and of
  `monomorphizeFunctions` have standard models that expand (`ProcModelsExpand`); `precondElim`
  guards each recursive body by its preconditions.
- It ends at the verification conditions: how `Core.verify` decides them and reports the
  results is outside it.
- It trusts the front end for the written program: no name the pipeline generates
  (`ProgramNamesNotGenerated`), no marked well-formedness procedure that calls
  (`MarkedProcsCallFree`), and, under `--procedures`, no CFG body (`noCFGBodies`).
- It is stated without caller functions: `moreFns` is the empty factory
  (`Lambda.FactoryG.default`, the pipeline's default), so the start factory is Core's
  (`addFactory_default`), and so are the per-phase obligations. The invariant stays parameterized
  by `moreFns`; its caller trust (`Base.callerTrusted`, `CallerFunctionsTrusted`) holds of the
  empty factory given that Core's built-ins are ready for Simplify
  (`callerFunctionsTrusted_default`, `BuiltinFactoryReadyObligation`).

## Key definitions

`Segment`, `wpStart`, `BaseNoOrder`, `Base`, `BaseModels`, `FuncOpsDeclaredIn`,
`BaseModelsLifted`, `Inv`, `CheckedToStructured` and the structures
it extends,
`ProgramNamesNotGenerated`, `MarkedProcsCallFree`, `CallGraphCached`, `SimplifyEvalSoundWF`,
`CallerFunctionsTrusted`, `BuiltinFactoryReadyObligation`, `LemmasTyVarFree`, `EntryName`,
`EntryRoute`, `EntrySpecHolds`, `contractTripleOverStd`,
`RoutesSpecs`, `PhaseRoutesSpecsFrom`, `ProcedureWise`, `LastAssertReflected`,
`PhaseSound`, `PhaseSpec`, `PhaseSpecsLinked`, `PhasesRunRouted`,
`RoutedSpecsComposeObligation`, the
per-phase obligations `…Obligation`, `CallElimModularSound`, `TypedOverState`, `closeProcs`,
`ObligationValidOver`, `ObligationNoCexOver`, `ObligationExtractionRuntimeSound`,
`ExtractedObligationsWellTypedObligation`,
`PhasesRunRecording`, `ModelExpands`, `ProgramModelsExpand`, `ProcModelsExpand`,
`TrustFlagKeptObligation`,
`KeepFilteredRecordingObligation`, `wpPrecondElimPrefix`, `wpMonomorphizePrefix`,
`WPPipelineSoundnessObligation`.

## Key theorems

`coreTypeCheckPhases_alike`, `coreLinkedPhases_alike`: the phase lists the verifier builds for
the options covered run alike to type checking and `wpLinkedPhases`.
`PhasesRunRecording.of_rel₂`: a run of a phase list is a run of a list alike to it.
`PhasesRunRecording.routed`: every run has its composed route.
`callerFunctionsTrusted_default`: without caller functions the caller trust holds.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

/-! ## Factories ready for Simplify -/

section FactoryReady

open Lambda

/-- Every binder and operator annotation of `e` applies only type constructors `ks`
    registers, each at its arity. -/
@[expose] def ExprAnnotsKnown (ks : Lambda.KnownTypes) (e : Expression.Expr) : Prop :=
  (∀ t ∈ LExpr.binderAnnotations e, LMonoTy.knownInstance t ks = true) ∧
    ∀ q ∈ LExpr.opAnnots e, LMonoTy.knownInstance q.2 ks = true

/-- **The evaluators of `F` keep operator annotations registered**: an evaluator called at an
    instance of the body of its function's type scheme that `ks` registers, on arguments whose
    binder and operator annotations `ks` registers, returns a result whose operator annotations
    `ks` registers. -/
@[expose] def FactoryEvalAnnotsKnown (F : Lambda.Factory CoreLParams) (ks : Lambda.KnownTypes) :
    Prop :=
  ∀ (nm : String) (f : LFunc CoreLParams), F[nm]? = some f →
    ∀ ceval, f.concreteEval = some ceval →
    ∀ (xs : List TyIdentifier) (body : LMonoTy), f.type = .ok (.forAll xs body) →
    ∀ (md : CoreLParams.Metadata) (τ : Subst) (args : List Expression.Expr)
      (result : Expression.Expr), ceval md (some (LMonoTy.subst τ body)) args = some result →
      LMonoTy.knownInstance (LMonoTy.subst τ body) ks = true →
      (∀ a ∈ args, ExprAnnotsKnown ks a) →
      ∀ q ∈ LExpr.opAnnots result, LMonoTy.knownInstance q.2 ks = true

/-- Every body of a function of `F` has its binder and operator annotations registered in
    `ks`. -/
@[expose] def FactoryBodyAnnotsKnown (F : Lambda.Factory CoreLParams) (ks : Lambda.KnownTypes) :
    Prop :=
  ∀ (nm : String) (f : LFunc CoreLParams), F[nm]? = some f →
    ∀ body, f.body = some body → ExprAnnotsKnown ks body

/-- Every type parameter of a function of `F` with a body occurs in the arrow from its input
    types to its output type. -/
@[expose] def FactoryBodyTypeParamsInSig (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ (nm : String) (f : LFunc CoreLParams), F[nm]? = some f → ∀ body, f.body = some body →
    ∀ a ∈ f.typeArgs, a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output f.inputs.values)

/-- **The factory `F` is ready for Simplify in the context `C`**: its evaluators keep operator
    annotations registered in `C`, its bodies' annotations and its signatures are registered in
    `C`, every type parameter of a function with a body occurs in its signature, and every
    function is well formed. -/
@[expose] def FactoryReady (F : Lambda.Factory CoreLParams) (C : LContext CoreLParams) : Prop :=
  FactoryEvalAnnotsKnown F C.knownTypes ∧ FactoryBodyAnnotsKnown F C.knownTypes ∧
    FactorySigsKnown C.knownTypes F ∧ FactoryBodyTypeParamsInSig F ∧ FactoryWF F

end FactoryReady

open Core Imperative

/-! ## The options and the phase list -/

/-- **The options the statements cover**: VC generation by WP, with or without a procedure
    filter. The other options do not change the phases. -/
@[expose] def WPOptionsInScope (o : VerifyOptions) : Prop :=
  o.vcgen = .wp

/-- The phases of the default `--vcgen wp` order from `assertNoCFGBodies` to `seqTotalize`,
    which run between the two procedure filters. -/
@[expose] def wpCallSegment (o : VerifyOptions) : List PipelinePhase :=
  [ProgramFact.assertPhase .noCFGBodies, callElimPipelinePhase, termCheckPipelinePhase,
    precondElimPipelinePhase o.effectiveContractWF, seqTotalizePipelinePhase]

/-- The phases of the default `--vcgen wp` order after the second procedure filter, from
    `insertLoopInvariantAsserts` to `stringsToSmt`. -/
@[expose] def wpTailPhases (o : VerifyOptions) (moreFns : Lambda.Factory CoreLParams) :
    List PipelinePhase :=
  [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
    genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase, simplifyPhase,
    NondetElim.nondetElimPipelinePhase, declObligationsPipelinePhase o moreFns,
    wpPipelinePhase moreFns, ssaPipelinePhase moreFns, wpRewriteLoopPipelinePhase moreFns,
    betaReducePipelinePhase, contextualRewritePhase, lambdaLiftPipelinePhase moreFns,
    separateVarNamesPipelinePhase, stringsToSmtPipelinePhase]

/-- The phases of the default `--vcgen wp` order after type checking: `desugarAsserts`,
    `eraseAscriptions`, then the phases from the first procedure filter on, with the procedure
    filters of `o` (`procedureFilterPhases`, both empty without `--procedures`) in place. -/
@[expose] def wpLinkedPhases (o : VerifyOptions) (moreFns : Lambda.Factory CoreLParams) :
    List PipelinePhase :=
  desugarAssertsPipelinePhase :: eraseAscriptionsPipelinePhase ::
    ((procedureFilterPhases o).1 ++ wpCallSegment o ++
    (procedureFilterPhases o).2 ++ wpTailPhases o moreFns)

/-- The phases of the default `--vcgen wp` order, with the procedure filters of `o` in place:
    type checking, then `wpLinkedPhases`. -/
@[expose] def wpPhaseListWith (o : VerifyOptions) (moreFns : Lambda.Factory CoreLParams) :
    List PipelinePhase :=
  typeCheckPipelinePhase o (moreFns := moreFns) :: wpLinkedPhases o moreFns

/-- **Two phases run alike under the verifier's runs**: they have the same runs and both keep, or
    both do not keep, the record of the claimed name prefixes. -/
abbrev RunsAlike (a b : PipelinePhase) : Prop :=
  a.Runs = b.Runs ∧ a.maintainsIdentPrefixes = b.maintainsIdentPrefixes

/-- Two lists of phases whose transforms and `maintainsIdentPrefixes` agree pairwise run alike. -/
private theorem rel₂_runsAlike :
    ∀ {l l' : List PipelinePhase},
      l.map (fun a => (a.transform, a.maintainsIdentPrefixes)) =
        l'.map (fun a => (a.transform, a.maintainsIdentPrefixes)) →
      List.Rel₂ RunsAlike l l'
  | [], [], _ => .nil
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    exact .cons ⟨by unfold PipelinePhase.Runs; rw [h.1.1], h.1.2⟩ (rel₂_runsAlike h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The type-checking phases the verifier builds for `--vcgen wp` run as type checking.** -/
theorem coreTypeCheckPhases_alike {o : VerifyOptions} (hv : o.vcgen = .wp)
    (moreFns : Lambda.Factory CoreLParams) :
    List.Rel₂ RunsAlike (coreTypeCheckPhases o moreFns)
      [typeCheckPipelinePhase o (moreFns := moreFns)] := by
  apply rel₂_runsAlike
  simp only [coreTypeCheckPhases, hv, transformTypeCheckPhases,
    List.map_cons, List.map_nil]
  rfl

/-- **The phases the verifier builds after type checking for `--vcgen wp` run as
    `wpLinkedPhases`**, with or without `--procedures`. The verifier wraps each phase in a
    counterexample back-link, which replaces only the phase's `buildBackLink`. -/
theorem coreLinkedPhases_alike {o : VerifyOptions} (hv : o.vcgen = .wp)
    (moreFns : Lambda.Factory CoreLParams) :
    List.Rel₂ RunsAlike (coreLinkedPhases o moreFns) (wpLinkedPhases o moreFns) := by
  apply rel₂_runsAlike
  cases hp : o.proceduresToVerify <;>
    simp only [coreLinkedPhases, coreStatementLinkedPhases, hv, transformLinkedPhases,
      Bool.false_eq_true, ↓reduceIte, procedureFilterPhases, hp, List.map_nil, List.append_nil,
      List.map_cons, List.nil_append,
      List.cons_append, beq_iff_eq, preSymbolicEvalPipelinePhases, ite_self, wpVCGenPhases,
      wpLinkedPhases, wpCallSegment, wpTailPhases, List.cons.injEq, Prod.mk.injEq, and_true] <;>
      and_intros <;>
    (try simp only [wpVCGenLink]) <;> (repeat' split) <;> rfl

/-- **A run of a list of phases as the verifier runs it** (`runTransformsRecording`): each phase
    starts from the state the previous one ended in, with `identPrefixesTrusted` set to whether
    the previous phase keeps the record of the claimed name prefixes
    (`PipelinePhase.maintainsIdentPrefixes`) and either the state it started from trusted the
    record or the record of its output covers its output's internal names
    (`Program.identPrefixesCovered`), as `PipelinePhase.nextIdentPrefixesTrusted` computes. -/
inductive PhasesRunRecording :
    List PipelinePhase → Transform.CoreTransformState → Program →
      Transform.CoreTransformState → Program → Prop
  | nil {s : Transform.CoreTransformState} {p : Program} : PhasesRunRecording [] s p s p
  | cons {φ : PipelinePhase} {rest : List PipelinePhase} {s s₁ s' : Transform.CoreTransformState}
      {p p₁ p' : Program} :
      φ.Runs s p s₁ p₁ →
      PhasesRunRecording rest
        { s₁ with identPrefixesTrusted := φ.nextIdentPrefixesTrusted s p₁ } p₁ s' p' →
      PhasesRunRecording (φ :: rest) s p s' p'

/-- **A run of a list of phases is a run of every list pairwise alike to it** (`RunsAlike`). -/
theorem PhasesRunRecording.of_rel₂ {l l' : List PipelinePhase} (hl : List.Rel₂ RunsAlike l l')
    {s s' : Transform.CoreTransformState} {p p' : Program} (h : PhasesRunRecording l s p s' p') :
    PhasesRunRecording l' s p s' p' := by
  induction hl generalizing s p with
  | nil => exact h
  | cons hab _ ih =>
    cases h with
    | cons h₁ h₂ =>
      rw [PipelinePhase.nextIdentPrefixesTrusted, hab.2] at h₂
      exact .cons (hab.1 ▸ h₁) (ih h₂)

/-! ## The shared invariant -/

/-- The segments of the pipeline, each starting after the phase that establishes its new fact:
    `typed` after `typeCheck`, `structured` after `assertNoCFGBodies`, `callFree` after
    `callElim`, `totalized` after `seqTotalize`,
    `loopFree` after `loopElim`, `monomorphic`
    after `genOpaqueTypeParams`,
    `specialized` after `monomorphizeFunctions`, `simplified` after `nondetElim` (which follows
    `simplify`), `lemmaFree` after `declObligations`,
    `contractFree` after `wp`, `passive` after `ssa`, `lifted` after `lambdaLift`, `final` after
    `separateVarNames`. -/
inductive Segment where
  | typed
  | structured
  | callFree
  | totalized
  | loopFree
  | monomorphic
  | specialized
  | simplified
  | lemmaFree
  | contractFree
  | passive
  | lifted
  | final

/-- **The state the pipeline starts from** on `p`, as `verifyPipeline` builds it: the empty
    transform state over the factory `F₀` (Core's built-ins with the caller's functions), with
    `p` as the current program and the recorded prefixes not trusted. -/
@[expose] def wpStart (F₀ : Lambda.Factory CoreLParams) (p : Program) :
    Transform.CoreTransformState :=
  { Transform.CoreTransformState.emp with
    factory := F₀, currentProgram := some p, identPrefixesTrusted := false }

/-- **A type-constructor name the pipeline's passes generate**: one with a reserved prefix
    (`Lambda.reservedNamePrefixes`) or in the `$__` internal namespace (`Strata.Name.isInternal`),
    which holds the opaque types of `genOpaqueTypeParams` (`$__opaque`) and the closing types of
    lemmas (`$__free_`), whose prefixes `reservedNamePrefixes` does not list. -/
@[expose] def PipelineTyName (n : String) : Prop :=
  Lambda.isAllowedName n = Bool.false ∨ Strata.Name.isInternal n = Bool.true

/-- The type annotations, signature types and expression annotations, a function mentions. -/
@[expose] def funcTys (f : Lambda.LFunc CoreLParams) : List Lambda.LMonoTy :=
  (f.output :: f.inputs.map (·.2)) ++
    (f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr)).flatMap Lambda.exprAnnotTys

/-- **No function of `F` mentions a type constructor the pipeline generates**
    (`PipelineTyName`), in its signature, body, axioms or preconditions. -/
@[expose] def FactoryTyNamesClean (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ f ∈ F.toArray, ∀ ty ∈ funcTys f, ∀ n ∈ Lambda.getTypeRefs ty, ¬ PipelineTyName n

/-- **The preconditions of `f` are scoped in `F`**: every free variable of a precondition is a
    formal of `f`, and every operator it mentions is a function of `F`. -/
@[expose] def PrecondsScoped (F : Lambda.Factory CoreLParams) (f : Lambda.LFunc CoreLParams) :
    Prop :=
  ∀ pc ∈ f.preconditions, (∀ x ∈ Lambda.LExpr.freeVars pc.expr, x.1 ∈ f.inputs.map (·.1)) ∧
    ∀ o ∈ Lambda.LExpr.getOps pc.expr, o.name ∈ F

/-- **Every free variable of `e` is annotated, with one type**: each occurrence carries a type,
    and all occurrences of a variable carry the same one. -/
@[expose] def FvarsAnnotatedOnce (e : Expression.Expr) : Prop :=
  ∀ x o, (x, o) ∈ Lambda.LExpr.freeVars e →
    ∃ τ, o = some τ ∧ ∀ o', (x, o') ∈ Lambda.LExpr.freeVars e → o' = some τ

/-- **Every function body and axiom of `f` annotates its free variables with one type each**
    (`FvarsAnnotatedOnce`). -/
@[expose] def FuncFvarsAnnotatedOnce (f : Lambda.LFunc CoreLParams) : Prop :=
  ∀ e ∈ f.body.toList ++ f.axioms, FvarsAnnotatedOnce e

/-- **A concrete evaluator commutes with renaming free variables**: renaming the free variables
    of its arguments by an injective map renames those of its answer by the same map. -/
@[expose] def EvaluatorFvarRenaming (ceval : Lambda.ConcreteEval CoreLParams) : Prop :=
  ∀ g : Lambda.Identifier Unit → Lambda.Identifier Unit, Function.Injective g →
    ∀ md opTy args,
      ceval md opTy (args.map (Lambda.LExpr.mapFvarNames g)) =
        (ceval md opTy args).map (Lambda.LExpr.mapFvarNames g)

/-- **A constructor's output is its type constructor applied to distinct type variables.** -/
@[expose] def ConstrOutputShaped (f : Lambda.LFunc CoreLParams) : Prop :=
  f.isConstr = Bool.true →
    ∃ (n : String) (vs : List String), f.output = .tcons n (vs.map Lambda.LMonoTy.ftvar) ∧ vs.Nodup

open Classical Core.ContextualRewrite in
/-- **An operator interpretation reads maps as functions**: at every key sort `k` and value sort
    `v`, `select` is application, `update` is function update and `mapConst` is the constant
    function. -/
structure StandardMaps {tc : Lambda.TyConstrInterp} (op : Lambda.OpInterp tc) : Prop where
  select : ∀ k v, op "select" (arrowS (.map k v) (arrowS k v)) =
    fun (m : Lambda.SortDenote tc k → Lambda.SortDenote tc v) (x : Lambda.SortDenote tc k) => m x
  update : ∀ k v, op "update" (arrowS (.map k v) (arrowS k (arrowS v (.map k v)))) =
    fun (m : Lambda.SortDenote tc k → Lambda.SortDenote tc v) (x : Lambda.SortDenote tc k)
      (y : Lambda.SortDenote tc v) (z : Lambda.SortDenote tc k) => if z = x then y else m z
  mapConst : ∀ k v, op "mapConst" (arrowS v (.map k v)) =
    fun (d : Lambda.SortDenote tc v) (_ : Lambda.SortDenote tc k) => d

open Classical Core.ContextualRewrite in
/-- **An operator interpretation reads `Sequence.contains` as membership** at every element
    sort. -/
@[expose] def StandardContains {tc : Lambda.TyConstrInterp} (op : Lambda.OpInterp tc) : Prop :=
  ∀ a, op "Sequence.contains" (arrowS (.seq a) (arrowS a .bool)) =
    fun (s : List (Lambda.SortDenote tc a)) (x : Lambda.SortDenote tc a) => decide (x ∈ s)

/-- The sort `regex` of regular expressions. -/
local notation "reS" => Lambda.LSort.tcons "regex" []

open Classical Core.ContextualRewrite Strata.SMT.Regex in
/-- **An operator interpretation reads regular expressions as the languages `L` gives them**,
    with SMT-LIB's meaning: `Str.InRegEx s r` is membership of `s` in the language of `r`, and
    each operator building a regular expression (`Str.ToRegEx`, `Re.None`, `Re.All`,
    `Re.AllChar`, `Re.Range`, `Re.Concat`, `Re.Union`, `Re.Inter`, `Re.Star`, `Re.Plus`,
    `Re.Comp`, `Re.Loop`) builds the language SMT-LIB's regular expression of the same name
    denotes (`Strata.SMT.Regex.Lang`). `Re.Range a b` is the range of the code points of `a`
    and `b` when both are single characters, and no string otherwise (`Re.ofRange`), and
    `Re.Loop r lo hi` the strings of `k` words of `L r` for every `k` from `lo` to `hi`. -/
structure RegexLangs {tc : Lambda.TyConstrInterp} (op : Lambda.OpInterp tc)
    (L : Lambda.SortDenote tc reS → Lang) : Prop where
  inRe : op "Str.InRegEx" (arrowS .string (arrowS reS .bool)) =
    fun (s : Strata.SmtStr) (r : Lambda.SortDenote tc reS) => decide (L r s)
  toRe : ∀ t : Strata.SmtStr, L (op "Str.ToRegEx" (arrowS .string reS) t) = Lang.str t.cps
  none : L (op "Re.None" reS) = Lang.none
  all : L (op "Re.All" reS) = Lang.all
  allChar : L (op "Re.AllChar" reS) = Lang.allChar
  range : ∀ a b : Strata.SmtStr,
    L (op "Re.Range" (arrowS .string (arrowS .string reS)) a b) = (Re.ofRange a b).den
  concat : ∀ r q, L (op "Re.Concat" (arrowS reS (arrowS reS reS)) r q) = Lang.cat (L r) (L q)
  union : ∀ r q, L (op "Re.Union" (arrowS reS (arrowS reS reS)) r q) = Lang.union (L r) (L q)
  inter : ∀ r q, L (op "Re.Inter" (arrowS reS (arrowS reS reS)) r q) = Lang.inter (L r) (L q)
  star : ∀ r, L (op "Re.Star" (arrowS reS reS) r) = Lang.star (L r)
  plus : ∀ r, L (op "Re.Plus" (arrowS reS reS) r) = Lang.cat (L r) (Lang.star (L r))
  comp : ∀ r, L (op "Re.Comp" (arrowS reS reS) r) = Lang.comp (L r)
  loop : ∀ r (lo hi : Int), L (op "Re.Loop" (arrowS reS (arrowS .int (arrowS .int reS))) r lo hi) =
    fun s => ∃ k : Nat, lo ≤ k ∧ k ≤ hi ∧ Lang.pow (L r) k s

/-- **An operator interpretation reads regular expressions as languages**: some map `L` from
    the values of the sort `regex` to languages makes every regular-expression operator mean
    SMT-LIB's operation on languages (`RegexLangs`). -/
@[expose] def StandardRegex {tc : Lambda.TyConstrInterp} (op : Lambda.OpInterp tc) : Prop :=
  ∃ L, RegexLangs op L

/-- **The model of an environment is standard**: its operators read maps as functions
    (`StandardMaps`), `Sequence.contains` as membership (`StandardContains`) and regular
    expressions as languages (`StandardRegex`). The specifications of this file are read over
    environments with standard models. The evaluators decline map operations at key sorts
    containing `Map`, and the semantics has no map extensionality, so a model that is not
    standard falsifies at `T = Map int int` a polymorphic assertion `genOpaqueTypeParams`
    proves at an opaque type. The regular-expression operators have no evaluator and no
    axiom, while `stringsToSmt` replaces the string predicates `u16str.latin1` and
    `u16str.no_astral_high` by membership in regular expressions. With `r` the expression it
    gives `u16str.latin1`, and `x` and `s` the one-character string `Ā`, the assertion
    `u16str.latin1(x) == str.in.re(s, r)` becomes `str.in.re(x', r) == str.in.re(s, r)` with
    `x'` equal to `s`, which holds in every model, while a model that reads `str.in.re(s, r)`
    as `true` falsifies the assertion itself. -/
@[expose] def StandardModel (ρ : Imperative.Env Expression) : Prop :=
  StandardMaps ρ.factory.model.opInterp ∧ StandardContains ρ.factory.model.opInterp ∧
    StandardRegex ρ.factory.model.opInterp

/-- **A concrete evaluator of `f`, a function of the factory `F`, agrees with every standard
    model**: every interpretation whose operators read maps as functions (`StandardMaps`),
    `Sequence.contains` as membership (`StandardContains`) and regular expressions as languages
    (`StandardRegex`) is consistent with it, on datatype values that name constructors of
    `F`. -/
@[expose] def EvaluatorSoundStd (F : Lambda.Factory CoreLParams) (f : Lambda.LFunc CoreLParams)
    (ceval : Lambda.ConcreteEval CoreLParams) : Prop :=
  ∀ (tc : Lambda.TyConstrInterp) (op : Lambda.OpInterp tc), StandardMaps op →
    StandardContains op → StandardRegex op → Lambda.LFuncG.InterpConsistentEval tc op F f ceval

/-- **Every occurrence of a formal in the body of `f` is annotated at the formal's type.** -/
@[expose] def FormalsAnnotatedAtType (f : Lambda.LFunc CoreLParams) : Prop :=
  ∀ b, f.body = some b → ∀ x t, (x, some t) ∈ b.freeVars → ∀ t', (x, t') ∈ f.inputs.toList → t = t'

/-- **Every operator, free variable and binder of `e` carries a type**: `fullyAnnotated`, with
    the types of abstractions too. -/
@[expose] def annotB : Expression.Expr → Bool
  | .op _ _ ty => ty.isSome
  | .read _ _ ty => ty.isSome
  | .quant _ _ _ ty tr b => ty.isSome && annotB tr && annotB b
  | .abs _ _ ty b => ty.isSome && annotB b
  | .app _ f a => annotB f && annotB a
  | .ite _ c t e => annotB c && annotB t && annotB e
  | .eq _ a b => annotB a && annotB b
  | .const .. | .bvar .. => true

/-- **A precondition of `f` is typed at its formals**: every operator, free variable and binder
    carries a type (`annotB`), it is Boolean under its own annotations, and it annotates each
    formal with the formal's type. -/
@[expose] def PrecondTypedAtFormals (f : Lambda.LFunc CoreLParams) (e : Expression.Expr) :
    Prop :=
  annotB e = Bool.true ∧ Lambda.LExpr.HasTypeA [] e .bool ∧ Lambda.fvars_annotated_by f.inputs e

/-- **The type parameters of every datatype of a block are distinct**, as type checking checks
    (`validateMutualBlock` runs `checkTypeParamsNodup`). -/
@[expose] def BlockTypeArgsNodup (block : Lambda.MutualDatatype Unit) : Prop :=
  ∀ d ∈ block, d.typeArgs.Nodup

/-- **The field types of a datatype block range over the type parameters of every datatype of
    the block**, as type checking checks: `checkConstructorArgVarsScoped` scopes the field types
    of each datatype by its own type parameters, and `validateMutualBlock` makes the datatypes of
    a block share their type parameters. -/
@[expose] def BlockFieldTypesScoped (block : Lambda.MutualDatatype Unit) : Prop :=
  ∀ d ∈ block, ∀ d' ∈ block, ∀ c ∈ d'.constrs, ∀ a ∈ c.args, ∀ v ∈ a.2.freeVars, v ∈ d.typeArgs

section CallerTrust

open Lambda

namespace PrecondElimFacts

/-- **The preconditions of the functions of `F` have their binder annotations registered in
    `K`**, each at its arity. -/
@[expose] def PrecondsKnown (F : Lambda.Factory CoreLParams) (K : Lambda.KnownTypes) : Prop :=
  ∀ f ∈ F.toArray, ∀ pc ∈ f.preconditions,
    ∀ t ∈ LExpr.binderAnnotations pc.expr, LMonoTy.knownInstance t K = Bool.true

end PrecondElimFacts

/-- **The caller's functions have their preconditions' binder annotations registered in Core's
    registered types.** Source: caller trust; type checking checks the caller's functions but its
    specification does not register the type constructors of their binder annotations. -/
@[expose] def CallerPrecondsKnown (moreFns : Lambda.Factory CoreLParams) : Prop :=
  PrecondElimFacts.PrecondsKnown moreFns Core.KnownTypes

/-- The operator nodes of an expression, with their annotations. -/
@[expose] def opNodes : Expression.Expr → List (CoreIdent × Option LMonoTy)
  | .op _ o ty => [(o, ty)]
  | .app _ a b => opNodes a ++ opNodes b
  | .abs _ _ _ b => opNodes b
  | .quant _ _ _ _ tr b => opNodes tr ++ opNodes b
  | .ite _ c t f => opNodes c ++ opNodes t ++ opNodes f
  | .eq _ a b => opNodes a ++ opNodes b
  | _ => []

/-- **A concrete evaluator keeps operator annotations**: every operator node of a result it
    returns is an operator node of one of its arguments, with the same annotation, or names a
    monomorphic function of `F` and is annotated at that function's signature. A rank function
    or a copy that a later phase adds to the factory is therefore named in a result only where
    the arguments name it. -/
@[expose] def EvaluatorAnnotsKept (F : Lambda.Factory CoreLParams)
    (ceval : Lambda.ConcreteEval CoreLParams) : Prop :=
  ∀ md opTy args r, ceval md opTy args = some r → ∀ x ∈ opNodes r,
    (∃ a ∈ args, x ∈ opNodes a) ∨
      ∃ g, F[x.1.name]? = some g ∧ g.typeArgs = [] ∧
        x.2 = some (LMonoTy.mkArrow' g.output (g.inputs.map Prod.snd))

/-- **The expressions of `f` mention only functions of `F`, and its measure only monomorphic
    ones**: every operator of its body, axioms and preconditions is a function of `F`, and every
    operator of its measure is a function of `F` without type parameters. Monomorphization
    renames the operators it indexes in every function it keeps, measures included. -/
@[expose] def FuncOpsMonoIn (F : Lambda.Factory CoreLParams) (f : Lambda.LFunc CoreLParams) :
    Prop :=
  (∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr), ∀ o ∈ e.getOps,
    o.name ∈ F) ∧
  ∀ m, f.measure = some m → ∀ o ∈ m.getOps, ∃ g, F[o.name]? = some g ∧ g.typeArgs = []

/-- **A function name the pipeline does not generate**: it does not start with the prefix of
    monomorphization's copies (`NameMangling.monoPrefix`) and is not the name of the rank
    function of a datatype (`adtRankFuncName`). -/
@[expose] def NotGeneratedFuncName (n : String) : Prop :=
  n.startsWith Core.NameMangling.monoPrefix = Bool.false ∧ ∀ d, n ≠ adtRankFuncName d

/-- **The definition of `f` holds in the interpretation `op` of the operators of the factory
    `F`**: its body and its concrete evaluator are consistent with `op`, and its axioms denote
    `true`. -/
@[expose] def FuncDefHolds (F : Lambda.Factory CoreLParams) (tc : Lambda.TyConstrInterp)
    (op : Lambda.OpInterp tc) (f : Lambda.LFunc CoreLParams) : Prop :=
  (∀ b, f.body = some b → Lambda.LFuncG.InterpConsistentBody tc op f b) ∧
  (∀ ce, f.concreteEval = some ce → Lambda.LFuncG.InterpConsistentEval tc op F f ce) ∧
  (∀ ax ∈ f.axioms, ∀ (vt : Lambda.TyVarVal) (fv : Lambda.FreeVarVal CoreLParams tc)
    (h : Lambda.LExpr.HasTypeA [] ax .bool),
    (Lambda.LExpr.denote tc op fv vt .nil ax .bool h : Bool) = Bool.true)

/-- **The caller's functions do not read the names of operators outside a factory extending
    `F₀`**: for every factory `F'` that finds every function of `F₀` under its name, the
    definition of every function of `moreFns` (`FuncDefHolds` over `F'`: body, concrete evaluator
    and axioms) that holds in an interpretation holds in every interpretation reading every name
    of `F'` alike. An evaluator may inspect constants, constructors of `F'` and its arguments, but
    not the name of an operator outside `F'`, such as one lambda lifting introduces. -/
@[expose] def CallerDefsIgnoreFresh (F₀ moreFns : Lambda.Factory CoreLParams) : Prop :=
  ∀ F' : Lambda.Factory CoreLParams, (∀ (n : String) g, F₀[n]? = some g → F'[n]? = some g) →
    ∀ f ∈ moreFns.toArray, ∀ (tc : Lambda.TyConstrInterp) (op op' : Lambda.OpInterp tc),
      (∀ n, n ∈ F' → op' n = op n) → FuncDefHolds F' tc op f → FuncDefHolds F' tc op' f

/-- **The caller's functions fix their type parameters by their signatures and annotate their
    preconditions over them**: every type parameter of a function of `moreFns` occurs in the
    arrow from its input types to its output type, and every type variable of an annotation of
    one of its preconditions is one of its type parameters (`TyVarsIn (· ∈ f.typeArgs)`).
    Precondition elimination instantiates a callee's preconditions at each call by matching its
    signature against the call's annotation, so the checks it inserts annotate over the type
    variables of that annotation. -/
@[expose] def CallerFnsOver (moreFns : Lambda.Factory CoreLParams) : Prop :=
  ∀ f ∈ moreFns.toArray,
    (∀ a ∈ f.typeArgs, a ∈ Lambda.LMonoTy.freeVars (Lambda.LMonoTy.mkArrow' f.output
      f.inputs.values)) ∧
    ∀ pc ∈ f.preconditions, ∀ a ∈ Lambda.annotTyVars pc.expr, a ∈ f.typeArgs

/-- **The bodies of the caller's functions hold no datatype value**: no constant of the body of a
    function of `moreFns` has a datatype value inside it (`LConst.hasData`). The rewrite loop
    folds calls on these bodies, so their constants can reach its output. Type checking rejects
    every constant holding a datatype value. -/
@[expose] def CallerFnBodiesNoData (moreFns : Lambda.Factory CoreLParams) : Prop :=
  ∀ f ∈ moreFns.toArray, ∀ b, f.body = some b →
    ∀ c ∈ Lambda.LExpr.getConsts b, c.hasData = Bool.false

end CallerTrust

/-- **What a front end must guarantee of the functions it supplies** (`moreFns`; trusted): the
    factory they extend Core's built-ins to, `F₀`,
    - evaluates as it denotes (`EvalSoundWF`: every concrete evaluator is sound);
    - brings in only its own operators (`OpsClosed`: every body mentions only functions of `F₀`,
      and every evaluator returns only operators of `F₀` or of its arguments);
    no function of `moreFns` mentions, in its signature, body, axioms or preconditions, a type
    constructor the pipeline's passes generate (`PipelineTyName`); every operator in the body,
    axioms and preconditions of a function of `moreFns` is annotated at an instance of its
    signature in `F₀` (`Lambda.OpsConsistent`); the preconditions of every function of `moreFns`
    mention only its formals and functions of `F₀` (`PrecondsScoped`); the body and axioms of
    every function of `moreFns` annotate each free variable with one type
    (`FuncFvarsAnnotatedOnce`); every constructor of `moreFns` has as output its type
    constructor applied to distinct type variables (`ConstrOutputShaped`); every concrete
    evaluator of `moreFns` commutes with substituting sorts for opaque types on well-typed calls
    (`Lambda.LFuncG.ConcreteEvalNatural`) or agrees with every model with standard maps
    (`EvaluatorSoundStd`), and commutes with renaming free variables
    (`EvaluatorFvarRenaming`, `Lambda.LFuncG.ConcreteEvalRenames`);
    every precondition of a function of `moreFns` is typed at its formals
    (`PrecondTypedAtFormals`); the body of every function of `moreFns` annotates each formal
    at its type (`FormalsAnnotatedAtType`); with `F₁` the factory `seqTotalize` makes of `F₀`
    (`SeqTotalize.totalizeFactory`), every function of `F₁` named like a function of `moreFns`
    mentions only functions of `F₁`, and in its measure only monomorphic ones (`FuncOpsMonoIn`),
    and so of every factory that finds every function of `F₁` under its name, so that
    monomorphization keeps it unchanged; every concrete evaluator of `moreFns` keeps operator
    annotations (`EvaluatorAnnotsKept`: every operator node of a result is one of its arguments'
    or names a monomorphic function of `F₀` at its signature), over every factory that finds
    every function of `F₀` under its name; the binder
    annotations of the preconditions of `moreFns` use type constructors Core registers, at their
    arity (`CallerPrecondsKnown`); and no function of `moreFns` is named like a copy
    monomorphization makes or a rank function (`NotGeneratedFuncName`). Every concrete evaluator
    of `F₀` returns, on arguments typed at an instance of its function's inputs, a result typed at
    that instance of its output (`Lambda.FactoryG.EvalWellTyped`, part of `EvalSoundWF`). `F₀` is
    ready for Simplify (`FactoryReady`) in every context whose registered types extend Core's.
    Every concrete evaluator of `moreFns` returns, on arguments whose datatype values name
    constructors of a factory, a result with the same property (`LFuncG.EvalKeepsCtorsIn`). The
    evaluators, bodies and axioms of `moreFns` do not read the names of operators outside any
    factory that finds every function of `F₀` under its name (`CallerDefsIgnoreFresh`). Every
    function of `moreFns` has its type parameters in its signature and annotates its
    preconditions over them (`CallerFnsOver`). No constant of the body of a function of
    `moreFns` holds a datatype value (`CallerFnBodiesNoData`). -/
@[expose] def CallerFunctionsTrusted (moreFns : Lambda.Factory CoreLParams) : Prop :=
  ∃ F₀, Core.Factory.addFactory moreFns = .ok F₀ ∧ Lambda.FactoryG.EvalSoundWF F₀ ∧
    Lambda.FactoryG.OpsClosed F₀ ∧ FactoryTyNamesClean moreFns ∧
    (∀ f ∈ moreFns.toArray, PrecondsScoped F₀ f) ∧
    (∀ f ∈ moreFns.toArray, FuncFvarsAnnotatedOnce f) ∧
    (∀ f ∈ moreFns.toArray, ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr),
      Lambda.OpsConsistent F₀ e) ∧
    (∀ f ∈ moreFns.toArray, ConstrOutputShaped f) ∧
    (∀ f ∈ moreFns.toArray,
      (f.ConcreteEvalNatural ∨ ∀ ce, f.concreteEval = some ce → EvaluatorSoundStd F₀ f ce) ∧
        f.ConcreteEvalRenames ∧ ∀ ce, f.concreteEval = some ce → EvaluatorFvarRenaming ce) ∧
    (∀ f ∈ moreFns.toArray, ∀ pc ∈ f.preconditions, PrecondTypedAtFormals f pc.expr) ∧
    (∀ f ∈ moreFns.toArray, FormalsAnnotatedAtType f) ∧
    (∀ (n : String) f, (moreFns[n]?).isSome →
      (Core.SeqTotalize.totalizeFactory F₀)[n]? = some f →
      ∀ F' : Lambda.Factory CoreLParams, (∀ (m : String) g,
        (Core.SeqTotalize.totalizeFactory F₀)[m]? = some g → F'[m]? = some g) →
      FuncOpsMonoIn F' f) ∧
    (∀ f ∈ moreFns.toArray, ∀ ce, f.concreteEval = some ce →
      ∀ F' : Lambda.Factory CoreLParams, (∀ (n : String) g, F₀[n]? = some g → F'[n]? = some g) →
      EvaluatorAnnotsKept F' ce) ∧
    CallerPrecondsKnown moreFns ∧
    (∀ f ∈ moreFns.toArray, NotGeneratedFuncName f.name.name) ∧
    (∀ C : Lambda.LContext CoreLParams, Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes →
      FactoryReady F₀ C) ∧
    (∀ f ∈ moreFns.toArray, Lambda.LFuncG.EvalKeepsCtorsIn f) ∧
    CallerDefsIgnoreFresh F₀ moreFns ∧ CallerFnsOver moreFns ∧ CallerFnBodiesNoData moreFns

/-- **Core's built-ins mention only Core's functions, and in their measures only monomorphic
    ones** (`FuncOpsMonoIn`; to prove, function by function; not trusted). -/
@[expose] def BuiltinOpsMonoObligation : Prop :=
  ∀ f ∈ Core.Factory.toArray, FuncOpsMonoIn Core.Factory f

/-- **Core's built-in evaluators keep operator annotations** (`EvaluatorAnnotsKept` over
    `Core.Factory`; to prove, function by function; not trusted). -/
@[expose] def BuiltinEvaluatorsAnnotsKeptObligation : Prop :=
  ∀ f ∈ Core.Factory.toArray, ∀ ce, f.concreteEval = some ce →
    EvaluatorAnnotsKept Core.Factory ce

/-- **Core's built-in evaluators and those of generated datatype functions commute with
    substituting sorts for opaque types on well-typed calls** (`Lambda.LFuncG.ConcreteEvalNatural`;
    proved, `builtinEvaluatorsNatural_holds`): every function of `Core.Factory`, and every
    function `genBlockFactory` generates for a datatype block no datatype of which is named like
    the type of functions (`Lambda.NoArrowDatatype`). -/
@[expose] def BuiltinEvaluatorsNaturalObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, f.ConcreteEvalNatural) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G → Lambda.NoArrowDatatype block →
    ∀ f ∈ G.toArray, f.ConcreteEvalNatural

/-- **`BuiltinEvaluatorsNaturalObligation` holds**, from `Core.Factory_concreteEvalNatural` and
    `Lambda.genBlockFactory_eval`. -/
theorem builtinEvaluatorsNatural_holds : BuiltinEvaluatorsNaturalObligation :=
  ⟨Core.Factory_concreteEvalNatural, fun _ _ hg hna f hf =>
    (Lambda.genBlockFactory_eval hg hna f hf).1⟩

/-- **Core's built-in evaluators and those of generated datatype functions commute with renaming
    free variables** (`Lambda.LFuncG.ConcreteEvalRenames`; proved,
    `builtinEvaluatorsRenames_holds`): every function of `Core.Factory`, and every function
    `genBlockFactory` generates for a datatype block no datatype of which is named like the type
    of functions (`Lambda.NoArrowDatatype`). -/
@[expose] def BuiltinEvaluatorsRenamesObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, f.ConcreteEvalRenames) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G → Lambda.NoArrowDatatype block →
    ∀ f ∈ G.toArray, f.ConcreteEvalRenames

/-- **`BuiltinEvaluatorsRenamesObligation` holds**, from `Core.Factory_concreteEvalRenames` and
    `Lambda.genBlockFactory_eval`. -/
theorem builtinEvaluatorsRenames_holds : BuiltinEvaluatorsRenamesObligation :=
  ⟨Core.Factory_concreteEvalRenames, fun _ _ hg hna f hf =>
    (Lambda.genBlockFactory_eval hg hna f hf).2.1⟩

/-- **The bodies of Core's built-ins and of generated datatype functions annotate each formal at
    its type** (to prove, function by function; not trusted). -/
@[expose] def BuiltinFormalsAnnotatedObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, FormalsAnnotatedAtType f) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G → ∀ f ∈ G.toArray,
      FormalsAnnotatedAtType f

/-- **The bodies, axioms and preconditions of Core's built-ins annotate their operators at
    instances of their signatures in `Core.Factory`** (to prove, function by function; not
    trusted). -/
@[expose] def BuiltinOpsConsistentObligation : Prop :=
  ∀ f ∈ Core.Factory.toArray, ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr),
    Lambda.OpsConsistent Core.Factory e

/-- **The preconditions of Core's built-ins and of generated datatype functions are typed at
    their formals** (`PrecondTypedAtFormals`; to prove, function by function; not trusted). -/
@[expose] def BuiltinPrecondsTypedObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, ∀ pc ∈ f.preconditions, PrecondTypedAtFormals f pc.expr) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G →
    ∀ f ∈ G.toArray, ∀ pc ∈ f.preconditions, PrecondTypedAtFormals f pc.expr

/-- **Core's built-in evaluators and those of generated datatype functions commute with renaming
    free variables** (to prove, function by function; not trusted). -/
@[expose] def BuiltinEvaluatorsFvarRenamingObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, ∀ ce, f.concreteEval = some ce → EvaluatorFvarRenaming ce) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G →
    ∀ f ∈ G.toArray, ∀ ce, f.concreteEval = some ce → EvaluatorFvarRenaming ce

/-- **The constructors of Core's built-ins and of generated datatype functions have as output
    their type constructor applied to distinct type variables**, for blocks whose datatypes have
    distinct type parameters (`BlockTypeArgsNodup`) (to prove; not trusted). -/
@[expose] def BuiltinConstrOutputShapedObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, ConstrOutputShaped f) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G, BlockTypeArgsNodup block →
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G → ∀ f ∈ G.toArray,
      ConstrOutputShaped f

/-- **The preconditions of Core's built-ins and of generated datatype functions are scoped**
    (to prove, function by function; not trusted): every function of `Core.Factory` has its
    preconditions scoped in `Core.Factory`, and every function `genBlockFactory` generates for a
    datatype block has them scoped in the generated functions with Core's
    (`PrecondsScoped`). -/
@[expose] def BuiltinPrecondsScopedObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, PrecondsScoped Core.Factory f) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G F,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G →
    Core.Factory.addFactory G = .ok F → ∀ f ∈ G.toArray, PrecondsScoped F f

/-- **The bodies and axioms of Core's built-ins and of generated datatype functions annotate
    each free variable with one type** (to prove, function by function; not trusted). -/
@[expose] def BuiltinFvarsAnnotatedOnceObligation : Prop :=
  (∀ f ∈ Core.Factory.toArray, FuncFvarsAnnotatedOnce f) ∧
  ∀ (block : Lambda.MutualDatatype Unit) G,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G → ∀ f ∈ G.toArray,
      FuncFvarsAnnotatedOnce f

/-- **Core's built-ins are ready for Simplify** (`FactoryReady`) in every context whose
    registered types extend Core's (to prove, function by function; not trusted). -/
@[expose] def BuiltinFactoryReadyObligation : Prop :=
  ∀ C : Lambda.LContext CoreLParams, Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes →
    FactoryReady Core.Factory C

/-- **Without caller functions the caller trust holds of Core's built-ins**: every clause of
    `CallerFunctionsTrusted` about the functions of `moreFns` is vacuous for the empty factory,
    and those about the start factory, Core's built-ins, are `factory_evalSoundWF`,
    `factory_opsClosed` and `BuiltinFactoryReadyObligation`. -/
theorem callerFunctionsTrusted_default (h : BuiltinFactoryReadyObligation) :
    CallerFunctionsTrusted Lambda.FactoryG.default := by
  refine ⟨Core.Factory, addFactory_default, factory_evalSoundWF, factory_opsClosed,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun n _ hn => absurd ((Lambda.FactoryG.mem_iff_getElem?_isSome _ n).2 hn)
      (Lambda.FactoryG.default_empty n),
    ?_, ?_, ?_, h, ?_, fun _ _ => ?_, ?_, ?_⟩
  all_goals exact fun f hf => absurd hf (Array.not_mem_empty f)

/-- **Every polymorphic procedure is well typed at every ground instance**: for every procedure
    with type parameters and every list of ground monotypes it instantiates at
    (`Procedure.instantiateTypes`), the contract-wrapped structured body of the instance is well
    typed under the instance's parameter types. `Statements.WellTyped` asks ground types, so the
    polymorphic body itself is not stated; `genOpaqueTypeParams` replaces the type variables by
    fresh opaque types, which are ground, and its output's typing (`MonoBodiesTyped`) is this
    fact at those types. Carried up to `genOpaqueTypeParams`. -/
@[expose] def PolyBodiesTyped (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] →
    ∀ tys qi, q.instantiateTypes tys = some qi →
      (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) →
      ∀ body opq, qi.body = .structured body opq →
        Statements.WellTyped (fun x => Imperative.WP.Tys.get? qi.paramTys x)
          (qi.contractWrapped body)

/-- The functions a declaration generates for a datatype block. -/
@[expose] def dtFns : Decl → List (Lambda.LFunc CoreLParams)
  | .type (.data block) _ =>
    match Lambda.genBlockFactory (T := CoreLParams) block with
    | .ok fs => fs.toArray.toList
    | .error _ => []
  | _ => []

/-- **No program function is named like a function generated for a datatype of the
    program.** -/
@[expose] def FuncNamesNotDatatype (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ g ∈ p.decls.flatMap dtFns, g.name.name ≠ f.name.name

/-- **No datatype of the program is named like a type Core registers** (`Core.KnownTypes`). Type
    checking refuses a datatype named like a type its context knows (`LContext.addMutualBlock`),
    and that context registers Core's types; the later phases rename no datatype. -/
@[expose] def DatatypesApartKnown (p : Program) : Prop :=
  ∀ block md, Decl.type (.data block) md ∈ p.decls → ∀ dt ∈ block, dt.name ∉ Core.KnownTypes

/-- **The functions generated for the program's datatypes have distinct names, none of them a
    name of the state's factory**: the constructors, testers, destructors and other functions
    generated for all the program's datatype blocks are pairwise named apart, and apart from the
    functions of the state's factory. Type checking gives it, as it adds the functions generated
    for each block to a function table that holds the state's factory and the functions before
    them, refusing every name already there. -/
@[expose] def DatatypeFnsApart (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ((p.decls.flatMap dtFns).map (·.name.name)).Nodup ∧
    ∀ g ∈ p.decls.flatMap dtFns, s.factory[g.name.name]? = none

/-- **`F'` adds no constructor to a datatype of `F`**: every constructor of `F'` whose output, at
    some instance of its type variables, is a datatype sort of `F` is a constructor of `F`. -/
@[expose] def ConstrSortsKept (F F' : Lambda.Factory CoreLParams) : Prop :=
  ∀ f ∈ F'.toArray, f.isConstr = Bool.true → ∀ vt,
    F.IsDatatypeSort (Lambda.LMonoTy.substTyVars vt f.output) → f ∈ F.toArray

/-- **The contract of a procedure is typed as declared**: it has one type per parameter name;
    each precondition is Boolean, its type parameters free type variables, and annotates each
    free variable as a parameter of that type; each postcondition likewise, its free variables
    parameters or `old` snapshots of in-out parameters. -/
@[expose] def ContractTyped (q : Procedure) : Prop :=
  (∀ x t t', (x, t) ∈ q.header.inputs.toList ++ q.header.outputs.toList →
    (x, t') ∈ q.header.inputs.toList ++ q.header.outputs.toList → t = t') ∧
  (∀ e ∈ q.spec.preconditions.values.map (·.expr), Lambda.LExpr.HasTypeA [] e .bool ∧
    ∀ x τ?, (x, τ?) ∈ Lambda.LExpr.freeVars e → ∃ τ, τ? = some τ ∧
      (x, τ) ∈ q.header.inputs.toList ++ q.header.outputs.toList) ∧
  ∀ e ∈ q.spec.postconditions.values.map (·.expr), Lambda.LExpr.HasTypeA [] e .bool ∧
    ∀ x τ?, (x, τ?) ∈ Lambda.LExpr.freeVars e → ∃ τ, τ? = some τ ∧
      ((x, τ) ∈ q.header.inputs.toList ++ q.header.outputs.toList ∨
        ∃ g ∈ q.header.getInoutParams.toList, x = CoreIdent.mkOld g.1.name ∧ g.2 = τ)

/-- **The expressions a statement evaluates before its body**: the expressions of
    `Statement.collectExprs` outside the statement's nested statement lists, that is, the right-hand
    side or condition of a command, the in-arguments of a call, the condition of an `ite`, and
    the guard, measure and invariants of a loop. An in-out argument of a call is a variable, not
    an expression: it is left out. -/
@[expose] def headExprs : Statement → List Expression.Expr
  | .cmd c => Statement.collectExprs (.cmd c)
  | .ite c _ _ _ => c.toList
  | .loop g m inv _ _ => g.toList ++ m.toList ++ inv.map (·.2)
  | _ => []

/-- Every expression of the statements `ss`, at every depth (`Statements.allExprs`), satisfies
    `A`. -/
@[expose] def ExprsSat (A : Expression.Expr → Prop) (ss : List Statement) : Prop :=
  ∀ e ∈ Statements.allExprs ss, A e

/-- An expression mentions only variables of `X` and type variables of `A`. -/
@[expose] def ExprOk (X : Expression.Ident → Prop) (A : String → Prop) (e : Expression.Expr) :
    Prop :=
  (∀ p ∈ e.freeVars, X p.1) ∧ ∀ a ∈ Lambda.annotTyVars e, A a

/-- **A body reads only `X` and `A`**: every expression of it is `ExprOk`, and every variable it
    assigns is in `X`. -/
@[expose] def StmtsOk (X : Expression.Ident → Prop) (A : String → Prop) (ss : List Statement) :
    Prop :=
  (∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, ExprOk X A e) ∧
    ∀ c ∈ stmtsCmds ss, ∀ x e md, c = .cmd (.set x e md) → X x

/-- A declared type that is a monotype. -/
@[expose] def MonoDecl (ty : Lambda.LTy) : Prop := ∃ τ, ty = .forAll [] τ

/-- The names of the total twins `seqTotalize` replaces the checked sequence operations by. -/
@[expose] def twinNames : List String :=
  ["Sequence.select!", "Sequence.update!", "Sequence.take!", "Sequence.drop!"]

/-- The names of the operators `insertLoopInvariantAsserts` inserts into loop checks. The proof
    that its output is typed by the type checker's rules uses a context that maps these names to
    a function of type `∀ a. a` (`univCtx`, in `InsertLoopPolyReady`), so a constructor under one
    of these names would leave a datatype value naming it without a constructor
    (`TypeSpec.ScopesAnnotAgree.ctorsKnown`). For example, a datatype `D { Bool.Not(x : bool) }`
    built through the API is excluded by `InsertLoopPhaseFacts.PolyBodiesIntKnown`. -/
@[expose] def loopCheckOpNames : List String := ["Int.Lt", "Bool.Not"]

/-- **The polymorphic procedures are typed by the type checker's rules**: for every procedure
    `q` with type parameters and its structured body `ss`, `ss` is typed
    (`TypeSpec.StatementsWellTyped`) from scopes that declare exactly the parameters of `q` at the
    types `Procedure.paramTys` records; it reads only the parameters of `q` and the variables it
    declares (`StmtsOk`); the annotations of its free variables agree with the parameter types
    (`Block.fvarTypesWellAnnotated`); it declares its variables at monotypes over the type
    parameters; and `q` declares at monotypes (`Procedure.initTypesMono`). The context `C` the
    body is typed from registers every type Core registers (`Lambda.KnownTypesExtends`) and has
    no constructor under a name of `twinNames` or `loopCheckOpNames`. Type checking establishes
    it (`ProgramWellTyped.procWellTyped`, `calleesTyVarsScoped`; the type checker's context
    registers Core's built-in types, and its function table holds Core's factory, in which these
    names are operators, not constructors). Carried up to `genOpaqueTypeParams`.

    The condition on `C` is needed because `seqTotalize` types its output in a context that maps
    the names of `twinNames` to a function of type `∀ a. a`, and every datatype value must name
    a constructor of the context (`TypeSpec.ScopesAnnotAgree.ctorsKnown`), so a constructor
    under a name of `twinNames` would leave no typing after totalization. For example, with a
    datatype `D { Sequence.select!(x : int) }` built through the API, a polymorphic procedure
    asserting `Sequence.select(s, 0) == 0 && v == v`, with `v` the datatype value
    `Sequence.select!(1)`, has a typed body, but after `seqTotalize` one function entry
    `Sequence.select!` would have to be both the twin of `Sequence.select` and the constructor
    of `v`. -/
structure PolyBodiesTypeSpec (p : Program) : Prop where
  typed : ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] → ∀ ss o,
    q.body = .structured ss o →
    (∃ (P : Program) (C : Lambda.LContext CoreLParams) (ts ts' : TypeSpec.TypeScopes),
      TypeSpec.StatementsWellTyped P C ts [] ss ts' ∧
        (∀ x, ts.find? x = Imperative.WP.Tys.get? q.paramTys x) ∧
        Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes ∧
        (∀ n ∈ twinNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) ∧
        ∀ n ∈ loopCheckOpNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) ∧
    StmtsOk (fun x => (Imperative.WP.Tys.get? q.paramTys x).isSome ∨
      x ∈ Block.definedVars ss false) (fun _ => True) ss ∧
    Block.fvarTypesWellAnnotated (fun x => Imperative.WP.Tys.get? q.paramTys x) ss
  declTys : ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] → ∀ ss o,
    q.body = .structured ss o →
    Statements.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ ∧
      ∀ a ∈ Lambda.LMonoTy.freeVars τ, a ∈ q.header.typeArgs) ss
  mono : ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] →
    q.initTypesMono = Bool.true ∧
      ∀ ss o, q.body = .structured ss o → Statements.AllDeclTys MonoDecl ss

/-- **The concrete evaluators of `F` return operator-consistent results at the calls Simplify
    makes.** Simplify folds by `LExpr.eval`, which calls the evaluator of the function an
    operator node `.op m o ty` names with that node's own annotation `ty` as the operator type and
    the node's arguments; in the operator-consistent terms Simplify evaluates, that node is
    operator-consistent (`ty` an instance of the function's signature) and so are its arguments.
    At every such call the result is operator-consistent. A call with an operator type the node
    does not carry, such as an unannotated call of the eliminator of a recursive datatype, whose
    result holds an unannotated recursive call, is not one Simplify makes. -/
@[expose] def EvalOpsConsistentAtCalls (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ m (o : CoreIdent) (ty : Option Lambda.LMonoTy) fn ceval md args r,
    F[o.name]? = some fn → fn.concreteEval = some ceval →
    Lambda.OpsConsistent F (Lambda.LExpr.op m o ty : Expression.Expr) →
    ceval md ty args = some r → (∀ a ∈ args, Lambda.OpsConsistent F a) → Lambda.OpsConsistent F r

/-- **The concrete evaluators of `F` return typed results at the calls Simplify makes**: called at
    an instance of its function's type, on operator-consistent arguments typed at the instantiated
    inputs, an evaluator returns a result typed at the instantiated output
    (`Lambda.FactoryG.EvalWellTyped`, asked only on operator-consistent arguments, as
    `EvalOpsConsistentAtCalls` asks). An argument whose operator is annotated at a type that is no
    instance of its signature, such as a constructor applied at the wrong type, which a
    generated destructor matches by name only, is not one Simplify passes. -/
@[expose] def EvalWellTypedAtCalls (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ ceval, (F[f]).concreteEval = some ceval →
    ∀ md (args : List Expression.Expr) result (tySubst : Lambda.Subst),
      ceval md (some ((F[f]).instTy tySubst)) args = some result →
      (∀ a ∈ args, Lambda.OpsConsistent F a) →
      List.Rel₂ (Lambda.LExpr.HasTypeA []) args
        ((F[f]).inputs.map Prod.snd |>.map (Lambda.LMonoTy.subst tySubst)) →
      Lambda.LExpr.HasTypeA [] result (Lambda.LMonoTy.subst tySubst (F[f]).output)

/-- **Simplify's factory evaluates as it denotes, at the calls Simplify makes**: the conditions
    of `Lambda.FactoryG.EvalSoundWF` (the factory and a type factory are well formed, bodies and
    evaluators keep typing and free-variable annotations, bodies keep operator annotations), with
    the typing and the operator consistency of the evaluators' results asked only at the calls
    Simplify makes (`EvalWellTypedAtCalls`, `EvalOpsConsistentAtCalls`). -/
structure SimplifyEvalSoundWF (F : Lambda.Factory CoreLParams) : Prop where
  wf : ∃ tf, Lambda.FactoryG.WF F tf
  wt : Lambda.FactoryG.WellTyped F
  evalWt : EvalWellTypedAtCalls F
  bodyOps : ∀ (f : String), (hf : f ∈ F) → ∀ body callee args S, (F[f]).body = some body →
    (F[f]).computeTypeSubst callee args = some S →
    Lambda.OpsConsistent F (body.applyTypeSubst S)
  evalOps : EvalOpsConsistentAtCalls F
  bodyAnnot : ∀ (tyMap : Map CoreIdent Lambda.LMonoTy) (f : String), (hf : f ∈ F) →
    ∀ body S (args : List Expression.Expr), (F[f]).body = some body →
    args.length = (F[f]).inputs.length → (∀ a ∈ args, Lambda.fvars_annotated_by tyMap a) →
    Lambda.fvars_annotated_by tyMap
      (Lambda.LExpr.substFvarsLifting (body.applyTypeSubst S) ((F[f]).inputs.keys.zip args))
  evalAnnot : ∀ (tyMap : Map CoreIdent Lambda.LMonoTy) (f : String), (hf : f ∈ F) →
    ∀ ceval md opTy args result, (F[f]).concreteEval = some ceval →
    .some result = ceval md opTy args → (∀ a ∈ args, Lambda.fvars_annotated_by tyMap a) →
    Lambda.fvars_annotated_by tyMap result

/-- **What Simplify needs, at every instance**: in every state with the factory of `s`,
    Simplify's factory of `p` evaluates as it denotes at the calls Simplify makes
    (`SimplifyEvalSoundWF`), the structured body of every procedure
    without type parameters is `Simplify.Block.exprsOKIn` over it under its parameters' types,
    and so is the structured body of every instance of a polymorphic procedure at ground types
    under the instance's. `SimplifyReady`, stated so that it holds before `genOpaqueTypeParams`. -/
@[expose] def SimplifyReadyAtInstances (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ t : Transform.CoreTransformState, t.factory = s.factory →
    ∀ F t₁, (Core.Simplify.programFactory p).run t = (.ok F, t₁) →
      SimplifyEvalSoundWF F ∧
      (∀ q md ss opq, Decl.proc q md ∈ p.decls → q.header.typeArgs = [] →
        q.body = .structured ss opq →
        Core.Simplify.Block.exprsOKIn F (fun x => q.paramTys.lookup x) ss) ∧
      (∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] →
        ∀ tys qi, q.instantiateTypes tys = some qi →
          (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) →
          ∀ ss opq, qi.body = .structured ss opq →
            Core.Simplify.Block.exprsOKIn F (fun x => qi.paramTys.lookup x) ss)

/-- **The facts `genOpaqueTypeParams` reads of the polymorphic procedures**, from type checking
    up to its input: their bodies are typed by the type checker's rules (`PolyBodiesTypeSpec`),
    and what Simplify needs holds at every instance (`SimplifyReadyAtInstances`). -/
structure PolyReady (s : Transform.CoreTransformState) (p : Program) : Prop where
  typeSpec : PolyBodiesTypeSpec p
  simplifyReady : SimplifyReadyAtInstances s p

/-- The expressions a declaration assumes: an axiom's formula, a `distinct` declaration's
    expressions. -/
@[expose] def assumedExprs : Decl → List Expression.Expr
  | .ax a _ => [a.e]
  | .distinct _ es _ => es
  | _ => []

/-- `d` is no procedure with a CFG body. -/
@[expose] def NotCfgProc (d : Decl) : Prop :=
  ∀ q md, d = Decl.proc q md → q.body.isCfg = Bool.false

/-- **What precondition elimination and `seqTotalize` read of their input**, from type checking
    to `seqTotalize`'s input, beyond `ScopedAnnotated` and `OpsAnnotated`. Program expressions are
    stated for the declarations other than procedures with a CFG body, for which type checking has
    no specification and which `assertNoCFGBodies` refuses.
    - Every operator of every contract clause of every procedure, abstract ones included, is a
      function of the state's factory or of a declaration before the procedure
      (`contractOpsScoped`).
    - Every expression carries a type on each operator, free variable and binder (`exprsAnnotB`),
      and annotates every operator at an instance of its signature in the runtime factory of all
      declarations (`exprsOpsConsistent`).
    - The body, axioms and preconditions of every function of the runtime factory of every prefix
      of the declarations annotate their operators at instances of their signatures in that
      factory (`funcOpsConsistent`); that factory is well formed (`runtimeFactoryWF`).
    - Every datatype block's generated functions add to Core's built-ins (`datatypesAdd`).
    - The contract-wrapped body of every procedure without type parameters is well typed under its
      parameter types (`monoBodiesParamTyped`), and every head expression of the body of every
      ground instance of every procedure is typed (`bodyHeadsTyped`). -/
structure CallFreeReady (s : Transform.CoreTransformState) (p : Program) : Prop where
  contractOpsScoped : ∀ q md, Decl.proc q md ∈ p.decls →
    ∀ e ∈ q.spec.preconditions.values.map (·.expr) ++ q.spec.postconditions.values.map (·.expr),
      ∀ o ∈ Lambda.LExpr.getOps e,
        ((runtimeFactoryOf s.factory (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome
  exprsAnnotB : ∀ d ∈ p.decls, NotCfgProc d →
    ∀ e ∈ Statements.allExprs d.statements ++ d.ownExprs, annotB e = Bool.true
  exprsOpsConsistent : ∀ d ∈ p.decls, NotCfgProc d →
    ∀ e ∈ Statements.allExprs d.statements ++ d.ownExprs,
      Lambda.OpsConsistent (runtimeFactoryOf s.factory p.decls) e
  funcOpsConsistent : ∀ k, ∀ f ∈ (runtimeFactoryOf s.factory (p.decls.take k)).toArray,
    ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr),
      Lambda.OpsConsistent (runtimeFactoryOf s.factory (p.decls.take k)) e
  runtimeFactoryWF : ∀ k, Lambda.FactoryWF (runtimeFactoryOf s.factory (p.decls.take k))
  datatypesAdd : ∀ block md, Decl.type (.data block) md ∈ p.decls → ∀ G,
    Lambda.genBlockFactory (T := CoreLParams) block = .ok G →
      ∃ F, Core.Factory.addFactory G = .ok F
  monoBodiesParamTyped : ∀ q md body opq, Decl.proc q md ∈ p.decls → q.header.typeArgs = [] →
    q.body = .structured body opq →
    Statements.WellTyped (fun x => Imperative.WP.Tys.get? q.paramTys x) (q.contractWrapped body)
  bodyHeadsTyped : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi body opq,
    q.instantiateTypes tys = some qi →
    (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) → qi.body = .structured body opq →
    ExprsSat (fun x => ∃ ty, Expression.Typed x ty) body

/-! ## Facts of the type-checked program and of the written program -/

section CheckedFacts

open Lambda Core.Logic

/-- **No type the program declares is named like an opaque type `genOpaqueTypeParams`
    generates** (`GenOpaqueTypeParams.IsOpq`). -/
@[expose] def TypeNamesNotOpaque (p : Program) : Prop :=
  ∀ n ∈ TypeSpec.programNamesOfKind p .type, GenOpaqueTypeParams.IsOpq n.name = Bool.false

/-- **No name of the program is named like a name the pipeline generates** (front-end trust about
    the written program): no declared type is named like a generated opaque type
    (`TypeNamesNotOpaque`). The concrete syntax admits such names. -/
@[expose] def ProgramNamesNotGenerated (p : Program) : Prop :=
  TypeNamesNotOpaque p

/-- **A procedure the metadata marks as a generated well-formedness procedure calls nothing.**
    The filter keeps such a procedure with the needed procedure that lists it, without its
    callees. Only precondition elimination, which runs after the first filter, marks procedures
    (`Procedure.wfProcField`), and its procedures call nothing; type checking does not read the
    mark, so on the type-checked program it is a fact of the input. -/
@[expose] def MarkedProcsCallFree (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → Procedure.isMarkedWFProc md = Bool.true → q.callSites = []

/-- **The declarations of `p` from position `i` to position `j` are procedures of one procedure
    block**: each of them is a procedure whose metadata carries one block tag
    (`Decl.procBlockTag?`, `Procedure.blockField`). The members of a block read the same
    functions, axioms and `distinct` declarations, those placed before the block. -/
@[expose] def ProcBlockSpans (p : Program) (i j : Nat) : Prop :=
  ∃ t, ∀ k, i ≤ k → k ≤ j → (p.decls[k]?.bind Decl.procBlockTag?) = some t

/-- **Every procedure is declared after each procedure it calls, other than itself, or in one
    procedure block with it.** A call is replaced by its callee's contract, which is read over
    the declarations before the callee; at the caller, it is read over the declarations before
    the caller. When the callee comes later outside the caller's block, its contract can name a
    function or type declared between the two. The verification conditions read every
    declaration, so they can hold while the contract of the caller, read over the declarations
    before it, fails: in
    `procedure Q(){call R();}; function g():bool { true }; procedure R() spec{requires g();}{};`
    the verifier proves `R`'s precondition at the call from `g`'s body, while over the
    declarations before `Q` the function `g` is uninterpreted and the precondition can fail.
    Every procedure of `p` named like the callee is placed before the caller, or the
    declarations from the caller to it are procedures of one procedure block (`ProcBlockSpans`),
    whose members read the same declarations. The type checker rejects every other call, so a
    program `Program.checkProcedureScope` accepts with distinct procedure names meets it
    (`checkProcedureScope_calleesDeclaredBefore`), and so does the written program of a
    type-checking run (`typeCheckPhase_calleesDeclaredBefore_input`); type checking keeps it
    (`typeCheckPhase_calleesDeclaredBefore`), and so do the phases before `callElim`
    (`CalleesDeclaredBeforeKeptObligation`). -/
@[expose] def CalleesDeclaredBefore (p : Program) : Prop :=
  ∀ (i : Nat) q md, p.decls[i]? = some (Decl.proc q md) → ∀ n ∈ q.calledProcedureNames,
    n ≠ q.header.name.name → ∀ j q' md', p.decls[j]? = some (Decl.proc q' md') →
      q'.header.name.name = n → j < i ∨ ProcBlockSpans p i j

/-- **The call graph the state caches, if any, has the program's callee closures**: every name
    the callee closure of a list of names in the cached graph holds is one the closure in the
    program's call graph (`Program.toProcedureCG`) holds, and conversely; and every callee of a
    key of the cached graph is itself a key. The closure walk stops after as many names as the
    graph has keys, so on a graph with a callee that is not a key the closures depend on the
    number of keys. The first procedure filter reads the cached graph when there is one and
    caches the graph of its output. -/
@[expose] def CallGraphCached (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ cg, s.cachedAnalyses.callGraph = some cg →
    (∀ (ts : List String) (n : String),
      n ∈ cg.getAllCalleesClosure ts ↔ n ∈ p.toProcedureCG.getAllCalleesClosure ts) ∧
    ∀ (k c : String), c ∈ cg.getCallees k → cg.callees.contains c = Bool.true

/-- **Every structured body is typed by the type checker's rules against the program**: for
    every procedure `q` of `p`, polymorphic or not, its structured body `ss` is typed
    (`TypeSpec.StatementsWellTyped`) against `p` itself, so that each call it makes is typed at
    the procedure `p` finds under the callee's name, from scopes that give each name the type
    `Procedure.paramTys` records for it. Type checking establishes it
    (`ProgramWellTyped.procWellTyped`). -/
@[expose] def BodiesTypeSpecAt (p : Program) : Prop :=
  ∀ q md ss o, Decl.proc q md ∈ p.decls → q.body = .structured ss o →
    ∃ (C : Lambda.LContext CoreLParams) (ts ts' : TypeSpec.TypeScopes),
      TypeSpec.StatementsWellTyped p C ts [] ss ts' ∧
        ∀ x, ts.find? x = Imperative.WP.Tys.get? q.paramTys x

/-- **The procedures without type parameters have ground signatures and ground annotations**: no
    type variable in the types of their parameters, and none in the declared types of the locals,
    the type arguments stored on calls and the annotations of the expressions of their
    structured bodies. -/
@[expose] def MonoProcsGround (p : Program) : Prop :=
  ∀ q md ss o, Decl.proc q md ∈ p.decls → q.header.typeArgs = [] →
    q.body = .structured ss o →
    (∀ v, v ∈ LMonoTys.freeVars q.header.inputs.values ++
      LMonoTys.freeVars q.header.outputs.values → False) ∧
    stmtsCollect Lambda.annotTyVars LMonoTy.freeVars ss = []

namespace PrecondElimFacts

/-- **Every contract-wrapped body of every instance of every procedure passes the def-use
    check** for some set of defined names: type checking refuses to declare a variable already in
    scope. -/
@[expose] def BodiesDefUseFact (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi body opq, q.instantiateTypes tys = some qi →
    qi.body = .structured body opq →
    ∃ D, Block.defUseWellFormed D (fun _ => Bool.true) (qi.contractWrapped body) = Bool.true

/-- **The preconditions of every procedure mention only its entry scope**: its parameters and
    the `old` snapshots of its in-out parameters, as type checking checks them there. -/
@[expose] def PreScopedFact (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → ∀ lc ∈ q.spec.preconditions.toList,
    ∀ x ∈ HasFvars.getFvars (P := Expression) lc.2.expr, x ∈ q.entryScope

/-- **The body of every function mentions only its formals**, as type checking checks it under
    them. -/
@[expose] def FuncBodiesScopedFact (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ b, f.body = some b →
    ∀ x ∈ LExpr.freeVars b, x.1 ∈ f.inputs.map (·.1)

/-- **The parameters of every procedure are ground at every instance and none is named with the
    `old ` prefix**: the type checker checks every parameter type under the procedure's type
    parameters, and a parameter name with the prefix of the names of `old` snapshots is not an
    identifier of the source language. -/
@[expose] def ParamsGroundFact (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → ∀ x ∈ q.header.inputs.toList ++ q.header.outputs.toList,
    ¬ "old ".toList <+: x.1.name.toList ∧
    (q.header.typeArgs = [] → (LMonoTy.subst Subst.empty x.2).IsGround) ∧
    ∀ ms : List LMonoTy, ms.length = q.header.typeArgs.length → (∀ m ∈ ms, m.IsGround) →
      (LMonoTy.subst (Strata.Util.HMaps.ofScopes [q.header.typeArgs.zip ms]) x.2).IsGround

end PrecondElimFacts

namespace TermCheckFacts

/-- The datatype blocks the declarations `ds` declare. -/
@[expose] def dataBlocks (ds : List Decl) : List (MutualDatatype Unit) :=
  ds.filterMap fun
    | .type (.data b) _ => some b
    | _ => none

/-- The datatype names of a list of blocks. -/
@[expose] def blockNames (bs : List (MutualDatatype Unit)) : List String :=
  bs.flatMap fun b => b.map (·.name)

/-- **The rank functions of the datatypes of the blocks `bs`**, as `termCheck` declares them. -/
@[expose] def RankFns (bs : List (MutualDatatype Unit)) (g : LFunc CoreLParams) : Prop :=
  ∃ b ∈ bs, ∃ dt ∈ b, g = LFuncDefined.toLFunc (mkAdtRankFunc (T := CoreLParams) dt).toFunc

/-- **The constructors and testers of the datatypes of `p` are resolved to the functions generated
    for them**: the state's factory has no function of their names, and the runtime factory of
    `p`'s declarations resolves each constructor to `constrFunc` and each tester to
    `testerFunc`. -/
@[expose] def DtOpsResolvedFact (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ blk ∈ dataBlocks p.decls, ∀ dt ∈ blk, ∀ c ∈ dt.constrs,
    s.factory[c.name.name]? = none ∧ s.factory[c.testerName]? = none ∧
    (runtimeFactoryOf s.factory p.decls)[c.name.name]? = some (constrFunc (T := CoreLParams) c dt) ∧
    (runtimeFactoryOf s.factory p.decls)[c.testerName]? =
      some (testerFunc (T := CoreLParams) blk dt c default)

end TermCheckFacts

/-- **The datatype names of the program are distinct**, as type checking refuses a datatype
    named like a known type. -/
@[expose] def DatatypeNamesNodup (p : Program) : Prop :=
  (TermCheckFacts.blockNames (TermCheckFacts.dataBlocks p.decls)).Nodup

/-- **The type parameters of every datatype of the program are distinct and allowed names.** -/
@[expose] def DataParamsWF (p : Program) : Prop :=
  ∀ b ∈ TermCheckFacts.dataBlocks p.decls, ∀ dt ∈ b,
    dt.typeArgs.Nodup ∧ ∀ v ∈ dt.typeArgs, isAllowedName v = Bool.true

/-- **The rank function of every datatype of the program is well formed** (`LFuncWF`). -/
@[expose] def RankFnsWF (p : Program) : Prop :=
  ∀ g, TermCheckFacts.RankFns (TermCheckFacts.dataBlocks p.decls) g → LFuncWF g

/-- **The operators of every axiom, lemma and `distinct` declaration are declared before it**:
    each is a function of the runtime factory over the state's factory of the declarations before
    it. -/
@[expose] def PropOpsDeclared (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ i d, p.decls[i]? = some d → (d.kind = .ax ∨ d.kind = .lemma ∨ d.kind = .distinct) →
    ∀ e ∈ d.ownExprs, ∀ op ∈ Lambda.LExpr.getOps e,
      ((runtimeFactoryOf s.factory (p.decls.take i))[op.name]?).isSome

/-- **The operators of every function measure are declared** (type checking, `checkMeasure`):
    every operator the measure of a function of a declaration mentions is a function of the
    runtime factory over the state's factory of the declarations up to and including that one. -/
@[expose] def FuncMeasureOpsDeclared (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ i d, p.decls[i]? = some d → ∀ f ∈ d.funcs, ∀ m, f.measure = some m →
    ∀ o ∈ Lambda.LExpr.getOps m,
      ((runtimeFactoryOf s.factory (p.decls.take (i + 1)))[o.name]?).isSome

/-- **Every loop measure of the structured body of every ground instance of every procedure is
    an integer expression**, as the type checker requires of every measure. -/
@[expose] def MeasuresTyped (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
    (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) →
    ∀ body opq, qi.body = .structured body opq →
      ∀ me ∈ Block.measures body, Expression.Typed me HasInt.intTy

/-- **The measure of every function of `p` that is not a bare formal is an integer over its
    formals**: Boolean typing at `int` in the empty context, every formal annotated at its type,
    and every free variable a formal. -/
@[expose] def FuncMeasuresTypedFact (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ m, f.measure = some m → (∀ md x ty, m ≠ .read md x ty) →
    LExpr.HasTypeA [] m .int ∧ fvars_annotated_by (T := CoreLParams) f.inputs m ∧
      ∀ q ∈ LExpr.freeVars m, q.1 ∈ f.inputs.keys

/-- **A parameter of a function of `p` whose type is a datatype of `p` applies it to as many types
    as the datatype has type parameters.** -/
@[expose] def FuncParamArityFact (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ x n targs,
    (x, LMonoTy.tcons n targs) ∈ f.inputs.toList → ∀ blk ∈ TermCheckFacts.dataBlocks p.decls,
      ∀ dt ∈ blk, dt.name = n → targs.length = dt.typeArgs.length

/-- **The operators of every contract clause are annotated as the table before the procedure
    says**: each operator of each `requires` and `ensures` clause of every procedure is annotated
    at an instance of its signature in the runtime factory of the declarations before the
    procedure (`Lambda.OpsConsistent`). -/
@[expose] def ContractOpsBefore (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls →
    ∀ e ∈ q.spec.preconditions.values.map (·.expr) ++
      q.spec.postconditions.values.map (·.expr),
      OpsConsistent (runtimeFactoryOf s.factory (p.declsBeforeProcedure q.header.name.name)) e

/-- **The operators of every contract clause are annotated as the program's functions say**:
    each operator of each `requires` and `ensures` clause of every procedure is annotated at an
    instance of its signature in the runtime factory of all the declarations. -/
@[expose] def ContractOpsAnnotated (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls →
    ∀ e ∈ q.spec.preconditions.values.map (·.expr) ++
      q.spec.postconditions.values.map (·.expr),
      OpsConsistent (runtimeFactoryOf s.factory p.decls) e

/-- **The preconditions of a procedure type check as `bool`** (extra fact): the type checker
    checks every precondition against `bool` (`Procedure.typeCheckCore`), also for a procedure
    with type parameters, whose instances `Base.contractsTyped` covers but which is not its own
    instance. -/
@[expose] def PrecondsTypeCheck (q : Procedure) : Prop :=
  ∀ lc ∈ q.spec.preconditions.toList, LExpr.typeCheck [] lc.2.expr = some .bool

/-- The typing of the parameters of `q`. -/
@[expose] def paramTyping (q : Procedure) : VarTyping Expression :=
  fun x => Imperative.WP.Tys.get? q.paramTys x

/-- The variables an entry of the instance `qi` with body `ss` keeps for the chain: its
    parameters and `old` snapshots, and the variables its body defines. -/
@[expose] def InstVars (qi : Procedure) (ss : List Statement) (x : Expression.Ident) : Prop :=
  (paramTyping qi x).isSome ∨ x ∈ Block.definedVars ss false

/-- **The ground instances of a procedure with type parameters read only their parameters and
    locals** (extra fact): the structured body of an instance at ground type arguments mentions
    only its parameters, their `old` snapshots and the variables it defines, and no type variable
    (`StmtsOk`, `InstVars`), and so do its contract clauses; and the body annotates each free
    variable at its parameter type. Type checking the instance (`PolyBodiesTyped`) and the scoping
    of postconditions (`postScoped`) give them. -/
@[expose] def GroundInstancesScoped (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] →
    ∀ tys qi, q.instantiateTypes tys = some qi →
      (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) →
    ∀ ss o, qi.body = .structured ss o →
      StmtsOk (InstVars qi ss) (fun _ => False) ss ∧
      (∀ x ∈ Block.getVars ss ++ Block.modifiedVars ss, InstVars qi ss x) ∧
      (∀ lc ∈ qi.spec.preconditions.toList ++ qi.spec.postconditions.toList,
        ExprOk (InstVars qi ss) (fun _ => False) lc.2.expr) ∧
      Block.fvarTypesWellAnnotated (paramTyping qi) ss

/-- **The type variables of `fn`'s signature are its type parameters.** -/
@[expose] def SigClosed (fn : LFunc CoreLParams) : Prop :=
  (∀ a ∈ fn.output.freeVars, a ∈ fn.typeArgs) ∧
    ∀ ty ∈ fn.inputs.map Prod.snd, ∀ a ∈ ty.freeVars, a ∈ fn.typeArgs

/-- **The type variables of every program function's signature are its type parameters** (to
    prove, of type checking: a function declaration's signature is checked with only its type
    parameters in scope). Two specializations of a function at the same instantiation of its type
    parameters then instantiate its signature alike. -/
@[expose] def ProgSigsClosed (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, SigClosed f.toLFunc

/-- **A non-recursive function's expressions do not name it** (to prove, of type checking: a
    `.func` declaration is checked in a context without it, after `Function.checkNameFresh`, so
    `function f<a>(x : a) : int { f(true) }` is rejected). A copy of a polymorphic function at one
    instance would otherwise name a copy at another instance, declared after it. -/
@[expose] def FuncsNotSelfNamed (p : Program) : Prop :=
  ∀ f md, Decl.func f md ∈ p.decls →
    ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr), ∀ o ∈ LExpr.getOps e,
      o.name ≠ f.name.name

/-- **An instance of a polymorphic program function stays one under type substitution** (to
    prove, of type checking: the type variables of a function's signature are its type
    parameters). -/
@[expose] def ProgInstancesStable (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ g0 ∈ d.funcs, g0.typeArgs ≠ [] → ∀ ty S,
    (Core.MonomorphizeFunctions.getTypeSubstitution g0 (some ty)).isSome →
      (Core.MonomorphizeFunctions.getTypeSubstitution g0 (some (ty.subst S))).isSome

/-- **Every operator node of the program's expressions that names a function the pass indexes
    is annotated at an instance of that function's type** (to prove, of type checking: every
    operator is annotated at an instance of the signature of the function it names; carried as
    `OpsAnnotated` from `.typed` to `.callFree`, and kept by the phases up to `.monomorphic`).
    The pass leaves an operator node it cannot instantiate as it is, and drops the polymorphic
    function it names. -/
@[expose] def ProgOpsInstantiable (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ e ∈ Statements.allExprs d.statements ++ d.ownExprs, ∀ x ∈ opNodes e,
    ∀ fdef src, (Core.MonomorphizeFunctions.collectPolymorphicFuncDecls p s.factory).lookup
      s.factory x.1.name = some (fdef, src) →
      (Core.MonomorphizeFunctions.getTypeSubstitution fdef x.2).isSome

namespace InsertLoopPhaseFacts

/-- **The extra fact on the type checker's context the phase inserting loop checks needs**: every
    polymorphic structured body is typed by the type checker's rules from scopes declaring exactly
    its parameters, in a context that registers every type Core registers
    (`Lambda.KnownTypesExtends Core.KnownTypes`), and that has no constructor under a name of
    `twinNames` (needed by `seqTotalize`, as for `PolyBodiesTypeSpec.typed`) or of
    `loopCheckOpNames` (needed by the phase, whose typing proof maps these names to a function of
    type `∀ a. a`). The phase declares
    the measure snapshots at `int` and inserts `Int.Lt : int → int → bool` and
    `Bool.Not : bool → bool`, and every operator annotation must be an instance of the known
    types (`TypeSpec.AnnotsKnown.op`), so `int`, `bool` and `arrow` must be registered. Type
    checking establishes it: its context registers Core's built-in types and holds Core's
    factory, in which the names of `twinNames` and `loopCheckOpNames` are operators
    (`PolyBodiesTypeSpec.typed` keeps the derivation, not the context). -/
@[expose] def PolyBodiesIntKnown (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] → ∀ ss o,
    q.body = .structured ss o →
    ∃ (P : Program) (C : LContext CoreLParams) (ts ts' : TypeSpec.TypeScopes),
      TypeSpec.StatementsWellTyped P C ts [] ss ts' ∧
        (∀ x, ts.find? x = Imperative.WP.Tys.get? q.paramTys x) ∧
        Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes ∧
        (∀ n ∈ twinNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) ∧
        ∀ n ∈ loopCheckOpNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false

mutual
/-- **No loop body of the statement redeclares a variable its loop's measure or invariants
    read**: no variable of them is defined at the top level of the body. -/
@[expose] def Stmt.loopReadsKept : Statement → Prop
  | .block _ ss _ => Block.loopReadsKept ss
  | .ite _ ts es _ => Block.loopReadsKept ts ∧ Block.loopReadsKept es
  | .loop _ m inv body _ =>
    (∀ e ∈ m.toList ++ inv.map (·.2), ∀ x ∈ HasFvars.getFvars (P := Expression) e,
      x ∉ Block.definedVars body true) ∧ Block.loopReadsKept body
  | _ => True

/-- `Stmt.loopReadsKept` of every statement of the list. -/
@[expose] def Block.loopReadsKept : Statements → Prop
  | [] => True
  | s :: rest => Stmt.loopReadsKept s ∧ Block.loopReadsKept rest
end

end InsertLoopPhaseFacts

/-- **No loop body of an instance redeclares a variable its loop reads**: in the structured
    body of every instance of every procedure, no loop body redeclares at its top level a
    variable its loop's measure or invariants read (the content of `InsertLoopLoopReadsKept`
    at one program). -/
@[expose] def LoopReadsKeptAtInstances (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
    ∀ ss opq, qi.body = .structured ss opq → InsertLoopPhaseFacts.Block.loopReadsKept ss

/-- **The loop conditions of every ground instance are typed for Simplify**: in every state with
    the factory of `s`, over Simplify's factory `F` of `p`, the structured body of every ground
    instance of every procedure of `p` (the procedure itself when it has no type parameters) has
    Boolean conditions (`Block.condsTyped`), free-variable annotations that agree with the
    parameter types and the declarations before each statement (`Block.fvarTypesWellAnnotated`),
    expressions whose operators are consistent with `F`, and integer measures. -/
@[expose] def LoopCondsTypedAtInstances (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ t : Transform.CoreTransformState, t.factory = s.factory →
    ∀ F t₁, (Core.Simplify.programFactory p).run t = (.ok F, t₁) →
    ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
      (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) →
      ∀ ss opq, qi.body = .structured ss opq →
        Block.condsTyped Expression.Typed ss ∧
          Block.fvarTypesWellAnnotated (fun x => qi.paramTys.lookup x) ss ∧
          (∀ e ∈ Statements.allExprs ss, OpsConsistent F e) ∧
          ∀ m ∈ Block.measures ss, Expression.Typed m HasInt.intTy

/-- **No procedure of the program has a parameter.** The SSA phase replaces each procedure
    by an obligation procedure (`Decl.obligationProc`), whose header has no input and no output,
    and the phases after it keep the headers. -/
@[expose] def NoProcParams (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → q.header.inputs = [] ∧ q.header.outputs = []

/-- **No function the program declares is a constructor.** Type checking declares the program's
    functions as user functions (`Core.UserFuncWF`, carried by `ProgramFuncsWF` up to segment
    `specialized`), and the later phases add no constructor among them; `separateVarNames`
    renames the formals of these functions, which keeps their definitions but would change a
    constructor. -/
@[expose] def FuncsNotConstr (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.isConstr = Bool.false

/-- **No constant of the program holds a datatype value**: every constant of every expression of
    every declaration, of every structured body and of every contract clause has no datatype
    value inside it (`LConst.hasData`). Type checking rejects every such constant (`inferConst`);
    the facts about constructors built from the factory (`LConst.ctorsIn`) rest on it. -/
@[expose] def ProgramConstsNoData (p : Program) : Prop :=
  (∀ d ∈ p.decls, ∀ e ∈ d.ownExprs, ∀ c ∈ Lambda.LExpr.getConsts e, c.hasData = Bool.false) ∧
  ∀ q md ss opq, Decl.proc q md ∈ p.decls → q.body = .structured ss opq →
    ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
      q.spec.postconditions.values.map (·.expr),
      ∀ c ∈ Lambda.LExpr.getConsts e, c.hasData = Bool.false

/-- **The functions of the state's factory keep constructor-built values**: every concrete
    evaluator of every function of the state's factory keeps `LExpr.CtorsIn` at every factory
    (`LFuncG.EvalKeepsCtorsIn`), and no constant of its body holds a datatype value. Core's
    built-ins and the caller's functions (caller trust, `CallerFunctionsTrusted`) give it at type
    checking, and the copies monomorphization adds to the state keep it. -/
@[expose] def StateFactoryKeepsCtors (s : Transform.CoreTransformState) : Prop :=
  ∀ (n : String) (g : LFunc CoreLParams), s.factory[n]? = some g →
    g.EvalKeepsCtorsIn ∧ ∀ b, g.body = some b → ∀ c ∈ LExpr.getConsts b, c.hasData = Bool.false

/-- **The facts of the type-checked program `simplify` and `nondetElim` read**, carried from
    `.typed` up to `nondetElim`'s input: the contract clauses' operators are annotated at
    instances of their signatures, over the declarations before the procedure
    (`contractOpsBefore`) and over all of them (`contractOpsAnnotated`), from type checking; and
    no constant holds a datatype value (`ProgramConstsNoData`), from type checking. With them,
    Simplify reads of the state that its factory's functions keep constructor-built values
    (`StateFactoryKeepsCtors`), from

    Core's built-ins and caller trust, kept by each phase that adds functions to the state. The
    operators of every function measure are declared up to its declaration
    (`FuncMeasureOpsDeclared`), from type checking, for `lambdaLift`. -/
structure CheckedToSpecialized (s : Transform.CoreTransformState) (p : Program) : Prop where
  contractOpsBefore : ContractOpsBefore s p
  contractOpsAnnotated : ContractOpsAnnotated s p
  constsNoData : ProgramConstsNoData p
  stateKeepsCtors : StateFactoryKeepsCtors s
  measureOpsDeclared : FuncMeasureOpsDeclared s p

/-- **The facts of the type-checked program `monomorphizeFunctions` reads**, carried from `.typed`
    up to its input, besides `CheckedToSpecialized`: signatures closed over their type parameters
    (`ProgSigsClosed`), functions that do not name themselves (`FuncsNotSelfNamed`), instances
    stable under substitution (`ProgInstancesStable`), operators annotated at instances of the
    functions the pass indexes (`ProgOpsInstantiable`), and the functions generated for the
    datatypes named apart from each other and from the state's factory (`DatatypeFnsApart`). -/
structure CheckedToMonomorphic (s : Transform.CoreTransformState) (p : Program) : Prop
    extends CheckedToSpecialized s p where
  sigsClosed : ProgSigsClosed p
  funcsNotSelfNamed : FuncsNotSelfNamed p
  instancesStable : ProgInstancesStable p
  opsInstantiable : ProgOpsInstantiable s p
  dtFnsApart : DatatypeFnsApart s p

/-- **The facts of the type-checked program `genOpaqueTypeParams` reads**, carried from `.typed` up
    to its input, besides `CheckedToMonomorphic`: the preconditions of every procedure type check
    as `bool` (`PrecondsTypeCheck`), the ground instances of the polymorphic procedures read
    only their parameters and locals (`GroundInstancesScoped`), and no declared type is named
    like a generated opaque type (`TypeNamesNotOpaque`), from the written program
    (`ProgramNamesNotGenerated`). -/
structure CheckedToLoopFree (s : Transform.CoreTransformState) (p : Program) : Prop
    extends CheckedToMonomorphic s p where
  precondsTypeCheck : ∀ q md, Decl.proc q md ∈ p.decls → PrecondsTypeCheck q
  groundInstancesScoped : GroundInstancesScoped p
  typeNamesNotOpaque : TypeNamesNotOpaque p

/-- **The facts of the type-checked program the second procedure filter,
    `insertLoopInvariantAsserts` and `loopElim` read**, carried from `.typed` up to the input of
    `loopElim`, besides `CheckedToLoopFree`: distinct procedure names (`Program.ProcNamesUnique`; type checking
    establishes it, as `ProgramNamesWF` makes all declared names distinct); integer loop measures
    (`MeasuresTyped`); a type checker's context that registers Core's types
    (`PolyBodiesIntKnown`); loop bodies that do not redeclare what their measures and
    invariants read
    (`LoopReadsKeptAtInstances`); loop conditions and measures typed for Simplify
    (`LoopCondsTypedAtInstances`). -/
structure CheckedToTotalized (s : Transform.CoreTransformState) (p : Program) : Prop
    extends CheckedToLoopFree s p where
  procNamesUnique : p.ProcNamesUnique
  measuresTyped : MeasuresTyped p
  polyBodiesIntKnown : InsertLoopPhaseFacts.PolyBodiesIntKnown p
  loopReadsKept : LoopReadsKeptAtInstances p
  loopCondsTyped : LoopCondsTypedAtInstances s p

/-- **The registered types after the statement**, from `K` before it: `K`, since a statement
    declares no type (type declarations are global). -/
@[expose] def knownAfterStmt (K : Lambda.KnownTypes) : Statement → Lambda.KnownTypes
  | _ => K

mutual
/-- **Every head expression of the statement, at every depth, has `P` at the types registered
    where its statement occurs**, `K` being those registered at the statement. -/
@[expose] def Stmt.headsSatKnownAt (P : Lambda.KnownTypes → Expression.Expr → Prop)
    (K : Lambda.KnownTypes) : Statement → Prop
  | .cmd c => ∀ x ∈ headExprs (.cmd c), P K x
  | .block _ ss _ => Block.headsSatKnownAt P K ss
  | .ite c t e md => (∀ x ∈ headExprs (.ite c t e md), P K x) ∧ Block.headsSatKnownAt P K t ∧
      Block.headsSatKnownAt P K e
  | .loop g m inv b md =>
    (∀ x ∈ headExprs (.loop g m inv b md), P K x) ∧ Block.headsSatKnownAt P K b
  | .exit _ _ => True
/-- `Stmt.headsSatKnownAt` of every statement of the list, each at the types registered after the
    statements before it (`knownAfterStmt`). -/
@[expose] def Block.headsSatKnownAt (P : Lambda.KnownTypes → Expression.Expr → Prop)
    (K : Lambda.KnownTypes) : Statements → Prop
  | [] => True
  | s :: ss => Stmt.headsSatKnownAt P K s ∧ Block.headsSatKnownAt P (knownAfterStmt K s) ss
end

/-- **Every binder and operator annotation of the expression applies only type constructors `K`
    registers**, each at its arity. -/
@[expose] def AnnotsRegistered (K : Lambda.KnownTypes) (e : Expression.Expr) : Prop :=
  (∀ t ∈ LExpr.binderAnnotations e, LMonoTy.knownInstance t K = Bool.true) ∧
    ∀ p ∈ LExpr.opAnnots e, LMonoTy.knownInstance p.2 K = Bool.true

/-- **The polymorphic procedures have annotations registered where they occur**: for every
    polymorphic procedure at position `j`, under the runtime factory `F` of the declarations
    before it,
    * its structured body is typed (`TypeSpec.StatementsWellTyped`) from scopes declaring exactly
      its parameters at their types, from a context whose registered types `K` register every
      binder annotation of the preconditions of `F`'s functions (`PrecondElimFacts.PrecondsKnown`),
      and every binder and operator annotation of each head expression of the body is registered
      at the types registered where its statement occurs, from `K` (`Block.headsSatKnownAt`,
      `AnnotsRegistered`);
    * some set of types registers every binder and operator annotation of its contract's clauses
      and every binder annotation of the preconditions of `F`'s functions.

    Type checking gives the annotations of the body: its final sweep checks every operator,
    free-variable and binder annotation of each statement against the types registered where
    the statement occurs, and deskolemization turns skolem constants into type variables, which
    every set of registered types admits. The functions of the start factory (built-ins and
    caller-supplied functions, `CallerPrecondsKnown`) contribute their preconditions. -/
@[expose] def PolyAnnotsRegisteredAt (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ j q md, p.decls[j]? = some (.proc q md) → q.header.typeArgs ≠ [] →
    (∀ ss o, q.body = .structured ss o →
      ∃ (P : Program) (C : LContext CoreLParams) (ts ts' : TypeSpec.TypeScopes),
        TypeSpec.StatementsWellTyped P C ts [] ss ts' ∧
          (∀ x, ts.find? x = Imperative.WP.Tys.get? q.paramTys x) ∧
          PrecondElimFacts.PrecondsKnown (runtimeFactoryOf s.factory (p.decls.take j))
            C.knownTypes ∧
          Block.headsSatKnownAt AnnotsRegistered C.knownTypes ss) ∧
    ∃ K, PrecondElimFacts.PrecondsKnown (runtimeFactoryOf s.factory (p.decls.take j)) K ∧
      ∀ e ∈ q.spec.preconditions.values.map (·.expr) ++
        q.spec.postconditions.values.map (·.expr), AnnotsRegistered K e

/-- **No precondition of a function of the state's factory holds a datatype value**: no constant
    of a precondition of a function of the state's factory has a datatype value inside it
    (`LConst.hasData`). Precondition elimination asserts these preconditions in the program, so
    the program keeps `ProgramConstsNoData`. Core's built-ins and the caller's functions give it
    at type checking, which rejects every datatype-valued constant of the caller's functions
    (`FactoryG.checkThenAdd`), and each phase that adds functions to the state keeps it. -/
@[expose] def StateFnPrecondsNoData (s : Transform.CoreTransformState) : Prop :=
  ∀ f ∈ s.factory.toArray, ∀ pc ∈ f.preconditions, ∀ c ∈ LExpr.getConsts pc.expr,
    c.hasData = Bool.false

/-- **The annotation type variables of the contract clauses of every procedure with type
    parameters and an abstract body are type parameters of that procedure**, which type checking
    checks for every annotation type variable of a procedure (`ProcWellTyped.annotTyVarsBound`). -/
@[expose] def AbstractContractsAnnotsBound (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs ≠ [] → q.body = .abstract →
    ∀ c ∈ q.spec.preconditions.values ++ q.spec.postconditions.values,
      ∀ a ∈ Lambda.annotTyVars c.expr, a ∈ q.header.typeArgs

/-- **The facts of the type-checked program `termCheck` and `precondElim` read**, carried from
    `.typed` up to their input, besides `CheckedToTotalized`: def-use well-formed bodies
    (`BodiesDefUseFact`); preconditions and function bodies scoped (`PreScopedFact`,
    `FuncBodiesScopedFact`); ground parameters not named `old …` (`ParamsGroundFact`); distinct
    datatype names, well-formed datatype parameters and rank functions (`DatatypeNamesNodup`,
    `DataParamsWF`, `RankFnsWF`); declared operators of axioms, lemmas and `distinct` declarations
    (`PropOpsDeclared`); typed function measures and datatype arities (`FuncMeasuresTypedFact`,
    `FuncParamArityFact`); constructors and testers resolved to their generated functions
    (`TermCheckFacts.DtOpsResolvedFact`); the annotations of the
    polymorphic procedures registered where they occur (`PolyAnnotsRegisteredAt`), from type
    checking; no datatype value in a precondition of a function of the state's factory
    (`StateFnPrecondsNoData`), from Core's built-ins and type checking; and the annotation type
    variables of the contracts of the polymorphic procedures with abstract bodies among their
    procedure's type parameters (`AbstractContractsAnnotsBound`), from type checking. -/
structure CheckedToCallFree (s : Transform.CoreTransformState) (p : Program) : Prop
    extends CheckedToTotalized s p where
  bodiesDefUse : PrecondElimFacts.BodiesDefUseFact p
  preScoped : PrecondElimFacts.PreScopedFact p
  funcBodiesScoped : PrecondElimFacts.FuncBodiesScopedFact p
  paramsGround : PrecondElimFacts.ParamsGroundFact p
  datatypeNamesNodup : DatatypeNamesNodup p
  dataParamsWF : DataParamsWF p
  rankFnsWF : RankFnsWF p
  propOpsDeclared : PropOpsDeclared s p
  funcMeasuresTyped : FuncMeasuresTypedFact p
  funcParamArity : FuncParamArityFact p
  dtOpsResolved : TermCheckFacts.DtOpsResolvedFact s p
  polyAnnotsRegistered : PolyAnnotsRegisteredAt s p
  statePrecondsNoData : StateFnPrecondsNoData s
  abstractContractsAnnots : AbstractContractsAnnotsBound p

/-- **No type parameter of a procedure starts with the prefix of generated type names**
    (`Lambda.genTyPrefix`), as type checking renames such type parameters before checking a
    procedure (`Procedure.renameReservedTypeArgs`). -/
@[expose] def ProcTypeArgsUnreserved (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls → ∀ a ∈ q.header.typeArgs,
    ¬ a.startsWith Lambda.genTyPrefix = Bool.true

/-- **The annotation type variables of every procedure's contract clauses, and of every
    polymorphic procedure's structured body, are type parameters of that procedure**, which type
    checking checks for every annotation type variable of a procedure
    (`ProcWellTyped.annotTyVarsBound`). The body's are those of the expressions its statements
    read (`stmtsCollect`). -/
@[expose] def ProcAnnotTyVarsBound (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls →
    (∀ c ∈ q.spec.preconditions.values ++ q.spec.postconditions.values,
      ∀ a ∈ Lambda.annotTyVars c.expr, a ∈ q.header.typeArgs) ∧
    (q.header.typeArgs ≠ [] → ∀ ss o, q.body = .structured ss o →
      ∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss,
        ∀ a ∈ Lambda.annotTyVars e, a ∈ q.header.typeArgs)

/-- **The facts of the type-checked program `callElim` reads**, carried from `.typed` up to its
    input, besides `CheckedToCallFree`: every structured body typed by the type checker's rules
    against the program, which types calls (`BodiesTypeSpecAt`); ground signatures and annotations
    of the procedures without type parameters (`MonoProcsGround`), from type checking; no
    procedure type parameter with the prefix of generated type
    names (`ProcTypeArgsUnreserved`), from type checking; and the annotation type variables of
    the contracts and of the polymorphic bodies among their procedure's type parameters
    (`ProcAnnotTyVarsBound`), from type checking. -/
structure CheckedToStructured (s : Transform.CoreTransformState) (p : Program) : Prop
    extends CheckedToCallFree s p where
  bodiesTypeSpecAt : BodiesTypeSpecAt p
  monoProcsGround : MonoProcsGround p
  typeArgsUnreserved : ProcTypeArgsUnreserved p
  annotTyVarsBound : ProcAnnotTyVarsBound p

end CheckedFacts

/-- **The functions of the state's factory are local to it**: for every factory `F'` that finds
    every function of the state's factory under its name (as the runtime factory of a program's
    declarations does), the functions of the state's factory read no operator outside `F'`, their
    axioms mention only functions of `F'`, and their evaluators name an operator outside `F'` only
    where their arguments do, with the same annotation. Core's built-ins and the caller's
    functions (caller trust, `CallerFunctionsTrusted`) give it at type checking, and each phase
    that adds functions to the state keeps it. -/
structure StateFnsLocal (s : Transform.CoreTransformState) : Prop where
  /-- The definition of every function of the state's factory (`FuncDefHolds` over `F'`: body,
      concrete evaluator and axioms) that holds in an interpretation holds in every
      interpretation reading every name of `F'` alike. -/
  defsIgnoreFresh : ∀ F' : Lambda.Factory CoreLParams,
    (∀ (n : String) g, s.factory[n]? = some g → F'[n]? = some g) →
    ∀ f ∈ s.factory.toArray, ∀ (tc : Lambda.TyConstrInterp) (op op' : Lambda.OpInterp tc),
      (∀ n, n ∈ F' → op' n = op n) → FuncDefHolds F' tc op f → FuncDefHolds F' tc op' f
  /-- Every operator of an axiom of a function of the state's factory is a function of `F'`. -/
  axiomOpsIn : ∀ F' : Lambda.Factory CoreLParams,
    (∀ (n : String) g, s.factory[n]? = some g → F'[n]? = some g) →
    ∀ f ∈ s.factory.toArray, ∀ ax ∈ f.axioms, ∀ o ∈ Lambda.LExpr.getOps ax, o.name ∈ F'
  /-- Every operator node of a result of a concrete evaluator of a function of the state's
      factory that is named outside `F'` is an operator node of one of its arguments, with the
      same annotation. -/
  evalOpsOutsideKept : ∀ F' : Lambda.Factory CoreLParams,
    (∀ (n : String) g, s.factory[n]? = some g → F'[n]? = some g) →
    ∀ f ∈ s.factory.toArray, ∀ ce, f.concreteEval = some ce →
      ∀ md opTy args r, ce md opTy args = some r → ∀ x ∈ opNodes r, x.1.name ∉ F' →
        ∃ a ∈ args, x ∈ opNodes a

/-- The names of the datatypes the declarations `ds` declare. -/
@[expose] def declsDatatypeNames (ds : List Decl) : List String :=
  ds.flatMap fun
    | .type (.data block) _ => block.map (·.name)
    | _ => []

/-- **`M'` expands `M` past the type names `tys` and the operator names `ops`**: it interprets
    every type constructor not in `tys`, applied to arguments that name no type constructor in
    `tys`, as `M` does, every operator not in `ops` as `M` does at every sort that names no type
    constructor in `tys` (at such a sort both interpretations have the same type), and every type
    variable as `M` does. The type constructors are compared only at such arguments because a
    later datatype changes the carrier of an earlier polymorphic type applied to it: after
    `datatype Option<a> { None(), Some(v : a) }; datatype D { A(), B() }`, a model of the first
    declaration may interpret `D` by a one-element type, so that `Option D` has two values, while
    `Option D` has at least three in every model of both. -/
@[expose] def ModelExpands (tys ops : List String) (M M' : Expression.Factory) : Prop :=
  (∀ c args, c ∉ tys →
    (∀ a ∈ args, Lambda.mtyAllTyConsNames (fun c => !tys.contains c) a.toMonoTy = Bool.true) →
    M'.model.tcInterp c args = M.model.tcInterp c args) ∧
  (∀ o s, o ∉ ops → Lambda.mtyAllTyConsNames (fun c => !tys.contains c) s.toMonoTy = Bool.true →
    HEq (M'.model.opInterp o s) (M.model.opInterp o s)) ∧
  M'.tyVarVal = M.tyVarVal

/-- **Every standard model of the declarations up to any point expands to one of all of them**:
    for every `i`, every model with standard maps, `Sequence.contains` and regular expressions
    (`StandardMaps`, `StandardContains`, `StandardRegex`) of the runtime factory of `base`
    extended with the first `i` declarations of `p` is expanded (`ModelExpands`), past the
    datatypes and functions the other declarations declare (`Program.funcNames`: the functions
    they declare and those generated for the datatypes they declare), by such a model of the
    runtime factory of `base` extended with all the declarations of `p`. A procedure's
    specification is read over the declarations before it, and the verification conditions over
    all of them: the expansion carries a counterexample from the first to the second. -/
@[expose] def ProgramModelsExpand (base : Lambda.Factory CoreLParams) (p : Program) : Prop :=
  ∀ i (M : Expression.Factory), M.factory = runtimeFactoryOf base (p.decls.take i) →
    StandardMaps M.model.opInterp → StandardContains M.model.opInterp →
    StandardRegex M.model.opInterp →
    ∃ M' : Expression.Factory, M'.factory = runtimeFactoryOf base p.decls ∧
      StandardMaps M'.model.opInterp ∧ StandardContains M'.model.opInterp ∧
      StandardRegex M'.model.opInterp ∧ ModelExpands (declsDatatypeNames (p.decls.drop i))
        ({ p with decls := p.decls.drop i } : Program).funcNames M M'

/-- **The axioms of the declarations `ds` hold in `M`, read from the store `σ`**: the formula of
    every `axiom` declaration of `ds` evaluates to `true`, as
    `Core.Specification.AxiomsBeforeProcedureDecl` asks of the entry environment of a procedure
    for the axioms before it. -/
@[expose] def DeclAxiomsHold (M : Expression.Factory) (σ : SemanticStore Expression)
    (ds : List Decl) : Prop :=
  ∀ a md, Decl.ax a md ∈ ds → Expression.eval M σ a.e = some (HasBool.ttVal M)

/-- **Every standard model of the declarations before any procedure that satisfies the axioms
    before it expands to one of all of them**: `ProgramModelsExpand` at the positions `i` of the
    procedures of `p` only, for the models in which the axioms of the declarations before `i`
    hold (`DeclAxiomsHold`). A procedure's specification is read over the declarations before
    it, from entry environments satisfying the axioms before it
    (`Core.Specification.AxiomsBeforeProcedureDecl`), and only a counterexample from the entry
    of a procedure needs carrying to the verification conditions, read over all the
    declarations. The models are asked to satisfy those axioms because a phase may move a
    function's defining formula from the function to an `axiom` declaration: `lambdaLift`
    declares the functions it lifts from a recursive block before the block without axioms, and
    their axioms after it, so over the declarations before a later procedure a model may
    interpret a lifted function only as its axiom allows. -/
@[expose] def ProcModelsExpand (base : Lambda.Factory CoreLParams) (p : Program) : Prop :=
  ∀ i (qp : Procedure) md, p.decls[i]? = some (.proc qp md) →
  ∀ M : Expression.Factory, M.factory = runtimeFactoryOf base (p.decls.take i) →
    StandardMaps M.model.opInterp → StandardContains M.model.opInterp →
    StandardRegex M.model.opInterp →
    (∃ σ, DeclAxiomsHold M σ (p.decls.take i)) →
    ∃ M', M'.factory = runtimeFactoryOf base p.decls ∧ StandardMaps M'.model.opInterp ∧
      StandardContains M'.model.opInterp ∧ StandardRegex M'.model.opInterp ∧
      ModelExpands (declsDatatypeNames (p.decls.drop i))
        ({ p with decls := p.decls.drop i } : Program).funcNames M M'

/-- Expanding models at every position give them at the positions of the procedures. -/
theorem ProgramModelsExpand.toProc {base : Lambda.Factory CoreLParams} {p : Program}
    (h : ProgramModelsExpand base p) : ProcModelsExpand base p :=
  fun i _ _ _ M hf hs hc hr _ => h i M hf hs hc hr

/-- **The facts every segment keeps**, of the state `s` and program `p` a phase runs from.

    - Every axiom, lemma and `distinct` formula is a closed Boolean expression, the expressions
      of a `distinct` declaration of one type (`declFormulasTyped`).
    - Every contract clause of every instance of every procedure, free or not, is a Boolean
      expression (`contractChecksTyped`, which `contractTriple` asks of every instance).
    - Every function body has its function's declared output type, and every function axiom and
      precondition is Boolean (`funcsTyped`).
    - The lemmas have distinct names and no lemma is named as a procedure, so each names one
      obligation procedure after `declObligations` (`lemmaNamesNodup`, `lemmaNamesNotProcs`).
    - Every operator a function's body, axioms and preconditions mention is a function of the
      state's factory or of a declaration up to and including the function's own
      (`funcOpsDeclared`; a recursive block may mention its own members).
    - The preconditions of every function the program declares mention only its formals
      (`funcPrecondsScoped`; their operators are scoped by `funcOpsDeclared`), and those of every
      function of the state's factory mention only its formals and functions of the state's
      factory (`stateFuncPrecondsScoped`; for the caller's functions this is trusted, for Core's
      and datatype functions `BuiltinPrecondsScopedObligation`). Every body and axiom of a
      function of the state's factory annotates each free variable with one type
      (`stateFvarsAnnotatedOnce`; trusted for the caller's functions, an obligation for Core's and
      datatype functions, `BuiltinFvarsAnnotatedOnceObligation`; program functions get it from
      `ProgramFuncsWF`). Every constructor of the state's factory has as output its type
      constructor applied to distinct type variables (`stateConstrsShaped`).
    - No function the program declares has the name of a function of `wpFactory moreFns p`, which
      holds Core's built-ins, the caller's functions and the program's datatype functions
      (`funcNamesFresh`). So `Simplify.programFactory`, where a program declaration overrides a
      state entry of its name, and `runtimeFactoryOf`, where the state entry is kept
      (`pushIfNew`), give every name the same function.
    - Every procedure body modifies only the procedure's outputs and its own locals (`framesOK`).
    - The functions of the state's factory evaluate as they denote (`EvalSoundWF`).
    - Every free variable of every postcondition is in the procedure's entry scope, its
      parameters and the `old` snapshots of its in-out parameters (`postScoped`), as type checking
      checks the postconditions in that scope.
    - The expressions of a `distinct` declaration are closed and typed at one ground type by their
      own annotations (`distinctsTyped`, from `Distinct.typeCheck`).
    - The declarations before any procedure add no constructor to a datatype of the state's
      factory (`constrSortsKept`), as type checking refuses a datatype named like a known type.
    - The caller's functions are trusted (`CallerFunctionsTrusted`), and the state's factory
      brings in only its own operators (`stateOpsClosed`, from `OpsClosed F₀` at type checking;
      precondElim's datatype functions, seqTotalize's total twins and monomorphization's copies
      must keep it).
    - No function the program declares is named like a function of the state's factory
      (`funcNamesNotInState`) or like a function generated for one of the program's datatypes
      (`funcNamesNotDatatype`); procedures have distinct names (`procNamesNodup`); no parameter
      is named like the `old` snapshot of an in-out parameter (`oldNamesFresh`).
    - The state's name generator is well formed (`CoreGenState.WF`), which the fresh names of
      `insertLoopInvariantAsserts` need.
    - The contract of every procedure is typed as declared, before any instantiation
      (`contractsDeclTyped`, `ContractTyped`), as type checking checks every clause under the
      parameters.
    - Every precondition of a function of the state's factory is typed at its formals
      (`stateFuncPrecondsTyped`, `PrecondTypedAtFormals`; trusted for the caller's functions, an
      obligation for Core's and datatype functions, `BuiltinPrecondsTypedObligation`), and every
      precondition of a function the program declares is fully annotated, binders included, and
      annotates each formal at its type (`funcPrecondsAnnotated`; `funcsTyped` gives it Boolean).
    - Every contract-wrapped body of every instance of every procedure is def-use well formed
      from some set of names defined at its entry, its operators functions of the runtime factory
      of the declarations before it (`bodiesDefUse`), as type checking refuses to declare a
      variable already in scope.
    - The axioms and `distinct` expressions before every procedure carry no type variable
      (`axiomsTyVarFree`).
    - The datatypes of every block the program declares have distinct type parameters
      (`blockTypeArgsNodup`), and none is named like a type Core registers
      (`datatypesApartKnown`, `DatatypesApartKnown`), as type checking refuses such a name.
    - The functions the program declares have distinct names (`funcNamesNodup`).
    - When the state trusts the record of the claimed name prefixes (`identPrefixesTrusted`),
      the program's record covers its internal names (`prefixesCovered`,
      `Program.identPrefixesCovered`), so that a phase reading the record instead of collecting
      the program's prefixes (`withClaimedPrefixes`) knows every prefix of its names.
    - Every internal name of the program starts with a known prefix
      (`Program.knownIdentPrefixes`) that is the prefix recorded for it
      (`Strata.Name.internalPrefixOf`) or contains no `@` (`prefixesRecorded`), so that a name
      a phase makes from it by replacing or appending an `@` counter (`freshName (baseOf x) n`,
      `x@k`) starts with a known prefix too, as type checking records the prefix of every
      internal name of its output.
    - Every function the program declares has distinct input names (`funcFormalsNodup`), which
      type checking ensures (`resolveSignature`).
    - The functions of the state's factory are local to it (`stateFnsLocal`, `StateFnsLocal`):
      over every factory extending the state's, they read no operator outside it, their axioms
      mention only its functions, and their evaluators name an operator outside it only where
      their arguments do.
    - Every operator of every lemma is annotated at an instance of its signature in the runtime
      factory of all the declarations (`lemmaOpsAnnotated`, `Lambda.OpsConsistent`), as type
      checking annotates it and as `ContractOpsAnnotated` states of the contract clauses.
    - Every expression of every function the program declares (its body, axioms, preconditions
      and measure) annotates each of its free variables with one type (`funcsFvarsOnce`,
      `FvarsAnnotatedOnce`), as type checking annotates each formal at its declared type.
    - The field types of every datatype block the program declares range over the type
      parameters of every datatype of the block (`blockFieldsScoped`, `BlockFieldTypesScoped`), as
      type checking checks each block (`validateMutualBlock`, `checkConstructorArgVarsScoped`). -/
structure Base (moreFns : Lambda.Factory CoreLParams) (s : Transform.CoreTransformState)
    (p : Program) : Prop where
  declsTyped : ∀ d ∈ p.decls, declFormulasTyped d = Bool.true
  contractsTyped : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
    Core.Logic.Hoare.Procedure.contractChecksTyped qi
  funcsTyped : ∀ d ∈ p.decls, ∀ f ∈ d.funcs,
    (∀ b, f.body = some b → Lambda.LExpr.typeCheck [] b = some f.output) ∧
    (∀ ax ∈ f.axioms, Lambda.LExpr.typeCheck [] ax = some .bool) ∧
    (∀ pc ∈ f.preconditions, Lambda.LExpr.typeCheck [] pc.expr = some .bool)
  lemmaNamesNodup : (lemmaLabels p.decls).Nodup
  lemmaNamesNotProcs : ∀ n ∈ lemmaLabels p.decls, ∀ q md, Decl.proc q md ∈ p.decls →
    q.header.name.name ≠ n
  funcOpsDeclared : ∀ i d, p.decls[i]? = some d → ∀ f ∈ d.funcs,
    ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr), ∀ o ∈ Lambda.LExpr.getOps e,
      ((runtimeFactoryOf s.factory (p.decls.take (i + 1)))[o.name]?).isSome
  funcPrecondsScoped : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ pc ∈ f.preconditions,
    ∀ x ∈ Lambda.LExpr.freeVars pc.expr, x.1 ∈ f.inputs.map (·.1)
  stateFuncPrecondsScoped : ∀ f ∈ s.factory.toArray, PrecondsScoped s.factory f
  stateFvarsAnnotatedOnce : ∀ f ∈ s.factory.toArray, FuncFvarsAnnotatedOnce f
  stateConstrsShaped : ∀ f ∈ s.factory.toArray, ConstrOutputShaped f
  funcNamesFresh : ∀ fac, wpFactory moreFns p = .ok fac → ∀ d ∈ p.decls, ∀ f ∈ d.funcs,
    fac[f.name.name]? = none
  framesOK : ∀ q md, Decl.proc q md ∈ p.decls →
    ∀ v ∈ Imperative.HasVarsImp.modifiedVars (P := Expression) q.body,
      v ∈ q.header.outputs.keys ++ Imperative.HasVarsImp.definedVars (P := Expression) q.body false
  factorySound : Lambda.FactoryG.EvalSoundWF s.factory
  postScoped : ∀ q md, Decl.proc q md ∈ p.decls → ∀ lc ∈ q.spec.postconditions.toList,
    ∀ x ∈ HasFvars.getFvars (P := Expression) lc.2.expr, x ∈ q.entryScope
  distinctsTyped : ∀ n es md, Decl.distinct n es md ∈ p.decls → ∃ τ : Lambda.LMonoTy, τ.IsGround ∧
    ∀ e ∈ es, Lambda.LExpr.freeVars e = [] ∧ Lambda.LExpr.typeCheck [] e = some τ
  constrSortsKept : ∀ n, ConstrSortsKept s.factory
    (runtimeFactoryOf s.factory (p.declsBeforeProcedure n))
  callerTrusted : CallerFunctionsTrusted moreFns
  funcNamesNotInState : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, s.factory[f.name.name]? = none
  funcNamesNotDatatype : FuncNamesNotDatatype p
  stateOpsClosed : Lambda.FactoryG.OpsClosed s.factory
  procNamesNodup : (p.decls.filterMap fun d => match d with
    | .proc q _ => some q.header.name.name
    | _ => none).Nodup
  oldNamesFresh : ∀ q md, Decl.proc q md ∈ p.decls → q.header.oldNamesFresh
  genWF : s.genState.WF
  contractsDeclTyped : ∀ q md, Decl.proc q md ∈ p.decls → ContractTyped q
  stateFuncPrecondsTyped : ∀ f ∈ s.factory.toArray, ∀ pc ∈ f.preconditions,
    PrecondTypedAtFormals f pc.expr
  funcPrecondsAnnotated : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ pc ∈ f.preconditions,
    annotB pc.expr = Bool.true ∧ Lambda.fvars_annotated_by f.inputs pc.expr
  bodiesDefUse : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi body opq,
    q.instantiateTypes tys = some qi → qi.body = .structured body opq →
    ∃ D, Block.defUseWellFormed D (fun o : Expression.Ident =>
      ((runtimeFactoryOf s.factory (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome)
      (qi.contractWrapped body) = Bool.true
  axiomsTyVarFree : ∀ n, ∀ d ∈ p.declsBeforeProcedure n, ∀ e ∈ assumedExprs d,
    Lambda.annotTyVars e = []
  blockTypeArgsNodup : ∀ block md, Decl.type (.data block) md ∈ p.decls → BlockTypeArgsNodup block
  datatypesApartKnown : DatatypesApartKnown p
  funcNamesNodup : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup
  prefixesCovered : s.identPrefixesTrusted = Bool.true → p.identPrefixesCovered = Bool.true
  prefixesRecorded : ∀ x ∈ p.internalNames, ∃ l ∈ p.knownIdentPrefixes,
    x.startsWith l = Bool.true ∧ (l = Strata.Name.internalPrefixOf x ∨ '@' ∉ l.toList)
  funcFormalsNodup : ∀ d ∈ p.decls, ∀ g ∈ d.funcs, g.toLFunc.inputs.keys.Nodup
  stateFnsLocal : StateFnsLocal s
  lemmaOpsAnnotated : ∀ l md, Decl.lemma l md ∈ p.decls →
    Lambda.OpsConsistent (runtimeFactoryOf s.factory p.decls) l.e
  funcsFvarsOnce : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e ∈ f.exprs, FvarsAnnotatedOnce e
  blockFieldsScoped : ∀ block md, Decl.type (.data block) md ∈ p.decls →
    BlockFieldTypesScoped block

/-- **The facts of `Base` but the order of the functions' operators**
    (`Base.funcOpsDeclared`), which the segments from lambdaLift's output on keep with
    `FuncOpsDeclaredIn` in its place (`BaseModelsLifted`). -/
structure BaseNoOrder (moreFns : Lambda.Factory CoreLParams) (s : Transform.CoreTransformState)
    (p : Program) : Prop where
  declsTyped : ∀ d ∈ p.decls, declFormulasTyped d = Bool.true
  contractsTyped : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
    Core.Logic.Hoare.Procedure.contractChecksTyped qi
  funcsTyped : ∀ d ∈ p.decls, ∀ f ∈ d.funcs,
    (∀ b, f.body = some b → Lambda.LExpr.typeCheck [] b = some f.output) ∧
    (∀ ax ∈ f.axioms, Lambda.LExpr.typeCheck [] ax = some .bool) ∧
    (∀ pc ∈ f.preconditions, Lambda.LExpr.typeCheck [] pc.expr = some .bool)
  lemmaNamesNodup : (lemmaLabels p.decls).Nodup
  lemmaNamesNotProcs : ∀ n ∈ lemmaLabels p.decls, ∀ q md, Decl.proc q md ∈ p.decls →
    q.header.name.name ≠ n
  funcPrecondsScoped : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ pc ∈ f.preconditions,
    ∀ x ∈ Lambda.LExpr.freeVars pc.expr, x.1 ∈ f.inputs.map (·.1)
  stateFuncPrecondsScoped : ∀ f ∈ s.factory.toArray, PrecondsScoped s.factory f
  stateFvarsAnnotatedOnce : ∀ f ∈ s.factory.toArray, FuncFvarsAnnotatedOnce f
  stateConstrsShaped : ∀ f ∈ s.factory.toArray, ConstrOutputShaped f
  funcNamesFresh : ∀ fac, wpFactory moreFns p = .ok fac → ∀ d ∈ p.decls, ∀ f ∈ d.funcs,
    fac[f.name.name]? = none
  framesOK : ∀ q md, Decl.proc q md ∈ p.decls →
    ∀ v ∈ Imperative.HasVarsImp.modifiedVars (P := Expression) q.body,
      v ∈ q.header.outputs.keys ++ Imperative.HasVarsImp.definedVars (P := Expression) q.body false
  factorySound : Lambda.FactoryG.EvalSoundWF s.factory
  postScoped : ∀ q md, Decl.proc q md ∈ p.decls → ∀ lc ∈ q.spec.postconditions.toList,
    ∀ x ∈ HasFvars.getFvars (P := Expression) lc.2.expr, x ∈ q.entryScope
  distinctsTyped : ∀ n es md, Decl.distinct n es md ∈ p.decls → ∃ τ : Lambda.LMonoTy, τ.IsGround ∧
    ∀ e ∈ es, Lambda.LExpr.freeVars e = [] ∧ Lambda.LExpr.typeCheck [] e = some τ
  constrSortsKept : ∀ n, ConstrSortsKept s.factory
    (runtimeFactoryOf s.factory (p.declsBeforeProcedure n))
  callerTrusted : CallerFunctionsTrusted moreFns
  funcNamesNotInState : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, s.factory[f.name.name]? = none
  funcNamesNotDatatype : FuncNamesNotDatatype p
  stateOpsClosed : Lambda.FactoryG.OpsClosed s.factory
  procNamesNodup : (p.decls.filterMap fun d => match d with
    | .proc q _ => some q.header.name.name
    | _ => none).Nodup
  oldNamesFresh : ∀ q md, Decl.proc q md ∈ p.decls → q.header.oldNamesFresh
  genWF : s.genState.WF
  contractsDeclTyped : ∀ q md, Decl.proc q md ∈ p.decls → ContractTyped q
  stateFuncPrecondsTyped : ∀ f ∈ s.factory.toArray, ∀ pc ∈ f.preconditions,
    PrecondTypedAtFormals f pc.expr
  funcPrecondsAnnotated : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ pc ∈ f.preconditions,
    annotB pc.expr = Bool.true ∧ Lambda.fvars_annotated_by f.inputs pc.expr
  bodiesDefUse : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi body opq,
    q.instantiateTypes tys = some qi → qi.body = .structured body opq →
    ∃ D, Block.defUseWellFormed D (fun o : Expression.Ident =>
      ((runtimeFactoryOf s.factory (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome)
      (qi.contractWrapped body) = Bool.true
  axiomsTyVarFree : ∀ n, ∀ d ∈ p.declsBeforeProcedure n, ∀ e ∈ assumedExprs d,
    Lambda.annotTyVars e = []
  blockTypeArgsNodup : ∀ block md, Decl.type (.data block) md ∈ p.decls → BlockTypeArgsNodup block
  datatypesApartKnown : DatatypesApartKnown p
  funcNamesNodup : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup
  prefixesCovered : s.identPrefixesTrusted = Bool.true → p.identPrefixesCovered = Bool.true
  prefixesRecorded : ∀ x ∈ p.internalNames, ∃ l ∈ p.knownIdentPrefixes,
    x.startsWith l = Bool.true ∧ (l = Strata.Name.internalPrefixOf x ∨ '@' ∉ l.toList)
  funcFormalsNodup : ∀ d ∈ p.decls, ∀ g ∈ d.funcs, g.toLFunc.inputs.keys.Nodup
  stateFnsLocal : StateFnsLocal s
  lemmaOpsAnnotated : ∀ l md, Decl.lemma l md ∈ p.decls →
    Lambda.OpsConsistent (runtimeFactoryOf s.factory p.decls) l.e
  funcsFvarsOnce : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e ∈ f.exprs, FvarsAnnotatedOnce e
  blockFieldsScoped : ∀ block md, Decl.type (.data block) md ∈ p.decls →
    BlockFieldTypesScoped block

/-- The facts every segment keeps give those but the order of the functions' operators. -/
theorem Base.toBaseNoOrder {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {p : Program} (h : Base moreFns s p) :
    BaseNoOrder moreFns s p :=
  { h with }

/-- **Every operator of every function of `p` is a function of the runtime factory of all of
    `p`'s declarations**: every operator a function's body, axioms and preconditions mention is a
    function of the state's factory or of some declaration of `p`. Lambda lifting declares the
    functions it lifts from a declaration just before it, so the axiom of a function lifted from
    a recursive function calls a function declared after it. -/
@[expose] def FuncOpsDeclaredIn (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs,
    ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr), ∀ o ∈ Lambda.LExpr.getOps e,
      ((runtimeFactoryOf s.factory p.decls)[o.name]?).isSome

/-- **The facts every segment from `totalized` on keeps**: those of `Base`, and every standard
    model of the declarations before any procedure expands to one of all of them
    (`modelsExpand`, `ProcModelsExpand`), trusted of the output of `precondElim`, the input of
    `seqTotalize`, and of the output of `monomorphizeFunctions`.
    `precondElim` guards each recursive body by its preconditions: before `precondElim` the body
    equation holds outside the preconditions too, where it may hold for no value. -/
structure BaseModels (moreFns : Lambda.Factory CoreLParams) (s : Transform.CoreTransformState)
    (p : Program) : Prop extends Base moreFns s p where
  modelsExpand : ProcModelsExpand s.factory p

/-- **The facts the segments from lambdaLift's output on keep**: those of `BaseNoOrder`, every
    standard model of the declarations before any procedure expanding to one of all of them
    (`modelsExpand`, as in `BaseModels`), and every operator of every function a function of the
    runtime factory of all the declarations (`funcOpsDeclaredIn`, `FuncOpsDeclaredIn`), in place
    of the order `Base.funcOpsDeclared` asks, which lambda lifting does not keep. -/
structure BaseModelsLifted (moreFns : Lambda.Factory CoreLParams)
    (s : Transform.CoreTransformState) (p : Program) : Prop extends BaseNoOrder moreFns s p where
  modelsExpand : ProcModelsExpand s.factory p
  funcOpsDeclaredIn : FuncOpsDeclaredIn s p

/-- **The shape of the procedure bodies the WP phase produces**, which the SSA phase needs: every
    structured body `lay` of a procedure `q` is in tree form (`Block.treeForm`), has an assertion
    or a cover in every arm of every `ite` (`Block.armsHaveChecks`), and each of its free variables
    is an entry parameter of `q` (`Procedure.entryParams`), an alias of one
    (`Procedure.oldAliases`), or neither assigned nor defined in `lay`, as a free variable of an
    obligation unit is. These are the first three conjuncts of
    `ObligationExtraction.WPPipelineEntryGates`, without its entry gates. -/
@[expose] def WPOutShape (p : Program) : Prop :=
  ∀ q md lay opq, Decl.proc q md ∈ p.decls → q.body = .structured lay opq →
    Imperative.Block.treeForm lay = Bool.true ∧ Imperative.Block.armsHaveChecks lay = Bool.true ∧
    ∀ x ∈ Imperative.Block.freeVars lay, x ∈ q.entryParams ∨ x ∈ q.oldAliases.map (·.1) ∨
      x ∉ Imperative.Block.modifiedOrDefinedVars lay false

/-- **A function of `F₀` that monomorphization keeps as it is**: it has no type parameter and
    every operator its expressions mention that is a function of `F₀` has none either. -/
@[expose] def MonoStable (F₀ : Lambda.Factory CoreLParams) (f : Lambda.LFunc CoreLParams) :
    Prop :=
  f.typeArgs = [] ∧ ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr),
    ∀ o ∈ Lambda.LExpr.getOps e, ∀ g, F₀[o.name]? = some g → g.typeArgs = []

/-- **The state's factory keeps the start factory**: the caller's functions `moreFns` extend
    Core's built-ins to a factory `F₀`. Before `seqTotalize` (`totalized = false`) every function
    of `F₀`, and from it on every function of `F₀` with its checked sequence operations replaced
    by their total twins (`SeqTotalize.totalizeFactory`, which keeps the built-ins), is the
    state's function of its name; from monomorphization on (`specialized = true`) only those
    monomorphization keeps as they are (`MonoStable`). Monomorphization drops each polymorphic
    function it specializes and rewrites the functions whose expressions mention one. -/
@[expose] def StartFactoryKept (moreFns : Lambda.Factory CoreLParams) (totalized specialized : Bool)
    (s : Transform.CoreTransformState) : Prop :=
  ∃ F₀, Core.Factory.addFactory moreFns = .ok F₀ ∧
    let F₁ := if totalized then Core.SeqTotalize.totalizeFactory F₀ else F₀
    ∀ (n : String) f, F₁[n]? = some f → (specialized = Bool.false ∨ MonoStable F₁ f) →
      s.factory[n]? = some f

/-- **The state's factory holds only what the start factory gives**, the bound opposite to
    `StartFactoryKept`, with its parameters: the caller's functions `moreFns` extend Core's
    built-ins to a factory `F₀`, and `F₁` is `F₀` before `seqTotalize` (`totalized = false`) and
    `SeqTotalize.totalizeFactory F₀` from it on.
    - Before monomorphization (`specialized = false`) every function of the state's factory is
      the function of `F₁` of its name.
    - From monomorphization on (`specialized = true`) there are a prefix `pfx` that starts with
      `NameMangling.monoPrefix` and a renaming `r` of operators, which keeps an operator or names
      it by the name of a copy of it (`MonomorphizeFunctions.mangledName pfx` of its own name at
      some types), such that every function of the state's factory is either the function of
      `F₁` of its name with its operators renamed by `r` (`MonomorphizeFunctions.renFn`), as
      monomorphization keeps a monomorphic function, or the polymorphic function of `F₁` of its
      name unchanged, as monomorphization keeps a polymorphic function of the factory, or a copy
      of a polymorphic function `g` of `F₁`: `g` instantiated by a type substitution
      (`MonomorphizeFunctions.monomorphizeFunction`), named
      `mangledName pfx` of `g`'s name at the substitution's types, with its operators renamed by
      `r`, marked as a copy of `g` (`MonomorphizeFunctions.markCopyOf`), with `g`'s evaluator.

    Monomorphization builds its output factory so (`MonomorphizeFunctions.updateFactory`);
    `seqTotalize` totalizes the state's factory; precondition elimination extends the state's
    factory while it runs and restores the one it started from; the other phases keep it. -/
@[expose] def StartFactoryBounded (moreFns : Lambda.Factory CoreLParams)
    (totalized specialized : Bool) (s : Transform.CoreTransformState) : Prop :=
  ∃ F₀, Core.Factory.addFactory moreFns = .ok F₀ ∧
    let F₁ := if totalized then Core.SeqTotalize.totalizeFactory F₀ else F₀
    if specialized then
      ∃ (pfx : String) (r : CoreIdent → Option Lambda.LMonoTy → CoreIdent),
        Core.NameMangling.monoPrefix.toList <+: pfx.toList ∧
        (∀ o ty, r o ty = o ∨
          ∃ τs, r o ty = ⟨MonomorphizeFunctions.mangledName pfx o.name τs, ()⟩) ∧
        ∀ (n : String) f, s.factory[n]? = some f →
          (∃ g, F₁[n]? = some g ∧ f = { g with toFunc := MonomorphizeFunctions.renFn r g.toFunc }) ∨
          (F₁[n]? = some f ∧ f.typeArgs ≠ []) ∨
          ∃ g ∈ F₁.toArray, g.typeArgs ≠ [] ∧ ∃ ts : MonomorphizeFunctions.TypeArgsSubstitution,
            f = { toFunc := MonomorphizeFunctions.markCopyOf g.name.name
                    (MonomorphizeFunctions.renFn r (MonomorphizeFunctions.monomorphizeFunction
                      g.toFunc ⟨MonomorphizeFunctions.mangledName pfx g.name.name ts.givenTypes, ()⟩
                      ts)),
                  concreteEval := g.concreteEval }
    else ∀ (n : String) f, s.factory[n]? = some f → F₁[n]? = some f

/-- **A function the start factory does not give breaks the bound**: a function of the state's
    factory under a name no function of `F₀` or of its totalization has, and not marked as a copy
    (`FuncAttr.monoCopyOf`), makes `StartFactoryBounded` false in every segment. -/
theorem not_startFactoryBounded {moreFns F₀ : Lambda.Factory CoreLParams}
    (hF₀ : Core.Factory.addFactory moreFns = .ok F₀) {s : Transform.CoreTransformState}
    {n : String} {f : Lambda.LFunc CoreLParams} (hf : s.factory[n]? = some f)
    (hn : F₀[n]? = none) (hnT : (Core.SeqTotalize.totalizeFactory F₀)[n]? = none)
    (hmark : ∀ b, Strata.DL.Util.FuncAttr.monoCopyOf b ∉ f.attr) (totalized specialized : Bool) :
    ¬ StartFactoryBounded moreFns totalized specialized s := by
  rintro ⟨F₀', hF₀', hB⟩
  obtain rfl : F₀' = F₀ := Except.ok.inj (hF₀'.symm.trans hF₀)
  have hN : (if totalized then Core.SeqTotalize.totalizeFactory F₀' else F₀')[n]? = none := by
    cases totalized <;> assumption
  cases specialized with
  | false => exact nomatch hN.symm.trans (hB n f hf)
  | true =>
    obtain ⟨pfx, r, -, -, hB⟩ := hB
    rcases hB n f hf with ⟨g, hg, -⟩ | ⟨hg, -⟩ | ⟨g, -, -, ts, rfl⟩
    · exact nomatch hN.symm.trans hg
    · exact nomatch hN.symm.trans hg
    · exact hmark _ (Array.mem_push_self ..)

/-- **The state's factory holds a polymorphic start-factory function only as it is**: the
    caller's functions `moreFns` extend Core's built-ins to a factory `F₀`, and a function of the
    state's factory named like a polymorphic function `f` of `F₀` totalized
    (`SeqTotalize.totalizeFactory`) is `f`. Monomorphization keeps a polymorphic function only
    when it does not specialize it, and then renames none of its operators. -/
@[expose] def StartPolyFnsAsIs (moreFns : Lambda.Factory CoreLParams)
    (s : Transform.CoreTransformState) : Prop :=
  ∀ F₀, Core.Factory.addFactory moreFns = .ok F₀ → ∀ (n : String) f g,
    (Core.SeqTotalize.totalizeFactory F₀)[n]? = some f → f.typeArgs ≠ [] →
      s.factory[n]? = some g → g = f

/-- **The state's factory names no function like a function generated for a datatype of the
    program, outside the start factory**: the caller's functions `moreFns` extend Core's
    built-ins to a factory `F₀`, and every function generated for a datatype of `p` (`dtFns`)
    whose name the state's factory has is named like a function of `F₀` totalized
    (`SeqTotalize.totalizeFactory`). Monomorphization names its copies apart from these
    generated functions. -/
@[expose] def CopyNamesApartDatatypes (moreFns : Lambda.Factory CoreLParams)
    (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ F₀, Core.Factory.addFactory moreFns = .ok F₀ → ∀ g ∈ p.decls.flatMap dtFns,
    (s.factory[g.name.name]?).isSome →
      ((Core.SeqTotalize.totalizeFactory F₀)[g.name.name]?).isSome

/-- **The program's expressions are typed and scoped**: every expression carries a type on each
    operator and free variable (`ProgramFact.typeAnnotated`), and every operator the structured
    body and the contract of a procedure mention is a function of the state's factory or of a
    declaration before the procedure. Carried from `.typed` on; for CFG bodies, which
    `assertNoCFGBodies` refuses, type checking's annotation is the open `TypeCheckCFGAnnotated`. -/
@[expose] def ScopedAnnotated (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ProgramFact.typeAnnotated.holds p ∧
  ∀ q md ss opq, Decl.proc q md ∈ p.decls → q.body = .structured ss opq →
    ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
      q.spec.postconditions.values.map (·.expr), ∀ o ∈ Lambda.LExpr.getOps e,
      ((runtimeFactoryOf s.factory (p.declsBeforeProcedure q.header.name.name))[o.name]?).isSome

/-- **Every operator is annotated at an instance of its signature** (`Lambda.OpsConsistent` over
    the state's factory), in every expression of the program (structured bodies and contracts of
    procedures, and the other declarations); in particular every occurrence of the checked
    sequence operations, which `seqTotalize` renames. The same of the caller's functions is
    trusted (`CallerFunctionsTrusted`). Carried from `.typed` to `seqTotalize`'s input. -/
@[expose] def OpsAnnotated (s : Transform.CoreTransformState) (p : Program) : Prop :=
  (∀ d ∈ p.decls, d.kind ≠ .proc → ∀ e ∈ d.ownExprs, Lambda.OpsConsistent s.factory e) ∧
  ∀ q md ss opq, Decl.proc q md ∈ p.decls → q.body = .structured ss opq →
    ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
      q.spec.postconditions.values.map (·.expr), Lambda.OpsConsistent s.factory e

/-- **What Simplify needs of its input**, in the state `s`: the factory
    `Simplify.programFactory` builds from the program evaluates as it denotes at the calls
    Simplify makes (`SimplifyEvalSoundWF`), and every expression of every structured body is
    well typed over it, under the types of the
    procedure's parameters and of the `old` snapshots of its in-out parameters, extended scope by
    scope (`Simplify.Block.exprsOKIn`). Carried from `genOpaqueTypeParams` on, once no procedure
    is polymorphic and before any obligation unit exists, up to Simplify's output. -/
@[expose] def SimplifyReady (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ F s₁, (Core.Simplify.programFactory p).run s = (.ok F, s₁) →
    SimplifyEvalSoundWF F ∧
    ∀ q md ss opq, Decl.proc q md ∈ p.decls → q.body = .structured ss opq →
      Core.Simplify.Block.exprsOKIn F (fun x => q.paramTys.lookup x) ss

/-- **Every program function is a well-formed user function** over the factory of all the
    program's declarations (`UserFuncWF`: no concrete evaluator, not a constructor, a body well
    typed at the output type, annotating its parameters with their types, with consistent
    operator annotations), the fact from which the soundness of Simplify's factory follows. -/
@[expose] def ProgramFuncsWF (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, Core.UserFuncWF (runtimeFactoryOf s.factory p.decls) f.toLFunc

/-- **The bodies are typed for the WP phase, procedure by procedure**: the contract-wrapped
    structured body of every procedure without type parameters is well typed under its parameter
    types, and that of an obligation unit under some typing. Once no procedure is polymorphic it
    is `WPPhaseInputWellTyped`, the premise of the WP phase; stated per procedure, a phase that
    drops procedures, as the filters do, keeps it. -/
@[expose] def MonoBodiesTyped (p : Program) : Prop :=
  ∀ q md body opq, Decl.proc q md ∈ p.decls → q.header.typeArgs = [] →
    q.body = .structured body opq →
    if WP.isObligationUnit q then ∃ Γ, Statements.WellTyped Γ (q.contractWrapped body)
    else Statements.WellTyped (fun x => Imperative.WP.Tys.get? q.paramTys x)
      (q.contractWrapped body)

/-- **Every structured body is well typed under some typing**, the form of the bodies after the
    SSA phase, whose obligation procedures have no parameters. -/
@[expose] def SomeTypingBodiesTyped (p : Program) : Prop :=
  ∀ q md body opq, Decl.proc q md ∈ p.decls → q.body = .structured body opq →
    ∃ Γ, Statements.WellTyped Γ body

/-- `p` declares no lemma. -/
@[expose] def NoLemmas (p : Program) : Prop :=
  ∀ l md, Decl.lemma l md ∉ p.decls

/-- **Every datatype declaration of `p` precedes every procedure of `p`** in `p.decls`, so the
    declarations before any procedure hold every datatype of the program. -/
@[expose] def DatatypesBeforeProcs (p : Program) : Prop :=
  p.decls.Pairwise fun a b => ∀ q md block md', a = .proc q md → b ≠ .type (.data block) md'

/-- **No lemma has a type variable in its annotations** (`Lambda.annotTyVars`), as
    `genOpaqueTypeParams` replaces every type variable of a lemma by an opaque type
    (`closeLemmaTypeVarsAvoiding`). -/
@[expose] def LemmasTyVarFree (p : Program) : Prop :=
  ∀ l md, Decl.lemma l md ∈ p.decls → Lambda.annotTyVars l.e = []

/-! ## The annotations of the expressions of a statement list -/

open Lambda in
/-- Every type variable of every annotation of `e` is in `A`. -/
@[expose] def TyVarsIn (A : String → Prop) (e : Expression.Expr) : Prop :=
  ∀ a ∈ annotTyVars e, A a

/-! ## Ground annotations and signatures of the program's declarations -/

section GroundAnnots

open Lambda

/-- **Every type parameter of every function of `p` occurs in the function's signature.** -/
@[expose] def ProgSigTypeArgs (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ a ∈ f.typeArgs,
    a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output f.inputs.values)

/-- **Every type variable of an annotation of a declaration of `p` other than a lemma is a type
    parameter of that declaration**: of its procedure, for the contract clauses and the
    expressions of a structured body (`TyVarsIn`, `ExprsSat`); of its function, for the
    expressions of a function (`Function.exprs`). An axiom and the expressions of a `distinct`
    declaration have no type parameter, so their annotations are ground. A lemma is left out: a
    termination lemma names the type parameters of a callee its call does not determine with
    fresh type variables, which `genOpaqueTypeParams` closes. -/
structure ProgAnnotsGround (p : Program) : Prop where
  /-- The contract clauses and structured body of a procedure annotate over its type
      parameters. -/
  procs : ∀ q md, Decl.proc q md ∈ p.decls →
    (∀ c ∈ q.spec.preconditions.values ++ q.spec.postconditions.values,
      TyVarsIn (· ∈ q.header.typeArgs) c.expr) ∧
    ∀ ss o, q.body = .structured ss o → ExprsSat (TyVarsIn (· ∈ q.header.typeArgs)) ss
  /-- The expressions of a function annotate over its type parameters. -/
  funcs : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e ∈ f.exprs, TyVarsIn (· ∈ f.typeArgs) e
  /-- An axiom has ground annotations. -/
  axioms : ∀ a md, Decl.ax a md ∈ p.decls → annotTyVars a.e = []
  /-- The expressions of a `distinct` declaration have ground annotations. -/
  distinct : ∀ n es md, Decl.distinct n es md ∈ p.decls → ∀ e ∈ es, annotTyVars e = []

/-- **Every type variable of an annotation of a function of `p` is a type parameter of that
    function**: the body, axioms, preconditions and measure (`Function.exprs`) of every function
    of every declaration of `p` (`Decl.funcs`) annotate over its type parameters, as the field
    `ProgAnnotsGround.funcs` states. -/
@[expose] def ProgFuncAnnotsGround (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e ∈ f.exprs, TyVarsIn (· ∈ f.typeArgs) e

/-- **Every type variable of an annotation or a declared type of a procedure of `p` is a type
    parameter of that procedure**: its contract clauses and the expressions of its structured
    body (`ExprsSat`) annotate over its type parameters (`TyVarsIn`), as
    `ProgAnnotsGround.procs` states; the types of its parameters mention only its type
    parameters; and every `init` of its structured body declares at a monotype over its type
    parameters (`Statements.AllDeclTys`). On a procedure without type parameters, every
    annotation and declared type is free of type variables. -/
@[expose] def ProgProcAnnotsOver (p : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ p.decls →
    (∀ c ∈ q.spec.preconditions.values ++ q.spec.postconditions.values,
      TyVarsIn (· ∈ q.header.typeArgs) c.expr) ∧
    (∀ ss o, q.body = .structured ss o → ExprsSat (TyVarsIn (· ∈ q.header.typeArgs)) ss) ∧
    (∀ x ∈ q.header.inputs.toList ++ q.header.outputs.toList,
      ∀ a ∈ LMonoTy.freeVars x.2, a ∈ q.header.typeArgs) ∧
    ∀ ss o, q.body = .structured ss o →
      Statements.AllDeclTys (fun ty => ∃ τ, ty = .forAll [] τ ∧
        ∀ a ∈ LMonoTy.freeVars τ, a ∈ q.header.typeArgs) ss

/-- **The operators of `e` whose names satisfy `N` are annotated over the type variables `A`**,
    if annotated. -/
@[expose] def OpsOver (N A : String → Prop) (e : Expression.Expr) : Prop :=
  ∀ y ∈ opNodes e, N y.1.name → ∀ t, y.2 = some t → ∀ a ∈ LMonoTy.freeVars t, A a

/-- **`n` names a function `p` declares.** -/
@[expose] def ProgFuncName (p : Program) (n : String) : Prop :=
  ∃ d ∈ p.decls, ∃ f ∈ d.funcs, f.name.name = n

/-- **The operators of `p` named in `N` are annotated over the type parameters of their
    declaration**, and `N` holds of every function `p` declares: in a procedure, over its type
    parameters, in its contract clauses and the expressions of a structured body; in a
    function, over its type parameters; in an axiom and the expressions of a `distinct`
    declaration, at ground types. A lemma is left out. -/
structure ProgOpsOver (N : String → Prop) (p : Program) : Prop where
  /-- The contract clauses and structured body of a procedure annotate the operators named in
      `N` over its type parameters. -/
  procs : ∀ q md, Decl.proc q md ∈ p.decls →
    (∀ c ∈ q.spec.preconditions.values ++ q.spec.postconditions.values,
      OpsOver N (· ∈ q.header.typeArgs) c.expr) ∧
    ∀ ss o, q.body = .structured ss o → ExprsSat (OpsOver N (· ∈ q.header.typeArgs)) ss
  /-- The expressions of a function annotate the operators named in `N` over its type
      parameters. -/
  funcs : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e ∈ f.exprs, OpsOver N (· ∈ f.typeArgs) e
  /-- An axiom annotates the operators named in `N` at ground types. -/
  axioms : ∀ a md, Decl.ax a md ∈ p.decls → OpsOver N (fun _ => False) a.e
  /-- The expressions of a `distinct` declaration annotate the operators named in `N` at ground
      types. -/
  distinct : ∀ n es md, Decl.distinct n es md ∈ p.decls → ∀ e ∈ es, OpsOver N (fun _ => False) e
  /-- `N` holds of every function the program declares. -/
  names : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, N f.name.name

/-- **No function `p` declares has a type variable in its annotations** (`Lambda.annotTyVars`):
    the body, axioms, preconditions and measure (`LFuncG.exprs`) of every function of every
    declaration of `p` (`Decl.funcs`), the members of a recursive block included, annotate at
    ground types only, as the lemmas do from `monomorphic` on (`LemmasTyVarFree`). -/
@[expose] def ProgFuncsTyVarFree (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ f ∈ d.funcs, ∀ e ∈ f.toLFunc.exprs, annotTyVars e = []

end GroundAnnots

/-- **The program is well typed over the state's factory**: in some context whose known types
    extend Core's and are not named like an opaque type `genOpaqueTypeParams` generates
    (`GenOpaqueTypeParams.IsOpq`) and that registers each of its datatypes at its number of
    type parameters (`LContext.DatatypesKnown`), with its functions replaced by the state's
    factory and no variable in scope, the program is well typed (`TypeSpec.ProgramWellTyped`),
    and the state's factory is well formed (`StateFactoryWF`). These are the typing premises of
    `PhasePreservesWellTypedWhen`, with the context's functions read off the state, and the
    premise of `genOpaqueTypeParams`' typing result on the context's known types. A phase that
    keeps the program well typed in the same context keeps the conditions on its known types and
    datatypes. -/
@[expose] def TypedOverState (s : Transform.CoreTransformState) (p : Program) : Prop :=
  (∃ C : Lambda.LContext CoreLParams, Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes ∧
    Lambda.LContext.KnownTypesAll (fun n => GenOpaqueTypeParams.IsOpq n = Bool.false) C ∧
    C.DatatypesKnown ∧ TypeSpec.ProgramWellTyped { C with functions := s.factory } [] p) ∧
  StateFactoryWF s.factory

/-- **The program with each procedure closed over the variables `vs` gives for its name**: every
    procedure `q` with the variables `vs q.header.name` added after its outputs, so that its
    body and postconditions are typed with them in scope (`TypeSpec.procBodyScopes`); every
    other declaration as it is. A passive procedure reads the entry values of its variables as
    free variables that it declares nowhere; closed over them, at the types it annotates them
    with, it is well typed. Added as outputs of a procedure without inputs, they meet
    `Procedure.Header.oldNamesFresh` whatever their names: it asks only that no parameter be the
    `old` form of an input. -/
@[expose] def closeProcs (vs : CoreIdent → @Lambda.LMonoTySignature Unit) (p : Program) : Program :=
  { p with decls := p.decls.map fun
      | .proc q md =>
        .proc { q with header := { q.header with outputs := q.header.outputs ++ vs q.header.name } }
          md
      | d => d }

/-- **The invariant of segment `k`**: the facts every segment keeps (`Base`, with expanding
    standard models from `totalized` on, `BaseModels`, and from `lifted` on with the functions'
    operators declared anywhere in the program in place of up to the function,
    `BaseModelsLifted`, and the start
    factory kept in the state's, `StartFactoryKept`, totalized from `totalized` on and restricted
    to what monomorphization keeps from `specialized` on, and the state's factory bounded by the
    start factory, `StartFactoryBounded`, with monomorphization's renamings and copies from
    `specialized` on, where the state holds polymorphic start-factory functions only as they are,
    `StartPolyFnsAsIs`, and names no function like a datatype function of the program outside
    the start factory, `CopyNamesApartDatatypes`) and the facts the phases before segment
    `k` establish. Up to `loopFree`, polymorphic procedures' bodies are typed with their type
    variables replaced by ground types (`PolyBodiesTyped`), and typed by the type checker's rules
    with what Simplify needs at every instance (`PolyReady`), which `genOpaqueTypeParams` reads.
    From `typed` on, expressions are annotated and scoped (`ScopedAnnotated`); from `typed` to
    `callFree` every operator is annotated at an instance of its signature (`OpsAnnotated`), which
    `seqTotalize` reads, and what precondition elimination reads holds (`CallFreeReady`). In
    `typed` the call graph the state caches, if any, has the program's callee closures
    (`CallGraphCached`), as the first procedure filter reads and leaves it, and the marked
    well-formedness procedures call nothing (`MarkedProcsCallFree`), from the written program.
    The facts of the type-checked program and the written program a phase reads are carried
    from `typed` up to that phase's input: those `callElim` reads up to `structured`
    (`CheckedToStructured`), `termCheck` and `precondElim` up to `callFree`
    (`CheckedToCallFree`), the second filter, `insertLoopInvariantAsserts` and `loopElim` up to
    `totalized` (`CheckedToTotalized`), `genOpaqueTypeParams` up to `loopFree` (`CheckedToLoopFree`),
    `monomorphizeFunctions` up to `monomorphic` (`CheckedToMonomorphic`), `simplify` and
    `nondetElim` up to `specialized` (`CheckedToSpecialized`, which also carries that the
    functions of the state's factory keep constructor-built values, `StateFactoryKeepsCtors`);
    each structure extends the next.
    No program function is a constructor from `simplified` on (`FuncsNotConstr`), and no
    constant of the program holds a datatype value from `simplified` on
    (`ProgramConstsNoData`), which SSA's constant folding reads; no procedure has a parameter
    from `passive` on (`NoProcParams`). Every body is
    structured from `structured` on, has no call from `callFree` on and no loop from `loopFree`
    on; no procedure is polymorphic and no lemma has a type variable (`LemmasTyVarFree`) from
    `monomorphic` on, and in `monomorphic` no lemma has a type parameter (`noPolymorphicLemmas`);
    no lemma is left and every datatype declaration precedes every procedure
    (`DatatypesBeforeProcs`) from `lemmaFree` on;
    no procedure has a contract from `contractFree` on. From `callFree` on the operators of every
    axiom, lemma and `distinct` declaration are declared before it (`PropOpsDeclared`), so that
    reading them over the declarations before a procedure and over all declarations agree.
    From `typed` through `lifted` the operators of every function measure are declared up to
    its declaration (`FuncMeasureOpsDeclared`: a field of `CheckedToSpecialized` from `typed` to
    `specialized`, the last conjunct from `simplified` to `lifted`), which `lambdaLift` reads:
    it lifts lambdas out of measures, so the lifted functions' operators must be declared before
    them.
    Program functions are well-formed user
    functions (`ProgramFuncsWF`) up to `specialized`, and what Simplify needs (`SimplifyReady`)
    holds in `monomorphic` and `specialized`. Every type parameter of a program function occurs
    in its signature (`ProgSigTypeArgs`) up to `monomorphic`; the annotations of every
    declaration but a lemma are over its type parameters (`ProgAnnotsGround`) in `typed` and
    `structured`, and from `callFree` to `monomorphic` so are the annotations of the operators
    naming program functions (`ProgOpsOver`), which monomorphization reads, and those of the
    program's functions are over their type parameters (`ProgFuncAnnotsGround`), as are those of
    every operator (`ProgOpsOver (fun _ => True)`); from `callFree` on those of every
    procedure's contract clauses and structured body, its parameter types and the types its
    body declares are over its type parameters (`ProgProcAnnotsOver`), which
    `genOpaqueTypeParams` reads, so that from `monomorphic` on they are free of type
    variables; from `specialized`
    on no program function has a type variable in its annotations (`ProgFuncsTyVarFree`).
    Bodies are typed for the WP phase (`MonoBodiesTyped`) up to `lemmaFree`, typed with their
    entry names as the WP phase leaves them (`WPPipelineEntryWellTyped`) and of the shape
    `WPOutShape` in `contractFree`, and typed under some typing (`SomeTypingBodiesTyped`) from
    `passive` on. From `passive` on every `ite` arm has an assertion or a cover, every variable
    is written once, and bodies are in obligation form. `lifted` has the facts of `passive` with
    `BaseModelsLifted` in place of `BaseModels`; in `final` no variable is named like a
    function of the program or of the state's factory (`ObligationExtraction.separated` leaves
    the program as it is). In every segment the program is well typed over the state's factory
    (`TypedOverState`), from type checking's output on: up to `contractFree` the program itself,
    from `passive` on the program with each procedure closed over some variables (`closeProcs`),
    among them those its body reads without declaring them. -/
@[expose] def Inv (moreFns : Lambda.Factory CoreLParams) :
    Segment → Transform.CoreTransformState → Program → Prop
  | .typed, s, p => Base moreFns s p ∧
      (StartFactoryKept moreFns Bool.false Bool.false s ∧
        StartFactoryBounded moreFns Bool.false Bool.false s) ∧
      MonoBodiesTyped p ∧ (ProgramFuncsWF s p ∧ ProgAnnotsGround p ∧ ProgSigTypeArgs p) ∧
      PolyBodiesTyped p ∧ CallFreeReady s p ∧ PolyReady s p ∧ CallGraphCached s p ∧
      ScopedAnnotated s p ∧ OpsAnnotated s p ∧ CheckedToStructured s p ∧ MarkedProcsCallFree p ∧
      TypedOverState s p
  | .structured, s, p => Base moreFns s p ∧
      (StartFactoryKept moreFns Bool.false Bool.false s ∧
        StartFactoryBounded moreFns Bool.false Bool.false s) ∧
      ScopedAnnotated s p ∧ OpsAnnotated s p ∧ MonoBodiesTyped p ∧
      (ProgramFuncsWF s p ∧ ProgAnnotsGround p ∧ ProgSigTypeArgs p) ∧
      ProgramFact.noCFGBodies.holds p ∧
      PolyBodiesTyped p ∧ CallFreeReady s p ∧ PolyReady s p ∧ CheckedToStructured s p ∧
      TypedOverState s p
  | .callFree, s, p => Base moreFns s p ∧
      (StartFactoryKept moreFns Bool.false Bool.false s ∧
        StartFactoryBounded moreFns Bool.false Bool.false s) ∧
      ScopedAnnotated s p ∧ OpsAnnotated s p ∧ MonoBodiesTyped p ∧
      (ProgramFuncsWF s p ∧ ProgOpsOver (ProgFuncName p) p ∧ ProgSigTypeArgs p ∧
        ProgFuncAnnotsGround p ∧ ProgOpsOver (fun _ => True) p ∧ ProgProcAnnotsOver p) ∧
      ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧
      PolyBodiesTyped p ∧ CallFreeReady s p ∧ PolyReady s p ∧ CheckedToCallFree s p ∧
      PropOpsDeclared s p ∧
      TypedOverState s p
  | .totalized, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.false s ∧
        StartFactoryBounded moreFns Bool.true Bool.false s) ∧
      ScopedAnnotated s p ∧ MonoBodiesTyped p ∧
      (ProgramFuncsWF s p ∧ ProgOpsOver (ProgFuncName p) p ∧ ProgSigTypeArgs p ∧
        ProgFuncAnnotsGround p ∧ ProgOpsOver (fun _ => True) p ∧ ProgProcAnnotsOver p) ∧
      ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧
      PolyBodiesTyped p ∧ PolyReady s p ∧ CheckedToTotalized s p ∧ PropOpsDeclared s p ∧
      TypedOverState s p
  | .loopFree, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.false s ∧
        StartFactoryBounded moreFns Bool.true Bool.false s) ∧
      ScopedAnnotated s p ∧ MonoBodiesTyped p ∧
      (ProgramFuncsWF s p ∧ ProgOpsOver (ProgFuncName p) p ∧ ProgSigTypeArgs p ∧
        ProgFuncAnnotsGround p ∧ ProgOpsOver (fun _ => True) p ∧ ProgProcAnnotsOver p) ∧
      ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧ ProgramFact.noLoops.holds p ∧
      PolyBodiesTyped p ∧ PolyReady s p ∧ CheckedToLoopFree s p ∧ PropOpsDeclared s p ∧
      TypedOverState s p
  | .monomorphic, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.false s ∧
        StartFactoryBounded moreFns Bool.true Bool.false s) ∧
      ScopedAnnotated s p ∧ MonoBodiesTyped p ∧
      (ProgramFuncsWF s p ∧ ProgOpsOver (ProgFuncName p) p ∧ ProgSigTypeArgs p ∧
        ProgFuncAnnotsGround p ∧ ProgOpsOver (fun _ => True) p) ∧
      SimplifyReady s p ∧
      ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧ ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ ProgramFact.noPolymorphicLemmas.holds p ∧
        LemmasTyVarFree p ∧ ProgProcAnnotsOver p) ∧
      CheckedToMonomorphic s p ∧ PropOpsDeclared s p ∧
      TypedOverState s p
  | .specialized, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.true s ∧
        StartFactoryBounded moreFns Bool.true Bool.true s ∧ StartPolyFnsAsIs moreFns s ∧
        CopyNamesApartDatatypes moreFns s p) ∧
      ScopedAnnotated s p ∧ MonoBodiesTyped p ∧ ProgramFuncsWF s p ∧ SimplifyReady s p ∧
      ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧ ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ LemmasTyVarFree p ∧ ProgFuncsTyVarFree p ∧
        ProgProcAnnotsOver p) ∧
      CheckedToSpecialized s p ∧ PropOpsDeclared s p ∧
      TypedOverState s p
  | .simplified, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.true s ∧
        StartFactoryBounded moreFns Bool.true Bool.true s ∧ StartPolyFnsAsIs moreFns s ∧
        CopyNamesApartDatatypes moreFns s p) ∧
      ScopedAnnotated s p ∧ MonoBodiesTyped p ∧ ProgramFact.noCFGBodies.holds p ∧
      ProgramFact.noCalls.holds p ∧ ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ LemmasTyVarFree p ∧ ProgFuncsTyVarFree p ∧
        ProgProcAnnotsOver p) ∧
      (FuncsNotConstr p ∧ ProgramConstsNoData p) ∧ PropOpsDeclared s p ∧
      FuncMeasureOpsDeclared s p ∧
      TypedOverState s p
  | .lemmaFree, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.true s ∧
        StartFactoryBounded moreFns Bool.true Bool.true s ∧ StartPolyFnsAsIs moreFns s ∧
        CopyNamesApartDatatypes moreFns s p) ∧
      ScopedAnnotated s p ∧ MonoBodiesTyped p ∧ ProgramFact.noCFGBodies.holds p ∧
      ProgramFact.noCalls.holds p ∧ ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ LemmasTyVarFree p ∧ ProgFuncsTyVarFree p ∧
        ProgProcAnnotsOver p) ∧
      (NoLemmas p ∧ DatatypesBeforeProcs p) ∧
      (FuncsNotConstr p ∧ ProgramConstsNoData p) ∧ PropOpsDeclared s p ∧
      FuncMeasureOpsDeclared s p ∧
      TypedOverState s p
  | .contractFree, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.true s ∧
        StartFactoryBounded moreFns Bool.true Bool.true s ∧ StartPolyFnsAsIs moreFns s ∧
        CopyNamesApartDatatypes moreFns s p) ∧
      ScopedAnnotated s p ∧ ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧
      ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ LemmasTyVarFree p ∧ ProgFuncsTyVarFree p ∧
        ProgProcAnnotsOver p) ∧
      (NoLemmas p ∧ DatatypesBeforeProcs p) ∧
      ProgramFact.noProcedureContracts.holds p ∧ ObligationExtraction.WPPipelineEntryWellTyped p ∧
      WPOutShape p ∧ (FuncsNotConstr p ∧ ProgramConstsNoData p) ∧ PropOpsDeclared s p ∧
      FuncMeasureOpsDeclared s p ∧
      TypedOverState s p
  | .passive, s, p => BaseModels moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.true s ∧
        StartFactoryBounded moreFns Bool.true Bool.true s ∧ StartPolyFnsAsIs moreFns s ∧
        CopyNamesApartDatatypes moreFns s p) ∧
      ScopedAnnotated s p ∧ ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧
      ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ LemmasTyVarFree p ∧ ProgFuncsTyVarFree p ∧
        ProgProcAnnotsOver p) ∧
      (NoLemmas p ∧ DatatypesBeforeProcs p) ∧
      ProgramFact.noProcedureContracts.holds p ∧ SomeTypingBodiesTyped p ∧
      ProgramFact.armsHaveObligations.holds p ∧ ProgramFact.staticSingleAssignment.holds p ∧
      ProgramFact.hasObligationForm.holds p ∧ (FuncsNotConstr p ∧ ProgramConstsNoData p) ∧
      NoProcParams p ∧ PropOpsDeclared s p ∧ FuncMeasureOpsDeclared s p ∧
      ∃ vs, TypedOverState s (closeProcs vs p)
  | .lifted, s, p => BaseModelsLifted moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.true s ∧
        StartFactoryBounded moreFns Bool.true Bool.true s ∧ StartPolyFnsAsIs moreFns s ∧
        CopyNamesApartDatatypes moreFns s p) ∧
      ScopedAnnotated s p ∧ ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧
      ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ LemmasTyVarFree p ∧ ProgFuncsTyVarFree p ∧
        ProgProcAnnotsOver p) ∧
      (NoLemmas p ∧ DatatypesBeforeProcs p) ∧
      ProgramFact.noProcedureContracts.holds p ∧ SomeTypingBodiesTyped p ∧
      ProgramFact.armsHaveObligations.holds p ∧ ProgramFact.staticSingleAssignment.holds p ∧
      ProgramFact.hasObligationForm.holds p ∧ (FuncsNotConstr p ∧ ProgramConstsNoData p) ∧
      NoProcParams p ∧ PropOpsDeclared s p ∧ FuncMeasureOpsDeclared s p ∧
      ∃ vs, TypedOverState s (closeProcs vs p)
  | .final, s, p => BaseModelsLifted moreFns s p ∧
      (StartFactoryKept moreFns Bool.true Bool.true s ∧
        StartFactoryBounded moreFns Bool.true Bool.true s ∧ StartPolyFnsAsIs moreFns s ∧
        CopyNamesApartDatatypes moreFns s p) ∧
      ScopedAnnotated s p ∧ ProgramFact.noCFGBodies.holds p ∧ ProgramFact.noCalls.holds p ∧
      ProgramFact.noLoops.holds p ∧
      (ProgramFact.noPolymorphicProcedures.holds p ∧ LemmasTyVarFree p ∧ ProgFuncsTyVarFree p ∧
        ProgProcAnnotsOver p) ∧
      (NoLemmas p ∧ DatatypesBeforeProcs p) ∧
      ProgramFact.noProcedureContracts.holds p ∧ SomeTypingBodiesTyped p ∧
      ProgramFact.armsHaveObligations.holds p ∧ ProgramFact.staticSingleAssignment.holds p ∧
      ProgramFact.hasObligationForm.holds p ∧ ObligationExtraction.separated p s.factory = p ∧
      (FuncsNotConstr p ∧ ProgramConstsNoData p) ∧ NoProcParams p ∧ PropOpsDeclared s p ∧
      ∃ vs, TypedOverState s (closeProcs vs p)

/-- **The contextual-rewrite engine's table facts follow from the invariant** (to prove): in
    every segment, the factory `Simplify.programFactory` builds from the program without copy
    marks keeps Core's Boolean connectives and integer operations (`BuiltinsKept`, from
    `StartFactoryKept`, since monomorphization keeps a function's signature and evaluator, and
    `funcNamesFresh`) and has the generated datatype functions (`DatatypeFuncs`, from
    `funcNamesFresh`), as `contextualRewritePhase_overapproximates` asks (`FactoryFacts`). -/
@[expose] def RewriteFactoryFactsObligation : Prop :=
  ∀ (k : Segment) (s : Transform.CoreTransformState) (p : Program),
    Inv Lambda.FactoryG.default k s p →
    ∀ F s₁, (Core.Simplify.programFactory (Core.ContextualRewrite.withoutCopyMarks p)).run s =
        (.ok F, s₁) →
      Core.ContextualRewrite.FactoryFacts F p

/-! ## Routing entries -/

/-- The name of an entry of a Core program: a procedure's name, or the declarations. -/
inductive EntryName where
  | proc (name : String)
  | decls

/-- **What covers an entry of a phase's input in its output**: the entries with the given
    names, together, or nothing (`unchecked`: the entry is not checked, as a procedure a filter
    drops). -/
inductive EntryRoute where
  | covered (targets : List EntryName)
  | unchecked

/-- The names a route covers an entry by; none for `unchecked`. -/
@[expose] def EntryRoute.targets : EntryRoute → List EntryName
  | .covered ts => ts
  | .unchecked => []

/-- **A route followed by routes of the targets**: covered by the targets' targets when every
    target is covered, `unchecked` when the route or one target's route is. -/
@[expose] def EntryRoute.bind (r : EntryRoute) (f : EntryName → EntryRoute) : EntryRoute :=
  match r with
  | .unchecked => .unchecked
  | .covered ts =>
    match ts.mapM (fun t => match f t with | .covered us => some us | .unchecked => none) with
    | some uss => .covered uss.flatten
    | none => .unchecked

/-- Some run of at most `n` steps from entry `w` of `p` raises `t`. -/
@[expose] def RaisesAt (p : Program) (w : CoreEntryWithDecls) (n : Nat)
    (t : List (Event Expression)) : Prop :=
  ∃ cfg, (coreEventLangWithDecls (coreStartWithDecls p w).1).ReachesWithin n
    (coreStartWithDecls p w).2 t cfg

/-- The route that sends every entry to the entry with its name. -/
@[expose] def idRoute : EntryName → EntryRoute := fun n => .covered [n]

/-- **The assertions kept along a route, then along the targets' routes**: those `keep` keeps
    on the entry and `keep'` keeps on every target of its route. -/
@[expose] def RoutedKeep (route : EntryName → EntryRoute)
    (keep keep' : EntryName → AssertId Expression → Prop) :
    EntryName → AssertId Expression → Prop :=
  fun n a => keep n a ∧ ∀ t ∈ (route n).targets, keep' t a

/-! ## Specifications of entries -/

/-- **The contract of procedure `procName` of `p`, over the factory `base`, in models with
    standard maps**: `Core.Logic.Hoare.Procedure.contractTripleOverWhen` (the contract triple of
    every instance, with the procedure's conditions and runs read over `base` extended with the
    declarations before the procedure, `runtimeFactoryOf base (p.declsBeforeProcedure
    procName)`) with the triple asked only from entry environments
    whose model is standard (`StandardModel`: `select`, `update` and `mapConst` read as function
    application, update and the constant function, and `Sequence.contains` as membership, at
    every sort, and regular expressions as languages). The specification the wp pipeline proves
    is stated over these models: the evaluators decline map operations at key sorts containing
    `Map` and the semantics has no map extensionality, so in a model that is not standard an
    instance at `T = Map int int` of a polymorphic assertion `genOpaqueTypeParams` proves at an
    opaque type can fail. -/
abbrev contractTripleOverStd : Lambda.Factory CoreLParams → Program →
    Core.Logic.InitEnvWFParams → String → Prop :=
  Core.Logic.Hoare.Procedure.contractTripleOverWhen StandardModel

/-- **The contract over every model gives the contract over models with standard maps.** -/
theorem contractTripleOverStd_of (base : Lambda.Factory CoreLParams) (p : Program)
    (params : Core.Logic.InitEnvWFParams) (procName : String)
    (h : Core.Logic.Hoare.Procedure.contractTripleOver base p params procName) :
    contractTripleOverStd base p params procName :=
  Core.Logic.Hoare.Procedure.contractTripleOverWhen_mono (fun _ _ => trivial) base p params
    procName h

/-- **Mainline's `contractTriple` gives the contract over Core's factory in models with
    standard maps, from the entries that bind only the procedure's entry scope**
    (`Core.Logic.Hoare.Procedure.entryScopeAsPredicate` of each instance). -/
theorem contractTripleOverStd_coreFactory (p : Program) (params : Core.Logic.InitEnvWFParams)
    (procName : String) (h : Core.Logic.Hoare.Procedure.contractTriple p params procName) :
    Core.Logic.Hoare.Procedure.contractTripleOverWhen (fun ρ => StandardModel ρ ∧
      ∀ q tys qi, p.findProcByString? procName = some q → q.instantiateTypes tys = some qi →
        Core.Logic.Hoare.Procedure.entryScopeAsPredicate qi ρ) Core.Factory p params procName := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, fun tys proc hi => ⟨(h tys proc hi).1, ?_⟩⟩
  have hb := (h tys proc hi).2
  have hpre := Core.Logic.Hoare.Procedure.contractPre_iff_unscoped
  revert hb
  cases proc.body with
  | structured bss o =>
    exact fun hb => Core.Logic.Hoare.consequence _ params hb
      (fun ρ h => ⟨(hpre _ _ _).2 ⟨h.1, h.2.2.2 q tys proc hq hi⟩, h.2.1⟩) (fun _ h => h)
  | cfg cfg o =>
    exact fun hb ρE ρ₀ hp hinit =>
      hb ρE ρ₀ ⟨⟨(hpre _ _ _).2 ⟨hp.1.1, hp.1.2.2.2 q tys proc hq hi⟩, hp.1.2.1⟩, hp.2⟩ hinit
  | abstract => exact fun _ => trivial

/-- **The specification of the entry named `n` of `p`**, over the factory `base`, for the
    declarations entry's assertions `keep` admits, in models with standard maps
    (`StandardModel`). A procedure `p` declares meets its contract at every gate
    (`contractTripleOverStd`: from every entry environment with a standard model meeting its
    preconditions, every assertion of every finite run of its body holds, and every terminating,
    reachable run ends in its postconditions); a name `p` declares no procedure by asks nothing. The
    declarations entry's assertions (its lemmas) that `keep` admits hold on every bounded run
    from every declarations entry with a standard model. Both read the program over `base`
    extended with the declarations: a procedure's contract over the declarations before it
    (`contractTripleOverStd`), the declarations entry over all of them (`IsCoreEntryAt`). -/
@[expose] def EntrySpecHolds (keep : AssertId Expression → Prop)
    (base : Lambda.Factory CoreLParams) (p : Program) : EntryName → Prop
  | .proc n => ∀ q, p.findProcByString? n = some q →
      ∀ params, contractTripleOverStd base p params n
  | .decls => ∀ a ρ₀, IsCoreEntryAt base p (.decls ρ₀) → StandardModel ρ₀ → keep a →
      ∀ k t, RaisesAt p (.decls ρ₀) k t →
        Trace.AssertionValid Expression Imperative.BigStep.evalInterp a t

/-- **`p'` over `base'` carries the specifications of `p` over `base` back along `route`**: for
    every entry name whose route is `covered targets`, and every choice `keep'` of the
    declarations assertions kept on the targets, the specifications of the targets in `p'` give
    the specification of the entry in `p`, for the declarations assertions `keep` keeps on the
    entry and `keep'` keeps on every target. -/
@[expose] def RoutesSpecs (base : Lambda.Factory CoreLParams) (p : Program)
    (base' : Lambda.Factory CoreLParams) (p' : Program) (route : EntryName → EntryRoute)
    (keep : EntryName → AssertId Expression → Prop) : Prop :=
  ∀ n targets, route n = .covered targets →
    ∀ keep' : EntryName → AssertId Expression → Prop,
      (∀ t ∈ targets, EntrySpecHolds (keep' t) base' p' t) →
      EntrySpecHolds (fun a => keep n a ∧ ∀ t ∈ targets, keep' t a) base p n

/-- **`phase` carries specifications back along `route`, from what `pre` admits**
    (`RoutesSpecs`, over the factories of the states it starts and ends in). -/
@[expose] def PhaseRoutesSpecsFrom (pre : Transform.CoreTransformState → Program → Prop)
    (route : Program → Program → EntryName → EntryRoute)
    (keep : Program → Program → EntryName → AssertId Expression → Prop)
    (phase : PipelinePhase) : Prop :=
  ∀ s p s' p', pre s p → phase.Runs s p s' p' →
    RoutesSpecs s.factory p s'.factory p' (route p p') (keep p p')

/-! ## Phases that rewrite each procedure on its own -/

/-- **`p'` is `p` with each procedure rewritten on its own**: `p'` has the declarations of `p`,
    in order; each declaration other than a procedure is unchanged, and each procedure `q`
    becomes a procedure `q'` with the same name and metadata such that `C q q'`. It is not
    `List.Rel₂ (Decl.BodyRel R)`: the relation `R` of `Decl.BodyRel` relates two statement lists
    and does not see the procedure, while the relations the lifts use
    (`ProcedureContractReflectedShift`, `ProcedureContractReflectedStd`) read the procedure's
    type parameters and contract to relate the instances of its body. -/
@[expose] def ProcedureWise (C : Procedure → Procedure → Prop) (p p' : Program) : Prop :=
  List.Rel₂ (fun d d' => match d, d' with
    | .proc q md, .proc q' md' => md' = md ∧ q'.header.name = q.header.name ∧ C q q'
    | d, d' => d' = d) p.decls p'.decls

/-- **The validity of a target trace gives the validity of the last assertion of a related
    source trace**: whenever `R` relates `t` to `t'` and every assertion of `t'` is valid under
    `I'`, if `t` ends in an assertion (an `assert` or a `check` event), that assertion holds,
    under `I`, in every world in which the assumptions before it hold. Applied to every prefix of
    a run, it gives every assertion of the run, so a relation constraining only the last event
    qualifies. -/
@[expose] def LastAssertReflected (R : List (Event Expression) → List (Event Expression) → Prop)
    (I I' : Imperative.ConditionInterp Expression) : Prop :=
  ∀ t t', R t t' → Trace.AssertionsValid Expression I' t' →
    ∀ t₀ c, (t = t₀ ++ [Imperative.Event.assert c] ∨ t = t₀ ++ [Imperative.Event.check c]) →
      ∀ w, Trace.AssumptionsHold Expression I w t₀ → I.holds w c

/-! ## Free preconditions -/

/-- The command a configuration runs next, inside its sequences and blocks. -/
@[expose] def activeCmd? : Imperative.Config Expression Command → Option Command
  | .stmt (.cmd c) _ => some c
  | .seq inner _ => activeCmd? inner
  | .block _ _ inner => activeCmd? inner
  | _ => none

/-- **The free preconditions of every reached call hold** (trusted: Core's call semantics does not
    check them, and `callElim` assumes them). For every procedure `n` of `p` with a structured
    body, every instance of it, and every entry with a standard model (`StandardModel`, the models
    the specifications are read in) meeting its preconditions and the axioms before it (over `base`
    extended with the declarations before `n`) at any gate: at every configuration a
    run of its body reaches whose next command is a call, every free precondition of the callee,
    evaluated in the callee's entry frame, is `true`. A call inside a callee is reached through the
    callee's own entry. -/
@[expose] def FreeRequiresHold (base : Lambda.Factory CoreLParams) (p : Program) : Prop :=
  ∀ n q, p.findProcByString? n = some q → ∀ tys qi, q.instantiateTypes tys = some qi →
    ∀ bss opq, qi.body = .structured bss opq → ∀ params ρ₀, StandardModel ρ₀ →
      Core.Logic.Hoare.Procedure.contractPreUnscoped
        (runtimeFactoryOf base (p.declsBeforeProcedure n)) qi ρ₀ →
      Core.Specification.AxiomsBeforeProcedureDecl n p ρ₀ →
      (Core.Logic.EventLang.coreBlock p.findProcByString?).initEnvWF params
        [Imperative.Stmt.block "" bss #[]] ρ₀ →
      ∀ trace cfg, (Core.Logic.EventLang.coreBlock p.findProcByString?).traceStar
          ((Core.Logic.EventLang.coreBlock p.findProcByString?).stmtCfg
            [Imperative.Stmt.block "" bss #[]] ρ₀) trace cfg →
        ∀ m tyArgs callArgs md callee σAO, activeCmd? cfg = some (.call m tyArgs callArgs md) →
          Imperative.Calls.typeInstantiatedCallee p.findProcByString? m tyArgs = some callee →
          Core.CallEntry cfg.getEnv.factory cfg.getEnv.store callee callArgs σAO →
          ∀ lc ∈ callee.spec.preconditions.toList, lc.2.attr = .Free →
            Expression.eval cfg.getEnv.factory σAO lc.2.expr =
              some (HasBool.ttVal cfg.getEnv.factory)

/-! ## The per-phase obligations -/

/-- **The obligation of one phase**: from what `pre` admits, `phase` carries the specifications
    back along `route`, for the lemmas `keep` keeps (`PhaseRoutesSpecsFrom`), and each run from
    what `pre` admits ends in a state and program `post` admits. A phase that keeps its entries
    takes `idRoute` and keeps every lemma: it carries the specification of every entry (a
    procedure's contract, the lemmas' validity) back to the entry with its name. -/
@[expose] def PhaseSound (pre post : Transform.CoreTransformState → Program → Prop)
    (route : Program → Program → EntryName → EntryRoute)
    (keep : Program → Program → EntryName → AssertId Expression → Prop)
    (phase : PipelinePhase) : Prop :=
  PhaseRoutesSpecsFrom pre route keep phase ∧
    ∀ s p s' p', pre s p → phase.Runs s p s' p' → post s' p'

/-! ## Composing the phase obligations along a run -/

/-- **A phase with the precondition, postcondition, route and kept lemmas of its obligation**
    (`PhaseSound pre post route keep phase`). By default it routes every entry to the entry
    with its name and keeps every lemma. -/
structure PhaseSpec where
  phase : PipelinePhase
  pre : Transform.CoreTransformState → Program → Prop
  post : Transform.CoreTransformState → Program → Prop
  route : Program → Program → EntryName → EntryRoute := fun _ _ => idRoute
  keep : Program → Program → EntryName → AssertId Expression → Prop := fun _ _ _ _ => True

/-- What a run of the phases of `specs` must start from: the precondition of the first phase, and
    `exit` for no phase. -/
@[expose] def PhaseSpec.entry (exit : Transform.CoreTransformState → Program → Prop) :
    List PhaseSpec → Transform.CoreTransformState → Program → Prop
  | [] => exit
  | sp :: _ => sp.pre

/-- **Each phase's postcondition gives the next phase's precondition**: for every phase of
    `specs`, a run from what its precondition admits to what its postcondition admits ends in a
    program that, with the state the verifier's run continues from (`PhasesRunRecording`: the
    trust flag set after the phase), the next phase's precondition admits, and `exit` after the
    last phase. -/
@[expose] def PhaseSpecsLinked (exit : Transform.CoreTransformState → Program → Prop) :
    List PhaseSpec → Prop
  | [] => True
  | sp :: rest => (∀ s p s₁ p₁, sp.pre s p → sp.phase.Runs s p s₁ p₁ → sp.post s₁ p₁ →
      PhaseSpec.entry exit rest
        { s₁ with identPrefixesTrusted := sp.phase.nextIdentPrefixesTrusted s p₁ } p₁) ∧
    PhaseSpecsLinked exit rest

/-- **A run of the phases of `specs`, as the verifier runs them (`PhasesRunRecording`), with the
    composed route and kept lemmas**: each phase, run from `p` to `p₁`, contributes its route and
    kept lemmas from `p` to `p₁`; no phase routes every entry to itself and keeps every lemma. -/
inductive PhasesRunRouted : List PhaseSpec → Transform.CoreTransformState → Program →
    Transform.CoreTransformState → Program →
    (EntryName → EntryRoute) → (EntryName → AssertId Expression → Prop) → Prop
  | nil {s p} : PhasesRunRouted [] s p s p idRoute (fun _ _ => True)
  | cons {sp rest s p s₁ p₁ s' p' R K} :
      sp.phase.Runs s p s₁ p₁ →
      PhasesRunRouted rest
        { s₁ with identPrefixesTrusted := sp.phase.nextIdentPrefixesTrusted s p₁ } p₁ s' p' R K →
      PhasesRunRouted (sp :: rest) s p s' p'
        (fun n => (sp.route p p₁ n).bind R) (RoutedKeep (sp.route p p₁) (sp.keep p p₁) K)

/-- **Every run of the phases of `specs` has its composed route** (`PhasesRunRouted`). -/
theorem PhasesRunRecording.routed {specs : List PhaseSpec} {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : PhasesRunRecording (specs.map (·.phase)) s p s' p') :
    ∃ R K, PhasesRunRouted specs s p s' p' R K := by
  induction specs generalizing s p with
  | nil => cases h; exact ⟨_, _, .nil⟩
  | cons sp rest ih =>
    cases h with
    | cons hrun hrest =>
      obtain ⟨R, K, hr⟩ := ih hrest
      exact ⟨_, _, .cons hrun hr⟩

/-- **Phase obligations compose along a run**: when every phase of `specs` meets its obligation
    (`PhaseSound`) and each postcondition gives the next precondition, and `exit` after the
    last phase (`PhaseSpecsLinked`), a run of the phases from what the first precondition admits
    ends in what `exit` admits and carries the specifications back along its composed route, for
    its composed kept lemmas (`PhasesRunRouted`). Proved as `routedSpecsCompose_holds` in
    `WPPipelineSoundness/RoutedSpecsCompose.lean`. -/
@[expose] def RoutedSpecsComposeObligation : Prop :=
  ∀ (exit : Transform.CoreTransformState → Program → Prop) (specs : List PhaseSpec),
    (∀ sp ∈ specs, PhaseSound sp.pre sp.post sp.route sp.keep sp.phase) →
    PhaseSpecsLinked exit specs →
    ∀ s p s' p' R K, PhaseSpec.entry exit specs s p → PhasesRunRouted specs s p s' p' R K →
      exit s' p' ∧ RoutesSpecs s.factory p s'.factory p' R K

/-- **Type checking establishes the invariant**: a run of the type-checking phase from the
    start state over Core's factory (`wpStart Core.Factory p`) ends in a state and program
    `Inv .typed` admits, with Core's factory, when the written program `p` uses no name the
    pipeline generates (`ProgramNamesNotGenerated`) and marks no well-formedness procedure that
    calls (`MarkedProcsCallFree`), which it cannot derive, and when no body is a CFG: of the
    output without `--procedures`, where `assertNoCFGBodies` checks it right after type checking,
    and of the written program under `--procedures`, where the first procedure filter runs before
    that check and may drop such bodies. The correctness of type checking's graph analyses
    (`Program.CFGAnalysesCorrect`) needs no such fact (`Program.CFGAnalysesCorrect.of_correct`);
    whether the rest of the obligation does is open until it is proved. -/
@[expose] def TypeCheckSound (o : VerifyOptions) : Prop :=
  ∀ p s' p', ProgramNamesNotGenerated p → MarkedProcsCallFree p →
    (typeCheckPipelinePhase o (moreFns := Lambda.FactoryG.default)).Runs
      (wpStart Core.Factory p) p s' p' →
    (o.proceduresToVerify = none → ProgramFact.noCFGBodies.holds p') →
    (o.proceduresToVerify ≠ none → ProgramFact.noCFGBodies.holds p) →
    Inv Lambda.FactoryG.default .typed s' p' ∧ s'.factory = Core.Factory

/-- **No phase changes whether the state trusts the record of the claimed name prefixes** (to
    prove): a run of a phase of the default `--vcgen wp` order ends in a state whose
    `identPrefixesTrusted` is that of the state it started from. -/
@[expose] def TrustFlagKeptObligation : Prop :=
  ∀ (o : VerifyOptions), ∀ φ ∈ wpPhaseListWith o Lambda.FactoryG.default,
    ∀ s p s' p', φ.Runs s p s' p' → s'.identPrefixesTrusted = s.identPrefixesTrusted

/-- `eraseAscriptions`: within `.typed`, on programs without CFG bodies. It also carries
    forward what call elimination later assumes: the free preconditions of every reached call
    and the contract of each procedure, when they hold of the input, hold of the output. The
    programs are restricted to those without CFG bodies because `Inv .typed` types structured
    bodies only, and erasing an ascription can make a CFG body's assertion hold: on a CFG body
    `assert [a] ((5 : bool) == (5 : bool))` the condition does not type-check and evaluates to
    nothing, so the assertion fails, while its erasure `5 == 5` holds. -/
@[expose] def EraseAscriptionsSound : Prop :=
  PhaseSound
    (fun s p => Inv Lambda.FactoryG.default .typed s p ∧ ProgramFact.noCFGBodies.holds p)
    (fun s p => Inv Lambda.FactoryG.default .typed s p ∧ ProgramFact.noCFGBodies.holds p)
    (fun _ _ => idRoute) (fun _ _ _ _ => True) eraseAscriptionsPipelinePhase ∧
  ∀ s p s' p',
    Inv Lambda.FactoryG.default .typed s p ∧ ProgramFact.noCFGBodies.holds p →
    eraseAscriptionsPipelinePhase.Runs s p s' p' →
    (FreeRequiresHold s.factory p → FreeRequiresHold s'.factory p') ∧
    ∀ n, EntrySpecHolds (fun _ => True) s.factory p (.proc n) →
      EntrySpecHolds (fun _ => True) s'.factory p' (.proc n)

/-- `desugarAsserts`, the first phase after type checking: within `.typed`, on programs
    without CFG bodies; like `eraseAscriptions` (`EraseAscriptionsSound`), it also carries
    forward the free preconditions of every reached call and the contract of each procedure. A
    desugared structured body has the runs of the body, with the same events
    (`Imperative.BigStep.brun_desugarAsserts_iff`, `Imperative.BigStep.star_of_desugarAsserts`).
    -/
@[expose] def DesugarAssertsTypedSound : Prop :=
  PhaseSound
    (fun s p => Inv Lambda.FactoryG.default .typed s p ∧ ProgramFact.noCFGBodies.holds p)
    (fun s p => Inv Lambda.FactoryG.default .typed s p ∧ ProgramFact.noCFGBodies.holds p)
    (fun _ _ => idRoute) (fun _ _ _ _ => True) desugarAssertsPipelinePhase ∧
  ∀ s p s' p',
    Inv Lambda.FactoryG.default .typed s p ∧ ProgramFact.noCFGBodies.holds p →
    desugarAssertsPipelinePhase.Runs s p s' p' →
    (FreeRequiresHold s.factory p → FreeRequiresHold s'.factory p') ∧
    ∀ n, EntrySpecHolds (fun _ => True) s.factory p (.proc n) →
      EntrySpecHolds (fun _ => True) s'.factory p' (.proc n)

/-- The phases of the default `--vcgen wp` order from `eraseAscriptions` to `declObligations`,
    the last before the WP phase: those after `desugarAsserts` and before the VC generator. -/
@[expose] def wpNoAssertPhases (o : VerifyOptions) : List PipelinePhase :=
  eraseAscriptionsPipelinePhase :: ((procedureFilterPhases o).1 ++
  [ProgramFact.assertPhase .noCFGBodies, callElimPipelinePhase, termCheckPipelinePhase,
    precondElimPipelinePhase o.effectiveContractWF,
    seqTotalizePipelinePhase] ++ (procedureFilterPhases o).2 ++
  [insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
    genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase, simplifyPhase,
    NondetElim.nondetElimPipelinePhase, declObligationsPipelinePhase o Lambda.FactoryG.default])

/-- **The phases between `desugarAsserts` and the VC generator keep the fact
    `noAssertOnlyCheckAssume`** (proved as `noAssertsKept`): a run of a phase of
    `wpNoAssertPhases` on a program without `assert` (the fact's `Prop`, `Program.noAsserts`,
    `ProgramFact.noAssertOnlyCheckAssume_holds`) ends in one. The contracts of these phases claim
    the fact, and but for `termCheck`'s leave it unproved; a phase added there that emits an
    `assert` breaks it. -/
@[expose] def NoAssertsKeptObligation : Prop :=
  ∀ (o : VerifyOptions), ∀ φ ∈ wpNoAssertPhases o,
    ∀ s p s' p', ProgramFact.noAssertOnlyCheckAssume.holds p → φ.Runs s p s' p' →
      ProgramFact.noAssertOnlyCheckAssume.holds p'

/-- `assertNoCFGBodies`: from `.typed` to `.structured`. Proved as `assertNoCFGBodies_holds` in
    `WPPipelineSoundness/AssertNoCFGBodies.lean`. -/
@[expose] def AssertNoCFGBodiesSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .typed)
    (Inv Lambda.FactoryG.default .structured) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    (ProgramFact.assertPhase .noCFGBodies)

/-- `termCheck`: within `.callFree`. -/
@[expose] def TermCheckSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .callFree)
    (Inv Lambda.FactoryG.default .callFree) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    termCheckPipelinePhase

/-- `precondElim`, with the contract well-formedness mode of the options: within `.callFree`. -/
@[expose] def PrecondElimSound (o : VerifyOptions) : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .callFree)
    (Inv Lambda.FactoryG.default .callFree) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    (precondElimPipelinePhase o.effectiveContractWF)

/-- `seqTotalize`: from `.callFree`, on a program whose standard models expand
    (`ProcModelsExpand`, trusted of the output of `precondElim`) and that has no `assert`
    (`Program.noAsserts`, as `desugarAsserts` leaves it), to `.totalized`. -/
@[expose] def SeqTotalizeSound : Prop :=
  PhaseSound
    (fun s p => (Inv Lambda.FactoryG.default .callFree s p ∧ ProcModelsExpand s.factory p) ∧
      p.noAsserts)
    (Inv Lambda.FactoryG.default .totalized) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    seqTotalizePipelinePhase

/-- `insertLoopInvariantAsserts`: from `.totalized` to `.totalized`. -/
@[expose] def InsertLoopInvariantAssertsSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .totalized)
    (Inv Lambda.FactoryG.default .totalized) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    insertLoopInvariantAssertsPipelinePhase

/-- `loopElim`: from `.totalized`, on a program without `assert` (`Program.noAsserts`), to
    `.loopFree`. -/
@[expose] def LoopElimSound : Prop :=
  PhaseSound (fun s p => Inv Lambda.FactoryG.default .totalized s p ∧ p.noAsserts)
    (Inv Lambda.FactoryG.default .loopFree) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    loopElimPipelinePhase

/-- `genOpaqueTypeParams`: from `.loopFree` to `.monomorphic`; and, from what `Inv .loopFree`
    admits, every type it declares that its input does not is mentioned by no function of the
    state's factory, in its signature and annotations, nor in the sorts of the constants of its
    body, axioms and preconditions (which substituting a sort for it, `Lambda.LExpr.substOpaque`,
    leaves unchanged): the
    phase chooses the opaque and closing types it generates apart from the type names of the
    state's factory. -/
@[expose] def GenOpaqueTypeParamsSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .loopFree)
    (Inv Lambda.FactoryG.default .monomorphic) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    genOpaqueTypeParamsPipelinePhase ∧
  ∀ s p s' p', Inv Lambda.FactoryG.default .loopFree s p →
    genOpaqueTypeParamsPipelinePhase.Runs s p s' p' →
    ∀ tc md, Decl.type (.con tc) md ∈ p'.decls → (∀ md', Decl.type (.con tc) md' ∉ p.decls) →
      ∀ f ∈ s.factory.toArray, (∀ ty ∈ funcTys f, tc.name ∉ Lambda.getTypeRefs ty) ∧
        ∀ e ∈ f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr), ∀ σ,
          Lambda.LExpr.substOpaque (fun n => if n = tc.name then some σ else none) e = e

/-- **The copies of program functions every expression of every declaration of `p` names are
    placed before the declaration**: for every operator node of an expression of the declaration
    at index `i` (its statements' and its own) that names the polymorphic function declared at
    another index `didx`, at the type arguments `ts`, the declaration `copySlot` places the copy
    after is below `i`, and, for a procedure, below the number of declarations before the
    procedure. A node naming a function of the declaration itself (`didx = i`, a recursive call)
    is exempt: monomorphization copies such a call with the function's body, and `copySlot`
    starts at `didx`, so the condition could not hold of it. So every instance of a polymorphic
    function in a declaration other than its own names only types declared before it. In
    `rec function cnt<a>(x : a, n : int) : int decreases n { if int.le(n, 0) then 0 else
    cnt(x, int.sub(n, 1)) }; procedure P() { assert [t]: cnt(1, 0) == 0; }`, which the verifier
    proves, the recursive call of `cnt` is the only node that fails the condition, and it is
    exempt. Not every program of the invariant of
    `.monomorphic` has it: `copySlot` places a copy after the declarations of the types its type
    arguments name, which can follow a declaration whose expressions name the copy. In
    `function f<a>(x : a) : bool; procedure R() spec { requires forall z : Foo :: f(z); } { };
    procedure Q() { call R(); }; type Foo;` the copy of `f` at `Foo` goes after `Foo`, which
    follows `R`. -/
@[expose] def MonoCopiesPlacedBeforeAt (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ i d, p.decls[i]? = some d →
    ∀ e ∈ Statements.allExprs d.statements ++ d.ownExprs, ∀ o ty fdef didx ts,
      (o, ty) ∈ opNodes e →
      (Core.MonomorphizeFunctions.collectPolymorphicFuncDecls p s.factory).lookup s.factory
        o.name = some (fdef, .program didx) →
      didx ≠ i → Core.MonomorphizeFunctions.getTypeSubstitution fdef ty = some ts →
      Core.MonomorphizeFunctions.copySlot (Core.MonomorphizeFunctions.typeDeclIdx p) didx
          ts.givenTypes < i ∧
        ∀ q md, d = .proc q md →
          Core.MonomorphizeFunctions.copySlot (Core.MonomorphizeFunctions.typeDeclIdx p) didx
            ts.givenTypes < (p.declsBeforeProcedure q.header.name.name).length

/-- `monomorphizeFunctions`: from `.monomorphic` to `.specialized`, on programs with procedures
    too, from an input whose copies are placed before the declarations naming them
    (`MonoCopiesPlacedBeforeAt`, an obligation of the pipeline,
    `MonoCopiesPlacedObligation`), when the
    standard models of its output expand (`ProcModelsExpand`, trusted of its output by the
    top-level statement). That expansion is not kept from the input: the phase drops
    functions no ground instance uses and places each copy after the types its type arguments
    name, so a function can move past a procedure, and a premise vacuous at a procedure of the
    input can be false at the same procedure of the output. In
    `function g() : bool; rec function f<a>(x : a) : bool decreases 0 { if g() then true else
    !f(x) }; procedure P() { }; type Foo; axiom [ax]: forall x : Foo :: f(x) == f(x);`,
    every model of the declarations before `P` has
    `g = true`; in the output only `g` precedes `P`, and the copy of `f` at `Foo` follows `Foo`,
    so a model with `g = false` has no expansion. -/
@[expose] def MonomorphizeFunctionsSound : Prop :=
  PhaseSound
    (fun s p => Inv Lambda.FactoryG.default .monomorphic s p ∧ MonoCopiesPlacedBeforeAt s p)
    (fun s p => ProcModelsExpand s.factory p → Inv Lambda.FactoryG.default .specialized s p)
    (fun _ _ => idRoute) (fun _ _ _ _ => True)
    monomorphizeFunctionsPipelinePhase

/-- `simplify`: within `.specialized`. -/
@[expose] def SimplifySound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .specialized)
    (Inv Lambda.FactoryG.default .specialized) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    simplifyPhase

/-- `nondetElim`: from `.specialized` to `.simplified`. -/
@[expose] def NondetElimSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .specialized)
    (Inv Lambda.FactoryG.default .simplified) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    NondetElim.nondetElimPipelinePhase

/-- `wp`: from `.lemmaFree` to `.contractFree`. Its specification conjunct is where each
    postcondition, assumed nowhere and asserted at the end of the contract-wrapped body, becomes
    an assertion. -/
@[expose] def WPSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .lemmaFree)
    (Inv Lambda.FactoryG.default .contractFree) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    (wpPipelinePhase Lambda.FactoryG.default)

/-- `ssa`: from `.contractFree` to `.passive`. -/
@[expose] def SSASound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .contractFree)
    (Inv Lambda.FactoryG.default .passive) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    (ssaPipelinePhase Lambda.FactoryG.default)

/-- `wpLoop`, the rewrite loop: within `.passive`. -/
@[expose] def WPLoopSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .passive)
    (Inv Lambda.FactoryG.default .passive) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    (wpRewriteLoopPipelinePhase Lambda.FactoryG.default)

/-- `betaReduce`: within `.passive`. -/
@[expose] def BetaReduceSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .passive)
    (Inv Lambda.FactoryG.default .passive) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    betaReducePipelinePhase

/-- `contextualRewrite`: within `.passive`. -/
@[expose] def ContextualRewriteSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .passive)
    (Inv Lambda.FactoryG.default .passive) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    contextualRewritePhase

/-- `lambdaLift`: from `.passive` to `.lifted`. -/
@[expose] def LambdaLiftSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .passive)
    (Inv Lambda.FactoryG.default .lifted) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    (lambdaLiftPipelinePhase Lambda.FactoryG.default)

/-- `separateVarNames`: from `.lifted` to `.final`. -/
@[expose] def SeparateVarNamesSound : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .lifted)
    (Inv Lambda.FactoryG.default .final) (fun _ _ => idRoute) (fun _ _ _ _ => True)
    separateVarNamesPipelinePhase

/-- **The route of a procedure filter from `p` to `p'`**: a procedure `p'` keeps is covered by
    its entry in `p'`, a procedure it drops is not checked, and the declarations are covered by
    the declarations. -/
@[expose] def filterRoute (_p p' : Program) : EntryName → EntryRoute
  | .proc n => if (p'.findProcByString? n).isSome then .covered [.proc n] else .unchecked
  | .decls => .covered [.decls]

/-- **The assertions a procedure filter keeps**: every assertion of a procedure, and on the
    declarations entry the assertions other than a lemma of `p` that `p'` drops. -/
@[expose] def filterKeep (p p' : Program) : EntryName → AssertId Expression → Prop
  | .proc _, _ => True
  | .decls, a => (a.label, a.md) ∈ lemmaIds p.decls → (a.label, a.md) ∈ lemmaIds p'.decls

/-- **A procedure filter keeps the procedures it names**: every procedure of the input named in
    `ps` is a procedure of the output. -/
@[expose] def FilterKeepsListed (ps : List String) (b : Bool) : Prop :=
  ∀ s p s' p', (filterProceduresPipelinePhase ps b).Runs s p s' p' →
    ∀ n ∈ ps, (p.findProcByString? n).isSome → (p'.findProcByString? n).isSome

/-- The first `--procedures` filter, keeping the procedures `ps` names and their callees: within
    `.typed`; it keeps the procedures `ps` names (`FilterKeepsListed`); and it carries forward,
    from its input to its output, what call elimination assumes of its input: the free
    preconditions of every reached call holding (`FreeRequiresHold`), and the contract of each
    procedure name. -/
@[expose] def FilterProceduresFirstSound (ps : List String) : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .typed)
    (Inv Lambda.FactoryG.default .typed) filterRoute filterKeep
    (filterProceduresPipelinePhase ps) ∧
  FilterKeepsListed ps Bool.true ∧
  ∀ s p s' p',
    Inv Lambda.FactoryG.default .typed s p → (filterProceduresPipelinePhase ps).Runs s p s' p' →
    (FreeRequiresHold s.factory p → FreeRequiresHold s'.factory p') ∧
    ∀ n, EntrySpecHolds (fun _ => True) s.factory p (.proc n) →
      EntrySpecHolds (fun _ => True) s'.factory p' (.proc n)

/-- The second `--procedures` filter, keeping the procedures `ps` names and the lemmas a kept
    declaration lists: within `.totalized`; and it keeps the procedures `ps` names
    (`FilterKeepsListed`). -/
@[expose] def FilterProceduresSecondSound (ps : List String) : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .totalized)
    (Inv Lambda.FactoryG.default .totalized) filterRoute filterKeep
    (filterProceduresPipelinePhase ps (keepUnlistedLemmas := false)) ∧
  FilterKeepsListed ps Bool.false

/-- **The route of the declaration phase from `p`**: a procedure is covered by its entry, and the
    declarations by the declarations and the obligation procedure of each lemma of `p`, which has
    the lemma's name (`WP.lemmaUnit`). -/
@[expose] def declObligationsRoute (p _p' : Program) : EntryName → EntryRoute
  | .proc n => .covered [.proc n]
  | .decls => .covered (.decls :: (lemmaLabels p.decls).map .proc)

/-- `declObligations`: from `.simplified` to `.lemmaFree`, keeping every assertion. -/
@[expose] def DeclObligationsSound (o : VerifyOptions) : Prop :=
  PhaseSound (Inv Lambda.FactoryG.default .simplified)
    (Inv Lambda.FactoryG.default .lemmaFree) declObligationsRoute
    (fun _ _ _ _ => True) (declObligationsPipelinePhase o Lambda.FactoryG.default)

/-! ## `callElim` -/

/-- **Call elimination is sound modularly** (to prove, by induction on the height of a run's
    derivation; partial correctness, so a recursive call needs no termination argument). For a
    run of `callElim` from `p` to `p'` from what `Inv .structured` admits, on a program whose
    procedures are declared after the procedures they call or in one procedure block with them
    (`CalleesDeclaredBefore`), and procedure names `V`: when the free preconditions of every
    reached call hold (`FreeRequiresHold`), every procedure of `p'` named in `V` meets its
    contract in `p'`, whose calls are replaced by their callees' contracts, and every
    procedure of `p` not named in `V` meets its
    contract in `p`, every procedure of `p` named in `V` meets its contract in `p`, under Core's
    inline call semantics (`EvalCommandE`, rule `call_sem`); and the specification of the
    declarations entry, which `callElim` does not change, carries back. -/
@[expose] def CallElimModularSound : Prop :=
  ∀ s p s' p', Inv Lambda.FactoryG.default .structured s p → CalleesDeclaredBefore p →
    callElimPipelinePhase.Runs s p s' p' → FreeRequiresHold s.factory p →
    (∀ V : List String,
      (∀ n ∈ V, EntrySpecHolds (fun _ => True) s'.factory p' (.proc n)) →
      (∀ n ∉ V, EntrySpecHolds (fun _ => True) s.factory p (.proc n)) →
      ∀ n ∈ V, EntrySpecHolds (fun _ => True) s.factory p (.proc n)) ∧
    ∀ keep, EntrySpecHolds keep s'.factory p' .decls → EntrySpecHolds keep s.factory p .decls

/-- **Call elimination establishes the invariant of the call-free segment**: a run of `callElim`
    from what `Inv .structured` admits, on a program whose procedures are declared after the
    procedures they call or in one procedure block with them (`CalleesDeclaredBefore`), ends in
    a state and program `Inv .callFree` admits. -/
@[expose] def CallElimInvariantSound : Prop :=
  ∀ s p s' p', Inv Lambda.FactoryG.default .structured s p → CalleesDeclaredBefore p →
    callElimPipelinePhase.Runs s p s' p' → Inv Lambda.FactoryG.default .callFree s' p'

/-! ## Verification conditions -/

/-- **A path-condition entry of a verification condition type-checks** in the context `C` with
    the variable scopes `ts`: an assumption is a well-typed `bool`; a declared variable is
    declared in `ts` at its monotype, and its initializer, if any, has that type; the
    expressions of a `distinct` fact share one type. -/
@[expose] def PathEntryWellTyped (C : Lambda.LContext CoreLParams) (ts : TypeSpec.TypeScopes) :
    Imperative.PathConditionEntry Expression → Prop
  | .assumption _ e _ => TypeSpec.ExprWellTyped C ts e .bool
  | .varDecl x ty v => ∃ mty, ty = .forAll [] mty ∧ ts.find? x = some ty ∧
      ∀ e, v = .det e → TypeSpec.ExprWellTyped C ts e mty
  | .distinct _ es => ∃ mty, ∀ e ∈ es, TypeSpec.ExprWellTyped C ts e mty

/-- **A verification condition type-checks over the factory `F`**: in some context whose
    functions are `F` and whose known types extend Core's, and with some variable scopes, every
    entry of its assumptions type-checks (`PathEntryWellTyped`) and its goal is a well-typed
    `bool` (`TypeSpec.ExprWellTyped`): it has the type its annotations give, and each free
    variable is annotated with the type the scopes declare for it. -/
@[expose] def ObligationWellTyped (F : Lambda.Factory CoreLParams)
    (ob : ProofObligation Expression) : Prop :=
  ∃ (C : Lambda.LContext CoreLParams) (ts : TypeSpec.TypeScopes), C.functions = F ∧
    Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes ∧
    (∀ e ∈ ob.assumptions.flatten, PathEntryWellTyped C ts e) ∧
    TypeSpec.ExprWellTyped C ts ob.obligation .bool

/-- **A verification condition is valid over the factory `F`**: it type-checks over `F`
    (`ObligationWellTyped`), and no runtime factory over `F` with a standard model (any model of
    `F`'s functions reading `select`, `update`, `mapConst`, `contains` and the
    regular-expression operators as `StandardModel` asks), with any store, is a counterexample
    to it (`IsValuationObligationCex`: its assumptions reduce to `true` and its goal to
    `false`). An ill-typed verification condition is not valid, whatever the evaluator does with
    it. The models are those the specifications are read in. It is read for assertions only: a
    `cover` asks for a model, not for validity. -/
@[expose] def ObligationValidOver (F : Lambda.Factory CoreLParams)
    (ob : ProofObligation Expression) : Prop :=
  ObligationWellTyped F ob ∧
  ∀ (fac : Expression.Factory) (σ : SemanticStore Expression), fac.factory = F →
    StandardMaps fac.model.opInterp → StandardContains fac.model.opInterp →
    StandardRegex fac.model.opInterp →
    ¬ IsValuationObligationCex fac σ ob

/-- **Obligation extraction is sound over the runtime factory** on the programs the last
    segment admits: when every verification condition obligation extraction reads from `q` over
    the state's factory, other than a `cover`, is valid over the runtime factory of the state's
    factory extended with all the declarations of `q`, every entry of `q` meets its
    specification (`EntrySpecHolds`; the procedures of `q` have no contract, so a procedure's
    specification is the validity of its body's assertions). A procedure's specification is read
    over the declarations before it; `BaseModelsLifted.modelsExpand` expands a counterexample over
    those to one over all of them. -/
@[expose] def ObligationExtractionRuntimeSound : Prop :=
  ∀ (s : Transform.CoreTransformState) (q : Program) obs,
    Inv Lambda.FactoryG.default .final s q →
    obligationsOf q s.factory = .ok obs →
    (∀ ob ∈ obs, ob.property ≠ .cover →
      ObligationValidOver (runtimeFactoryOf s.factory q.decls) ob) →
    ∀ n, EntrySpecHolds (fun _ => True) s.factory q n

/-- **No counterexample to a verification condition over the factory `F`**: the second
    conjunct of `ObligationValidOver`, what the evaluator's answer says of a verification
    condition. -/
@[expose] def ObligationNoCexOver (F : Lambda.Factory CoreLParams)
    (ob : ProofObligation Expression) : Prop :=
  ∀ (fac : Expression.Factory) (σ : SemanticStore Expression), fac.factory = F →
    StandardMaps fac.model.opInterp → StandardContains fac.model.opInterp →
    StandardRegex fac.model.opInterp →
    ¬ IsValuationObligationCex fac σ ob

/-- **The verification conditions obligation extraction reads type-check** (to prove): on the
    programs the last segment admits, every verification condition obligation extraction reads
    from `q` over the state's factory, other than a `cover`, type-checks over the runtime factory
    of the state's factory extended with all the declarations of `q` (`ObligationWellTyped`).
    With it, the absence of counterexamples (`ObligationNoCexOver`) gives the validity
    `ObligationExtractionRuntimeSound` reads (`ObligationValidOver`). -/
@[expose] def ExtractedObligationsWellTypedObligation : Prop :=
  ∀ (s : Transform.CoreTransformState) (q : Program) obs,
    Inv Lambda.FactoryG.default .final s q →
    obligationsOf q s.factory = .ok obs →
    ∀ ob ∈ obs, ob.property ≠ .cover → ObligationWellTyped (runtimeFactoryOf s.factory q.decls) ob

/-- **`stringsToSmt` keeps the verification conditions sound** (to prove), the last phase: on a
    run from what `Inv .final` admits, when no verification condition obligation extraction reads
    from the output, other than a `cover`, has a counterexample over the runtime factory of the
    output's state and declarations, none read from the input has one over the input's. The
    verification conditions the solver reads are the output's; this statement transfers their
    absence of counterexamples back to `.final`, where `ObligationExtractionRuntimeSound` reads
    them. Its proof translates each verification condition of the input to the output's and
    expands a model of the input to the output's fresh functions (`<root>.Abs.<k>`). -/
@[expose] def StringsToSmtObligationsSound : Prop :=
  ∀ (s s' : Transform.CoreTransformState) (p p' : Program) obs',
    Inv Lambda.FactoryG.default .final s p → stringsToSmtPipelinePhase.Runs s p s' p' →
    obligationsOf p' s'.factory = .ok obs' →
    (∀ ob' ∈ obs', ob'.property ≠ .cover →
      ObligationNoCexOver (runtimeFactoryOf s'.factory p'.decls) ob') →
    ∃ obs, obligationsOf p s.factory = .ok obs ∧
      ∀ ob ∈ obs, ob.property ≠ .cover →
        ObligationNoCexOver (runtimeFactoryOf s.factory p.decls) ob

/-! ## The top-level statement -/

/-- **The lemmas a procedure or function named in `ps` lists**, in `p`'s declarations (the
    `lemmas` of its header): those both procedure filters keep. -/
@[expose] def listedLemmas (p : Program) (ps : List String) : List String :=
  p.decls.flatMap fun
    | .proc q _ => if q.header.name.name ∈ ps then q.header.lemmas else []
    | .func f _ => if f.name.name ∈ ps then f.lemmas else []
    | .recFuncBlock fs _ => fs.flatMap fun f => if f.name.name ∈ ps then f.lemmas else []
    | _ => []

/-- **The assertions the top-level statement claims about**, on the entry named `n` of the
    type-checked program `p₁`: every assertion of a procedure; on the declarations entry, every
    assertion without `--procedures`, and under `--procedures ps` the lemmas a procedure or
    function named in `ps` lists in `p₁` (`listedLemmas`). -/
@[expose] def claimedAssertions (o : VerifyOptions) (p₁ : Program) :
    EntryName → AssertId Expression → Prop
  | .proc _, _ => True
  | .decls, a => o.proceduresToVerify = none ∨
      ∃ ps, o.proceduresToVerify = some ps ∧ a.label ∈ listedLemmas p₁ ps

/-- **The lemmas the top-level statement claims about survive both filters** (to prove): under
    `--procedures ps`, along the runs the verifier makes (`PhasesRunRecording`) of the
    type-checking phase, `desugarAsserts` and `eraseAscriptions`, the first filter, the phases
    between the filters (`wpCallSegment`) and the second filter, `desugarAsserts` run from the
    state type checking
    ended in, with the record of the claimed prefixes not trusted and the type-checked program
    as the current one, every declarations assertion `claimedAssertions` admits on the
    type-checked program is one neither filter drops (`filterKeep`). It needs the phases between the filters to keep the `lemmas` lists of
    the procedures and functions named in `ps`. -/
@[expose] def KeepFilteredRecordingObligation : Prop :=
  ∀ (o : VerifyOptions) (ps : List String), o.proceduresToVerify = some ps →
  ∀ (F₀ : Lambda.Factory CoreLParams) (p : Program) s₁ p₁ sₑ pₑ s₂ p₂ s₅ p₅ s₆ p₆,
    PhasesRunRecording [typeCheckPipelinePhase o (moreFns := Lambda.FactoryG.default)]
      (wpStart F₀ p) p s₁ p₁ →
    PhasesRunRecording [desugarAssertsPipelinePhase, eraseAscriptionsPipelinePhase]
      { s₁ with identPrefixesTrusted := Bool.false, currentProgram := some p₁ } p₁ sₑ pₑ →
    PhasesRunRecording [filterProceduresPipelinePhase ps] sₑ pₑ s₂ p₂ →
    PhasesRunRecording (wpCallSegment o) s₂ p₂ s₅ p₅ →
    PhasesRunRecording [filterProceduresPipelinePhase ps (keepUnlistedLemmas := false)]
      s₅ p₅ s₆ p₆ →
    ∀ a, claimedAssertions o p₁ .decls a → filterKeep pₑ p₂ .decls a ∧ filterKeep p₅ p₆ .decls a

/-- The phases of the default `--vcgen wp` order after type checking up to `precondElim`:
    `desugarAsserts`, `eraseAscriptions`, the first procedure filter (under `--procedures`),
    `assertNoCFGBodies`, `callElim`, `termCheck` and `precondElim`. The
    top-level statement trusts that the standard models of their output expand. -/
@[expose] def wpPrecondElimPrefix (o : VerifyOptions) : List PipelinePhase :=
  desugarAssertsPipelinePhase :: eraseAscriptionsPipelinePhase :: ((procedureFilterPhases o).1 ++
    [ProgramFact.assertPhase .noCFGBodies, callElimPipelinePhase, termCheckPipelinePhase,
      precondElimPipelinePhase o.effectiveContractWF])

/-- The phases of the default `--vcgen wp` order after type checking and before `callElim`:
    `desugarAsserts`, `eraseAscriptions`, the first procedure filter (under `--procedures`) and
    `assertNoCFGBodies`. -/
@[expose] def wpCallElimInputPrefix (o : VerifyOptions) : List PipelinePhase :=
  desugarAssertsPipelinePhase :: eraseAscriptionsPipelinePhase :: ((procedureFilterPhases o).1 ++
    [ProgramFact.assertPhase .noCFGBodies])

/-- **The phases before `callElim` keep every procedure after the procedures it calls or in
    one procedure block with them** (to prove): every run of `wpCallElimInputPrefix` from a
    program whose procedures are declared so (`CalleesDeclaredBefore`), from a state in
    `Inv .typed`, ends in such a program. `desugarAsserts` rewrites only procedure bodies,
    `eraseAscriptions` only expressions,
    `assertNoCFGBodies` changes nothing, and the procedure filter keeps a sublist of the
    declarations, so their order and the contiguity of each procedure block. This needs no fact
    about a cached call graph: a stale one only makes the filter drop callees
    (`CalleesKeptStaleGraph.lean`). -/
@[expose] def CalleesDeclaredBeforeKeptObligation : Prop :=
  ∀ (o : VerifyOptions) s p s' p', Inv Lambda.FactoryG.default .typed s p →
    CalleesDeclaredBefore p →
    PhasesRunRecording (wpCallElimInputPrefix o) s p s' p' → CalleesDeclaredBefore p'

/-- The phases of the default `--vcgen wp` order after type checking and before
    `monomorphizeFunctions`: `desugarAsserts`, `eraseAscriptions`, the first procedure filter
    (under `--procedures`), the phases from `assertNoCFGBodies` to `seqTotalize`, the second
    procedure filter (under `--procedures`), `insertLoopInvariantAsserts`, `loopElim` and
    `genOpaqueTypeParams`. The copies of polymorphic functions their output names are placed
    before the declarations naming them (`MonoCopiesPlacedObligation`). -/
@[expose] def wpMonomorphizeInputPrefix (o : VerifyOptions) : List PipelinePhase :=
  desugarAssertsPipelinePhase :: eraseAscriptionsPipelinePhase ::
    ((procedureFilterPhases o).1 ++ wpCallSegment o ++
    (procedureFilterPhases o).2 ++ [insertLoopInvariantAssertsPipelinePhase,
      loopElimPipelinePhase, genOpaqueTypeParamsPipelinePhase])

/-- The phases of the default `--vcgen wp` order after type checking up to
    `monomorphizeFunctions`: `desugarAsserts`, `eraseAscriptions`, the first procedure filter
    (under `--procedures`), the phases from `assertNoCFGBodies` to `seqTotalize`, the second
    procedure filter (under `--procedures`), `insertLoopInvariantAsserts`, `loopElim`,
    `genOpaqueTypeParams` and `monomorphizeFunctions`. The top-level statement trusts that the
    standard models of their output expand. -/
@[expose] def wpMonomorphizePrefix (o : VerifyOptions) : List PipelinePhase :=
  desugarAssertsPipelinePhase :: eraseAscriptionsPipelinePhase ::
    ((procedureFilterPhases o).1 ++ wpCallSegment o ++
    (procedureFilterPhases o).2 ++ [insertLoopInvariantAssertsPipelinePhase,
      loopElimPipelinePhase, genOpaqueTypeParamsPipelinePhase,
      monomorphizeFunctionsPipelinePhase])

/-- **The copies of polymorphic functions are placed before the declarations naming them, at
    the input of `monomorphizeFunctions`** (to prove): on every program `p` the top-level
    statement admits, after the type-checking phases from the start state over Core's factory to
    `p₁` in `s₁`, every run of the phases from `s₁` before `monomorphizeFunctions`
    (`wpMonomorphizeInputPrefix`), as the verifier runs them, ends in a program in which every
    instance of a polymorphic function in a declaration names only types declared before the
    declaration (`MonoCopiesPlacedBeforeAt`). Type checking resolves every type a declaration
    reads against the types declared before it, and the phases before `monomorphizeFunctions`
    keep that order. -/
@[expose] def MonoCopiesPlacedObligation : Prop :=
  ∀ (options : VerifyOptions), WPOptionsInScope options →
  ∀ (p : Program), ProgramNamesNotGenerated p → MarkedProcsCallFree p →
    (options.proceduresToVerify ≠ none → ProgramFact.noCFGBodies.holds p) →
  ∀ (s₁ : Transform.CoreTransformState) (p₁ : Program),
    PhasesRunRecording (coreTypeCheckPhases options Lambda.FactoryG.default)
      (wpStart Core.Factory p) p s₁ p₁ →
  ∀ s₆ p₆, PhasesRunRecording (wpMonomorphizeInputPrefix options)
      { s₁ with identPrefixesTrusted := Bool.false, currentProgram := some p₁ } p₁ s₆ p₆ →
    MonoCopiesPlacedBeforeAt s₆ p₆

/-- **The default `--vcgen wp` pipeline is sound.** For options in scope and no caller
    functions (the empty factory `Lambda.FactoryG.default`, the pipeline's default `moreFns`, so
    that the start factory is Core's, `addFactory_default`): on every program `p` that uses no
    name the pipeline generates (`ProgramNamesNotGenerated`), marks no well-formedness procedure
    that calls (`MarkedProcsCallFree`) and, under `--procedures`, has no CFG body (`noCFGBodies`,
    since the first procedure filter runs before `assertNoCFGBodies` and may drop such bodies),
    all trusted of the front end, the two runs the verifier makes, as `runTransformsRecording`
    runs them (`PhasesRunRecording`; `Core.splitAfterTypeCheck_corePipelinePhases`): of the
    type-checking phases (`coreTypeCheckPhases`) from the start state over Core's factory to the
    program `p₁` in the state `s₁`, and of the phases after them (`coreLinkedPhases`) from `s₁`
    with the record of the claimed prefixes not trusted and `p₁` as the current program, to the
    program `q` in the state `s'`. When every standard model of the declarations before any
    procedure of the output of `precondElim` expands to one of all of them (`ProcModelsExpand`
    over the state's factory, trusted, for every run of the phases from `s₁` up to `precondElim`,
    `wpPrecondElimPrefix`, as the verifier runs them; `precondElim` guards each recursive body
    by its preconditions), and every standard model expands at
    the output of `monomorphizeFunctions` (`ProcModelsExpand`,
    trusted, for every run of the phases from `s₁` up to `monomorphizeFunctions`,
    `wpMonomorphizePrefix`), every
    verification condition obligation extraction reads from `q` (`obligationsOf`), other than a
    `cover`, has no counterexample over the runtime factory of the factory of `s'` extended with
    all the declarations of `q` (`ObligationNoCexOver`, what the evaluator's answer says; that
    it type-checks is an obligation of the pipeline, `ExtractedObligationsWellTypedObligation`),
    the free preconditions of every call `p₁`'s runs
    reach hold (`FreeRequiresHold`, trusted), and, under `--procedures ps`, every procedure of
    `p₁` not named in `ps` meets its contract: the type-checked program `p₁` meets its
    specification, read over Core's built-ins and the program's own declarations
    (`EntrySpecHolds` over `Core.Factory`). Every procedure named in `entryPoints` (among `ps`
    under `--procedures`) meets its contract over Core's factory extended with the declarations
    before it (`contractTripleOverStd`: from every entry with a standard model meeting its
    preconditions, the assertions of its body hold on every finite run, and every terminating,
    reachable run ends in its postconditions),
    and the lemmas of the declarations entry `claimedAssertions` admits (all of them without
    `--procedures`, and under `--procedures ps` those the procedures and functions named in `ps` list) hold over
    Core's factory extended with all declarations. The list `entryPoints` plays the role of the
    entry points of `DeductiveVerificationOnCore`'s input (`CoreVerifierInput.entryPoints`); as
    the conclusion is pointwise, the statement is the same as one for every single procedure name
    `n` (among `ps` under `--procedures`). `wpPipelineSoundness_of_obligations` proves this
    statement from the per-phase obligations. The contracts are partial correctness: a run
    that gets stuck meets them. `Core.typeCheck_progress` shows that every procedure of the
    type-checked program makes progress from the start of a run with a well-typed store
    (`Program.Progresses`), assuming that the type checker's graph analyses are correct for the
    program's control-flow graph bodies.

    The premise `ProcModelsExpand` is about an intermediate program, the output of
    `precondElim`, not about the written program, and so is the premise at the output of
    `monomorphizeFunctions`. The statement says nothing about the programs for which they fail,
    those whose declarations have no expanding standard model at `precondElim`'s or
    `monomorphizeFunctions`' output. Today these include programs built through the API in
    which a function with type parameters carries axioms, which can constrain the size of a
    type declared later. A recursive function used as a value in a function of its block is
    none of them: `termCheck` adds a lemma `false` for each such use, so a VC fails. The aim
    is to prove the premise from "`termCheck` passed and `precondElim` guards each recursive
    body by its preconditions". -/
@[expose] def WPPipelineSoundnessObligation : Prop :=
  ∀ (options : VerifyOptions), WPOptionsInScope options →
  ∀ (p : Program), ProgramNamesNotGenerated p → MarkedProcsCallFree p →
    (options.proceduresToVerify ≠ none → ProgramFact.noCFGBodies.holds p) →
  ∀ (s₁ : Transform.CoreTransformState) (p₁ : Program)
    (s' : Transform.CoreTransformState) (q : Program),
    PhasesRunRecording (coreTypeCheckPhases options Lambda.FactoryG.default)
      (wpStart Core.Factory p) p s₁ p₁ →
    PhasesRunRecording (coreLinkedPhases options Lambda.FactoryG.default)
      { s₁ with identPrefixesTrusted := Bool.false, currentProgram := some p₁ } p₁ s' q →
    (∀ s₄ p₄, PhasesRunRecording (wpPrecondElimPrefix options)
      { s₁ with identPrefixesTrusted := Bool.false, currentProgram := some p₁ } p₁ s₄ p₄ →
      ProcModelsExpand s₄.factory p₄) →
    (∀ s₇ p₇, PhasesRunRecording (wpMonomorphizePrefix options)
      { s₁ with identPrefixesTrusted := Bool.false, currentProgram := some p₁ } p₁ s₇ p₇ →
      ProcModelsExpand s₇.factory p₇) →
  ∀ obs, obligationsOf q s'.factory = .ok obs →
    (∀ ob ∈ obs, ob.property ≠ .cover →
      ObligationNoCexOver (runtimeFactoryOf s'.factory q.decls) ob) →
    FreeRequiresHold Core.Factory p₁ →
    (∀ ps, options.proceduresToVerify = some ps → ∀ n ∉ ps,
      EntrySpecHolds (fun _ => True) Core.Factory p₁ (.proc n)) →
  ∀ entryPoints : List String,
    (∀ ps, options.proceduresToVerify = some ps → ∀ n ∈ entryPoints, n ∈ ps) →
    (∀ n ∈ entryPoints, EntrySpecHolds (fun _ => True) Core.Factory p₁ (.proc n)) ∧
      EntrySpecHolds (claimedAssertions options p₁ .decls) Core.Factory p₁ .decls

end Core.Specification.Analysis.WPPipeline

end -- public section
