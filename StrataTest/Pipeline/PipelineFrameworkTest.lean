/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.ProgramFactSet
import Strata.Languages.Core.ProgramFactSetProps
import Strata.Languages.Core.PipelinePhaseProps
import Strata.Languages.Core
-- The `#eval`s below run the validator on production phases, which needs the
-- compiled code of the modules those phases are defined in.
meta import Strata.Languages.Core
meta import Strata.Languages.Core.PipelinePhase
meta import Strata.Languages.Core.Verifier
meta import Strata.Transform.CallElim
meta import Strata.Transform.CallElimPhase
meta import Strata.Transform.LoopElim
meta import Strata.Transform.InsertLoopInvariantAsserts
meta import Strata.Transform.FilterProcedures
meta import Strata.Transform.PrecondElim
meta import Strata.Transform.ProcedureInlining
meta import Strata.Transform.TerminationCheckPhase
meta import Strata.Transform.NondetElim
meta import Strata.Transform.CommonSubexprElim
meta import Strata.Transform.FunctionInlining
meta import Strata.Transform.UnrollBoundedQuantifiers
import Strata.Languages.Core.Verifier
import Strata.Transform.CallElim
import Strata.Transform.CallElimPhase
import Strata.Transform.LoopElim
import Strata.Transform.InsertLoopInvariantAsserts
import Strata.Transform.FilterProcedures
import Strata.Transform.PrecondElim
import Strata.Transform.ProcedureInlining
import Strata.Transform.TerminationCheckPhase
import Strata.Transform.RecursiveFunctionAxiomsPhase
import Strata.Transform.IrrelevantAxiomsPhase
import Strata.Transform.NondetElim
import Strata.Transform.CommonSubexprElim
import Strata.Transform.FunctionInlining
import Strata.Transform.UnrollBoundedQuantifiers
import Strata.Transform.GenOpaqueTypeParams
import Strata.Languages.Core.ObligationExtraction

/-! ## Pipeline framework tests

Verifies that `ValidatedPipeline.ofList` accepts well-composed pipelines,
rejects ill-composed ones, and explains the rejection. Each `#guard_msgs`
block fails the build if its pinned message diverges. -/

open Core
private abbrev testLoc : ExprSourceLoc := ExprSourceLoc.synthesized "test"
open Strata.Pipeline (applyPhase)

/-- The default order of `--vcgen symbolic`. The splicing, ordering and resolution tests below
    name its phases (`symbolicEval`, `commonSubexprElim`) and fix their positions, so they use
    this order rather than the default order of `--vcgen wp`. -/
private def symPhases : List PipelinePhase :=
  Core.corePipelinePhases { Core.VerifyOptions.default with vcgen := .symbolic }

/-! ### Fact sets are canonical by construction -/

/-- Extensionally equal fact sets are *equal*. Pipeline validation does not
    need this, only inclusion; it is what makes equations between fact sets
    provable. -/
example (σ₁ σ₂ : ProgramFactSet) (h : ∀ f, f ∈ σ₁ ↔ f ∈ σ₂) : σ₁ = σ₂ :=
  ProgramFactSet.ext_of_mem_iff h

/-- Fact sets are duplicate-free, whichever constructor built them. -/
example (σ : ProgramFactSet) : σ.facts.Nodup := σ.nodup

/-- The two constructors agree wherever both apply. -/
example (σ : ProgramFactSet) : ProgramFactSet.ofList σ.facts = σ :=
  Strata.Pipeline.factSetOfList_factsOf σ

/--
error: fact set lists a fact more than once; fact sets must be written in `ProgramFact.all` declaration order without duplicates. Write factSet![.noCFGBodies] instead. For a list that is only known at runtime, use `ofList`, which sorts it and produces the proof.
-/
#guard_msgs in
def duplicatedFacts : ProgramFactSet := factSet![.noCFGBodies, .noCFGBodies]

/--
error: fact set lists facts out of order; fact sets must be written in `ProgramFact.all` declaration order without duplicates. Write factSet![.noCFGBodies, .noLoops] instead. For a list that is only known at runtime, use `ofList`, which sorts it and produces the proof.
-/
#guard_msgs in
def misorderedFacts : ProgramFactSet := factSet![.noLoops, .noCFGBodies]

/--
error: could not synthesize default value for field 'canonical' of 'Strata.Pipeline.CanonicalFactList' using tactics
---
error: fact set is not statically known, so `canon_facts` cannot check that it is in canonical order. Use `ofList`, which sorts the list at runtime and produces the proof, or write a concrete literal here.
-/
#guard_msgs in
def dynamicFacts (l : List ProgramFact) : ProgramFactSet := { facts := l }

/-- info: [Core.ProgramFact.noCFGBodies, Core.ProgramFact.noLoops] -/
#guard_msgs in
#eval (ProgramFactSet.ofList [.noLoops, .noCFGBodies, .noLoops]).facts

/-- Dropping an unpreserved fact yields the empty set, not a stale one.
    Closed by `rfl`, so this also pins that the fact index reduces. -/
example : applyPhase (factSet![] : ProgramFactSet) factSet![] factSet![.noCFGBodies]
    = factSet![] := by rfl

/-! ### What the facts mean on a program -/

private def trueExpr : Expression.Expr := Transform.createFvar "b"

private def intTy : Expression.Ty := Imperative.HasInt.intTy

/-- The facts of a fact set on one line, so an expectation stays readable as
    the fact list grows. -/
private def factNames (σ : ProgramFactSet) : String :=
  if σ.facts.isEmpty then "(none)" else ", ".intercalate (σ.facts.map (·.name))

/-! The three set operations walk the vocabulary and the two sets together
rather than testing membership per fact. These pin that the walks agree with the
specification they replace: a union holds the facts of either set in canonical
order, an intersection those of both, and inclusion is decided by the sublist
walk. -/

/-- info: noCFGBodies, noLoops, noBetaRedexes -/
#guard_msgs in
#eval IO.println (factNames (Strata.Pipeline.factSetUnion factSet![.noCFGBodies, .noBetaRedexes]
                                          factSet![.noLoops, .noBetaRedexes]))

/-- info: noBetaRedexes -/
#guard_msgs in
#eval IO.println (factNames (Strata.Pipeline.factSetInter factSet![.noCFGBodies, .noBetaRedexes]
                                          factSet![.noLoops, .noBetaRedexes]))

/-- info: true, false -/
#guard_msgs in
#eval IO.println s!"{decide (factSet![.noCalls, .noLoops] ⊑ ProgramFactSet.all)}, \
{decide (ProgramFactSet.all ⊑ factSet![.noCalls])}"

/-- The facts whose check accepts `p`. A fact with no check cannot appear,
    which is the honest report: nothing here can decide it. The framework
    itself has no such function — a fact is a `Prop` there — so the tests
    assemble it from `ProgramFact.all`. -/
private def ofProgramFacts (p : Program) : ProgramFactSet :=
  ProgramFactSet.ofList (ProgramFact.all.filter fun f =>
    match f.check? with
    | some c => c p
    | none => false)

/-! A polymorphic procedure and a polymorphic function each drop their fact,
whether the function is declared at top level or inside a body — which is what
makes lifting neutral for `noPolymorphicFunctions`. -/

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts { decls :=
  [.proc { (default : Procedure) with
             header := { (default : Procedure.Header) with typeArgs := ["a"] },
             body := .structured [] false } default] }))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts { decls :=
  [.func { (default : Function) with typeArgs := ["a"] } default] }))

/-- Wrap `body` as the single procedure of a program. -/
private def progOf (body : List Statement) : Program :=
  { decls := [.proc { (default : Procedure) with body := .structured body false } default] }

/-- A loop carrying both an invariant and a measure, with a call nested two
    levels down inside its body. -/
private def loadedProgram : Program :=
  progOf [.loop .nondet (some trueExpr) [("inv", trueExpr)]
    [.block "b" [.ite .nondet [Statement.call "f" none [] {}] [] {}] {}] {}]

/--
info: noCFGBodies, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, exitsCovered, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts loadedProgram))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf [.loop .nondet none [] [] {}])))

/-! A loop nested anywhere drops the fact: inside another loop's body, inside a
block, or inside either branch of an `ite`. -/

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf
  [.loop (.det trueExpr) none [] [.block "b" [.loop (.det trueExpr) none [] [] {}] {}] {}])))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, exitsCovered, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf
  [.ite (.det trueExpr) [] [.loop (.det trueExpr) none [] [] {}] {}])))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, exitsCovered, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf
  [.ite (.det trueExpr) [.loop (.det trueExpr) none [] [] {}] [] {}])))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts { decls := [] }))

/--
info: noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts { decls := [.proc { (default : Procedure) with body := .cfg { entry := "entry", blocks := [("entry", { cmds := [.call "f" none [] {}], transfer := .finish {} })] } false } default] }))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf [Statement.set "x" trueExpr {}])))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf [Statement.havoc "x" {}])))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf [Statement.init "x" intTy .nondet {}])))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoopInvariants, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts (progOf [.loop (.det trueExpr) (some trueExpr) [] [] {}])))

/-! `hasObligationForm` accepts `assume`, `assert`, `cover` and `init` under
`ite *` at any depth, and rejects a deterministic `ite`, a `block`, an `exit`,
and a `set` nested inside `ite *`. -/

private def obligationForm (body : List Statement) : Bool :=
  Program.allStatements Statements.hasObligationForm (progOf body)

#guard obligationForm
  [Statement.init "x" intTy .nondet {},
   .ite .nondet
     [Statement.assume "a" trueExpr {},
      .ite .nondet [Statement.check "p" trueExpr {}] [Statement.cover "c" trueExpr {}] {}]
     [Statement.check "q" trueExpr {}] {}] == true

#guard obligationForm [.ite (.det trueExpr) [Statement.check "p" trueExpr {}] [] {}] == false

#guard obligationForm [.block "b" [Statement.check "p" trueExpr {}] {}] == false

#guard obligationForm [.exit "b" {}] == false

#guard obligationForm
  [.ite .nondet [] [.ite .nondet [Statement.set "x" trueExpr {}] [] {}] {}] == false

private def redexExpr : Expression.Expr :=
  .app testLoc (.abs testLoc "x" none (.bvar testLoc 0)) trueExpr

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (progOf [Statement.assume "a" redexExpr {}])))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts { decls := [.distinct "d" [redexExpr] default] }))
/-! `noPolymorphicFunctions` counts a function declared inside a procedure body,
not only a top-level one. -/

/--
info: wellFormedCalls, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts { decls := [.proc { (default : Procedure) with body := .cfg { entry := "entry", blocks := [("entry", { cmds := [], transfer := .condGoto redexExpr "t" "f" {} })] } false } default] }))

/-! A CFG block's commands are reached as well as its transfer: `Body.statements`
flattens the blocks, so an expression inside a command is seen by the same walk
that sees a structured body's. -/

/--
info: wellFormedCalls, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts { decls := [.proc { (default : Procedure) with body := .cfg { entry := "entry", blocks := [("entry", { cmds := [.cmd (.check "a" redexExpr {})], transfer := .finish {} })] } false } default] }))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts { decls := [.proc { (default : Procedure) with spec := { preconditions := .empty, postconditions := .ofList [("post", { expr := redexExpr })] } } default] }))
/-- A program whose single statement assumes `e`. -/
private def assumeProg (e : Expression.Expr) : Program :=
  progOf [Statement.assume "a" e {}]

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (assumeProg (.ite testLoc trueExpr redexExpr
    trueExpr))))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts (assumeProg (.app testLoc (Transform.createFvar "f") redexExpr))))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts (assumeProg (.app testLoc (.app testLoc (Transform.createFvar "f")
      redexExpr) trueExpr))))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts (assumeProg (.quant testLoc .all "x" none trueExpr redexExpr))))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts (assumeProg (.quant testLoc .exist "x" none redexExpr trueExpr))))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (assumeProg (.abs testLoc "x" none redexExpr))))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (factNames (ofProgramFacts (assumeProg (.eq testLoc trueExpr redexExpr))))

/--
info: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, noAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println
  (factNames (ofProgramFacts (assumeProg (.abs testLoc "x" none (.app testLoc (Transform.createFvar
      "f") trueExpr)))))
example (f : ProgramFact) (c : Program → Bool) (hc : f.check? = some c) (p : Program)
    (h : c p = true) : f.holds p := (ProgramFact.holds_iff_check hc p).mpr h

example (f : ProgramFact) (c : Program → Bool) (hc : f.check? = some c) (p : Program)
    (h : f.holds p) : c p = true := (ProgramFact.holds_iff_check hc p).mp h

example : ProgramFact.noCFGBodies.check?.isSome = true := by decide

/-! ### What the back end needs at exit -/

/-- info: noCFGBodies, noCalls, noLoops, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated -/
#guard_msgs in
#eval IO.println (factNames backEndRequiredFacts)

/-- info: delivered -/
#guard_msgs in
#eval IO.println (match coreValidatedPipeline with | .ok _ => "delivered" | .error e => e)

/-! ### No `assert` reaches a VC generator

Every VC generator (`wp`, `symbolicEval`, `symExec`, `passiveVC`) requires
`noAssertOnlyCheckAssume`, which `desugarAsserts` establishes and no earlier phase does: the
output of `typeCheck` may hold an `assert`. So the default order of each mode validates, and the
same order without `desugarAsserts` is refused for that fact at its VC generator. -/

/-- The modes whose default order runs a VC generator. -/
private def vcgenModes : List VCGenMode :=
  [.wp, .symbolic, .symexec .always, .usp, .uwp]

/-- The default order of `vcgen`, without `desugarAsserts` when `desugar` is `false`. -/
private def vcgenOrder (vcgen : VCGenMode) (desugar : Bool) : List PipelinePhase :=
  (Core.corePipelinePhases { Core.VerifyOptions.default with vcgen }).filter fun p =>
    desugar || Strata.Core.phaseName p != "desugarAsserts"

/-- The outcome of validating an order, without the phases of an accepted one. -/
private def verdict {σ₀ : ProgramFactSet} : Except String (ValidatedPipeline σ₀) → String
  | .ok _ => "accepted"
  | .error e => s!"rejected: {e}"

/--
info: accepted
accepted
accepted
accepted
accepted
-/
#guard_msgs in
#eval for m in vcgenModes do
  IO.println (verdict (Strata.Core.validatePipeline (vcgenOrder m true)))

/--
info: rejected: phase #15 `wp` requires `noAssertOnlyCheckAssume` but preceding phases only guarantee `noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, noPrecondsFromFuncs, noNondetGuards, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers`
rejected: phase #14 `symbolicEval` requires `noAssertOnlyCheckAssume` but preceding phases only guarantee `noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, noPrecondsFromFuncs, noNondetGuards, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers`
rejected: phase #14 `symExec` requires `noAssertOnlyCheckAssume` but preceding phases only guarantee `noCalls, noLoops, noLoopInvariants, noLoopMeasures, noPrecondsFromFuncs, noNondetGuards, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, noCFGCycles, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers`
rejected: phase #14 `passiveVC` requires `noAssertOnlyCheckAssume` but preceding phases only guarantee `noCalls, noLoops, noLoopInvariants, noLoopMeasures, noPrecondsFromFuncs, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, noCFGCycles, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers`
rejected: phase #14 `passiveVC` requires `noAssertOnlyCheckAssume` but preceding phases only guarantee `noCalls, noLoops, noLoopInvariants, noLoopMeasures, noPrecondsFromFuncs, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, noCFGCycles, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers`
-/
#guard_msgs in
#eval for m in vcgenModes do
  IO.println (verdict (Strata.Core.validatePipeline (vcgenOrder m false)))

/-! `symbolicEval` right after `typeCheck`, with every other fact it requires assumed on entry,
is refused for this fact alone. -/

/--
info: rejected: phase #2 `symbolicEval` requires `noAssertOnlyCheckAssume` but preceding phases only guarantee `wellFormedCalls, noCFGBodies, noCalls, noLoops, noPrecondsFromFuncs, noNondetGuards, typeAnnotated, exitsCovered, opsResolved, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers`
-/
#guard_msgs in
#eval IO.println (verdict (ValidatedPipeline.ofListFrom (factSet![.noCFGBodies, .noCalls,
    .noLoops, .noPrecondsFromFuncs, .noNondetGuards])
  [typeCheckPipelinePhase, symbolicEvalPipelinePhase]))

/-! ### Proofs owed per fact -/

/-- A phase owes no proof of a fact it lists in `unproved`, which by default lists every
    fact: this one claims `noLoops` and returns its input, so the claim is false on a
    program with a loop, and it still elaborates. The cost of the default, stated as a test
    rather than as a comment. -/
private def testUnprovedClaim : PipelinePhase where
  transform := fun p => return (false, p)
  phase := { name := "testUnprovedClaim" }
  establishes := factSet![.noLoops]

-- A phase that does not list a claimed fact in `unproved` owes its proof: the same claim
-- with nothing unproved does not elaborate.
/--
error: could not synthesize default value for field 'establishes_ok' of 'Core.PipelinePhase' using tactics
---
error: this phase claims a fact that is not in its `unproved` set, so its contract is owed a proof of it: prove the claim, or, if it is true but not yet proved, add it to `unproved` with the reason.
⊢ ∀ (p : Program) (s : Transform.CoreTransformState) (b : Bool) (p' : Program) (s' : Transform.CoreTransformState),
    ProgramFactSet.holds { facts := [], canonical := PipelinePhase._proof_5 } p →
      ExceptT.run (pure (false, p)) s = (Except.ok (b, p'), s') →
        ∀ (f : ProgramFact),
          f ∈ { facts := [ProgramFact.noLoops], canonical := ⋯ } → ¬f ∈ ProgramFactSet.empty → f.holds p'
-/
#guard_msgs in
private def testOwedClaim : PipelinePhase where
  transform := fun p => return (false, p)
  phase := { name := "testOwedClaim" }
  establishes := factSet![.noLoops]
  unproved := ProgramFactSet.empty

/-! ### What each shipped phase leaves unproved

For every phase a caller may name, plus `removeIrrelevantAxioms` and `filterProcedures`, which
are named by options rather than by a phase list: `none` when its whole contract is proved,
`all` when none of it is, and otherwise the facts its `unproved` lists. A phase that newly
proves a fact, newly leaves one unproved, or is added without proofs changes this list. -/

/-- The facts of `p`'s contract that `p` leaves unproved: `none`, `all`, or the facts it claims
    and lists in `unproved`. -/
private def unprovedSummary (p : PipelinePhase) : String :=
  let claimed := ProgramFact.all.filter fun f => f ∈ p.establishes || f ∈ p.preserves
  let open_ := claimed.filter (· ∈ p.unproved)
  if open_.isEmpty then "none"
  else if open_.length == claimed.length then "all"
  else ", ".intercalate (open_.map (·.name))

/--
info: typeCheck: all
desugarAsserts: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, precondObligationsEmitted, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, varsNotFunctions, onlySmtStrings, opsResolved, typesWellKinded, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers
eraseAscriptions: all
assertNoCFGBodies: none
callElim: all
termCheck: typeAnnotated, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers
precondElim: all
seqTotalize: all
insertLoopInvariantAsserts: all
loopElim: all
genOpaqueTypeParams: all
monomorphizeFunctions: all
simplify: all
nondetElim: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, noBetaRedexes, noPrecondsFromFuncs, noNondetGuards, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, noCFGCycles, onlySmtStrings, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers, noAssertOnlyCheckAssume
declObligations: all
wp: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, noPrecondsFromFuncs, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, treeForm, exitsCovered, armsHaveObligations, onlySmtStrings, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers
ssa: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, armsHaveObligations, onlySmtStrings, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers
wpLoop: all
betaReduce: all
contextualRewrite: wellFormedCalls, noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, uniqueInits, loopBodyNoInits, staticSingleAssignment, noBetaRedexes, noPrecondsFromFuncs, noNondetGuards, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, noInits, treeForm, exitsCovered, armsHaveObligations, noCFGCycles, onlySmtStrings, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers, noAssertOnlyCheckAssume
lambdaLift: all
separateVarNames: all
stringsToSmt: all
inlineProcedures: all
unrollBoundedQuantifiers: all
functionInlining: all
foldAxioms: all
equalitySimplification: all
guardFwd: all
defInline: all
deadDefElim: all
guardProp: all
ctorFold: all
symbolicEval: all
symExec: all
commonSubexprElim: all
cfgLoopElim: all
perFieldModel: none
passiveVC: all
lambdaLiftIfNeeded: all
recursiveAxioms: typeAnnotated, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers
removeIrrelevantAxioms: none
filterProcedures: all
-/
#guard_msgs in
#eval do
  let named : List PipelinePhase :=
    (Strata.Core.nameablePhases { Core.VerifyOptions.quiet with heapApi := true }) ++
    [_root_.Core.recursiveAxiomsPhase, irrelevantAxiomsPipelinePhase [],
     filterProceduresPipelinePhase []]
  let names := named.map fun (p : PipelinePhase) => p.phase.name
  let named := (named.zip (List.range named.length)).filterMap fun ((p : PipelinePhase), i) =>
    if names.take i |>.contains p.phase.name then none else some p
  for p in named do IO.println s!"{p.phase.name}: {unprovedSummary p}"

/-! ### Validation and diagnostics -/

private def testNoop : PipelinePhase where
  transform := fun p => return (false, p)
  phase := { name := "testNoop" }

private def testRequirer : PipelinePhase where
  transform := fun p => return (false, p)
  phase := { name := "testRequirer" }
  requires := factSet![.noCFGBodies]

/-- Requires two facts, so the diagnostic has to report one per line rather
    than in the single-fact phrasing. -/
private def testMultiRequirer : PipelinePhase where
  transform := fun p => return (false, p)
  phase := { name := "testMultiRequirer" }
  requires := factSet![.noCFGBodies, .noLoops]

/-- A phase that genuinely establishes `noCFGBodies`, by replacing the
    program with an empty one — a program with no declarations vacuously
    has no CFG bodies. Useless as a transform, but it is a phase whose
    `establishes_ok` obligation is discharged honestly rather than
    deferred, which is what lets the established-then-invalidated
    diagnostics be tested. -/
private def testEstablisher : PipelinePhase where
  transform := fun _ => return (true, { decls := [] })
  phase := { name := "testEstablisher" }
  establishes := factSet![.noCFGBodies]
  unproved := ProgramFactSet.empty
  establishes_ok := by
    intro p s b p' s' _ h f hf _
    simp only [ExceptT.run, pure, ExceptT.pure, ExceptT.mk, StateT.pure] at h
    injection h with hok _
    injection hok with hbp
    injection hbp with _ hp'
    subst hp'
    have hf' : f = ProgramFact.noCFGBodies := List.mem_singleton.mp hf
    subst hf'
    exact (ProgramFact.holds_iff_check (c := Program.allStructured) rfl _).mpr (by decide)
  preserves_ok := by intro f hf; cases hf

-- Record both occurrences of the no-op, including the one after a phase that
-- reports a change. Model validation uses these zero-based positions.
#eval show IO Unit from do
  let phases := [testEstablisher, testNoop, testEstablisher, testNoop]
  let (_, ordinary, _, _) ← (runTransformsRecording false { decls := [] } phases).toIO
    (fun e => IO.userError e.message)
  unless ordinary.unchangedSteps.isEmpty do
    throw (IO.userError "ordinary verification recorded heap validation positions")
  let (_, state, _, _) ←
    (runTransformsRecording false { decls := [] } phases (recordUnchanged := true)).toIO
    (fun e => IO.userError e.message)
  unless state.unchangedSteps == [1, 3] do
    throw (IO.userError s!"unexpected unchanged phase positions: {state.unchangedSteps}")
  let (_, reused, _, _) ← (runTransformsRecording false { decls := [] } [testEstablisher] state
    (recordUnchanged := true)).toIO
    (fun e => IO.userError e.message)
  unless reused.unchangedSteps.isEmpty do
    throw (IO.userError s!"phase positions survived from a prior run: {reused.unchangedSteps}")

-- A phase can change a concrete evaluator while returning the same declarations and program.
#eval show IO Unit from do
  let initial := { Transform.CoreTransformState.emp with factory := Core.Factory }
  unless initial.factory.toArray.any (fun f => f.concreteEval.isSome) do
    throw (IO.userError "expected a concrete evaluator in the initial factory")
  let clearEvaluators : PipelinePhase := {
    phase := { name := "clearEvaluators" },
    transform := fun p => do
      let factory ← Transform.getFactory
      Transform.setFactory (factory.map (fun f => { f with concreteEval := none }) (fun _ => rfl))
      return (false, p) }
  let (_, state, _, _) ← (runTransformsRecording false { decls := [] }
    [testNoop, clearEvaluators, testNoop] initial (recordUnchanged := true)).toIO
    (fun e => IO.userError e.message)
  unless state.unchangedSteps == [0, 2] do
    throw (IO.userError
      s!"unexpected unchanged phase positions around evaluator change: {state.unchangedSteps}")

/-- A phase that carries `noCFGBodies` through, so a fact established
    upstream is still available to a requirer downstream of it. -/
private def testPreserver : PipelinePhase where
  transform := fun p => return (false, p)
  phase := { name := "testPreserver" }
  preserves := factSet![.noCFGBodies]
  unproved := ProgramFactSet.empty
  establishes_ok := by
    intro _ _ _ _ _ _ _ f hf; cases hf
  preserves_ok := by
    intro f _ _ p s _ hp b p' s' hrun
    simp only [ExceptT.run, pure, ExceptT.pure, ExceptT.mk, StateT.pure] at hrun
    injection hrun with hok _
    injection hok with hbp
    injection hbp with _ hp'
    subst hp'
    exact hp

/-- Render a validation outcome compactly for `#guard_msgs`. -/
private def describe {σ₀ : ProgramFactSet}
    (r : Except String (ValidatedPipeline σ₀)) : String :=
  match r with
  | .ok vp =>
      let phaseLines := String.intercalate "\n" (vp.phases.map (fun p => s!"  {p.phase.name}"))
      let phasesBlock := if vp.phases.isEmpty then "phases: (none)" else s!"phases:\n{phaseLines}"
      s!"accepted\n{phasesBlock}\nexit: {factNames vp.establishes}"
  | .error e => s!"rejected: {e}"

/-- Print a validation outcome. -/
private def report {σ₀ : ProgramFactSet}
    (r : Except String (ValidatedPipeline σ₀)) : IO Unit :=
  IO.println (describe r)

/-- Validate `phases` on a program nothing is known about, and print the
    outcome. -/
private def check (phases : List PipelinePhase) : IO Unit :=
  report (ValidatedPipeline.ofList phases)

/-- Validate `phases` against facts known on entry, and print the outcome. -/
private def checkFrom (σ : ProgramFactSet) (phases : List PipelinePhase) : IO Unit :=
  report (ValidatedPipeline.ofListFrom σ phases)

/-- Validate `phases`, and that they deliver what `consumer` needs, and print
    the outcome. -/
private def checkDelivering (consumer : String) (needed : ProgramFactSet)
    (phases : List PipelinePhase) : IO Unit :=
  report (ValidatedPipeline.ofListDelivering consumer needed phases)

/-- info: rejected: phase #2 `the SMT conversion` requires `noBetaRedexes` but no preceding phase guarantees it -/
#guard_msgs in
#eval checkDelivering "the SMT conversion" factSet![.noBetaRedexes] [testNoop]

/-- info: rejected: phase #3 `the SMT conversion` requires `noCFGBodies`, guaranteed by phase #1 `testEstablisher` but phase #2 `testNoop` afterwards does not preserve it -/
#guard_msgs in
#eval checkDelivering "the SMT conversion" factSet![.noCFGBodies] [testEstablisher, testNoop]

/-- info: accepted
phases:
  testEstablisher
exit: noCFGBodies -/
#guard_msgs in
#eval checkDelivering "the SMT conversion" factSet![.noCFGBodies] [testEstablisher]

/-- info: accepted
phases: (none)
exit: (none) -/
#guard_msgs in
#eval check []

/-- info: accepted
phases:
  testEstablisher
exit: noCFGBodies -/
#guard_msgs in
#eval check [testEstablisher]

/-- info: accepted
phases:
  testRequirer
exit: (none) -/
#guard_msgs in
#eval checkFrom factSet![.noCFGBodies] [testRequirer]

/-- info: accepted
phases:
  testEstablisher
  testRequirer
exit: (none) -/
#guard_msgs in
#eval check [testEstablisher, testRequirer]

/-- info: accepted
phases:
  testRequirer
  testNoop
  testNoop
exit: (none) -/
#guard_msgs in
#eval checkFrom factSet![.noCFGBodies] [testRequirer, testNoop, testNoop]

/-- info: accepted
phases:
  testEstablisher
  testPreserver
  testRequirer
exit: (none) -/
#guard_msgs in
#eval check [testEstablisher, testPreserver, testRequirer]

/-! #### Diagnostics -/

/-- info: rejected: phase #1 `testRequirer` requires `noCFGBodies` but no preceding phase guarantees it -/
#guard_msgs in
#eval check [testRequirer]

/-- info: rejected: phase #2 `testMultiRequirer` requires `noLoops` but preceding phases only guarantee `noCFGBodies` -/
#guard_msgs in
#eval check [testEstablisher, testMultiRequirer]

/-- info: rejected: phase #2 `testRequirer` requires `noCFGBodies`, guaranteed on entry but phase #1 `testNoop` afterwards does not preserve it -/
#guard_msgs in
#eval checkFrom factSet![.noCFGBodies] [testNoop, testRequirer]

/-- info: rejected: phase #3 `testRequirer` requires `noCFGBodies`, guaranteed by phase #1 `testEstablisher` but phase #2 `testNoop` afterwards does not preserve it -/
#guard_msgs in
#eval check [testEstablisher, testNoop, testRequirer]

/-- info: rejected: phase #4 `testRequirer` requires `noCFGBodies`, guaranteed by phase #1 `testEstablisher` but phase #2 `testNoop` afterwards does not preserve it -/
#guard_msgs in
#eval check [testEstablisher, testNoop, testNoop, testRequirer]

/--
info: rejected: phase #2 `testMultiRequirer` requires:
  • `noCFGBodies`: guaranteed on entry but phase #1 `testNoop` afterwards does not preserve it
  • `noLoops`: guaranteed on entry but phase #1 `testNoop` afterwards does not preserve it
-/
#guard_msgs in
#eval checkFrom factSet![.noCFGBodies, .noLoops] [testNoop, testMultiRequirer]

/-- info: rejected: phase #1 `testRequirer` requires `noCFGBodies` but no preceding phase guarantees it — phase #2 `testEstablisher` later in this pipeline establishes it, so it may be ordered too late -/
#guard_msgs in
#eval check [testRequirer, testEstablisher]

/-! ### Production pipeline -/

/-- Facts a phase lists as both established and preserved. Establishing a fact
    already guarantees it, so the contract should name it once. A phase that
    returns its input is exempt: it preserves everything by construction. -/
private def redundantlyPreserved (p : PipelinePhase) : List ProgramFact :=
  if p.preserves.facts == ProgramFact.all then []
  else p.establishes.facts.filter (· ∈ p.preserves)

/-- Facts a phase both requires and establishes. A phase that refuses to run
    without a fact is carrying it, not creating it, so the claim belongs in
    `preserves`: `establishes` says the output has the fact whatever the input
    was, which is not what a phase that rejects the input can offer. -/
private def requiredAndEstablished (p : PipelinePhase) : List ProgramFact :=
  p.requires.facts.filter (· ∈ p.establishes)

/-- Facts a phase requires and then drops: neither established nor preserved,
    so no later phase can rely on what this one insisted on. -/
private def requiredThenDropped (p : PipelinePhase) : List ProgramFact :=
  p.requires.facts.filter fun f => f ∉ p.establishes && f ∉ p.preserves

/-- One `phase: facts` line per phase with something to report. -/
private def findings (title : String) (phases : List PipelinePhase)
    (of : PipelinePhase → List ProgramFact) : List String :=
  let rows := phases.filterMap fun p =>
    match of p with
    | [] => none
    | fs => some s!"  {p.phase.name}: {", ".intercalate (fs.map (·.name))}"
  if rows.isEmpty then [s!"{title}: none"] else s!"{title}:" :: rows

/-- The contract table produced by the production renderer `Core.phaseTable`,
    with the back end as the consumer row, followed by the contract-hygiene
    findings the CLI does not print but a phase author wants. -/
private def contractTable (phases : List PipelinePhase) : String :=
  phaseTable phases (consumer := some ("the backend", backEndRequiredFacts)) ++ "\n\n" ++
  "\n".intercalate (
    findings "established and preserved, name it once" phases redundantlyPreserved ++
    findings "required and established, that is a preserve" phases requiredAndEstablished ++
    findings "required then dropped" phases requiredThenDropped)

/--
info: V starts holding here   | holds, and is carried on   + required here, holds, and is carried on
- required here, holds, and is dropped here   ' was holding, and is dropped here   : not holding, but would be carried
(blank) not holding, and would not be carried
WF: wellFormedCalls   CF: noCFGBodies   Ca: noCalls   Lo: noLoops
LI: noLoopInvariants   LM: noLoopMeasures   UI: uniqueInits   LB: loopBodyNoInits   SS: staticSingleAssignment   BR: noBetaRedexes   La: noLambdas   PF: noPrecondsFromFuncs   PO: precondObligationsEmitted   NG: noNondetGuards   HO: hasObligationForm   PC: noProcedureContracts   PP: noPolymorphicProcedures   PL: noPolymorphicLemmas   Po: noPolymorphicFunctions   TA: typeAnnotated   In: noInits   TF: treeForm   EC: exitsCovered   AH: armsHaveObligations   Cb: noCFGCycles   VN: varsNotFunctions   OS: onlySmtStrings   OR: opsResolved   Cl: closedFunctionBodies   GF: groundFunctionBodies   TW: typesWellKinded   Ty: typesWellKindedAtDeclared   OC: opsCoreOrMonotyped   TO: triggerOpsInTriggers   AO: noAssertOnlyCheckAssume

                              WF  Ca  LI  UI  SS  La  PO  HO  PP  Po  In  EC  Cb  OS  Cl  TW  OC  AO
phase                           CF  Lo  LM  LB  BR  PF  NG  PC  PL  TA  TF  AH  VN  OR  GF  Ty  TO
 1 typeCheck                  V : : : : :     : :   :   :   : : : : V :   V   :     V V   V V   V
 2 desugarAsserts             | : : : : : : : : : : : : : : : : : : | : : | : : : : | | : | | : | V
 3 eraseAscriptions           | : : : : : : : : : : : : : : : : : : | : : | : : : : | | : | | : | |
 4 assertNoCFGBodies          | V : : : : : : : : : : : : : : : : : | : : | : : : : | | : | | : | |
 5 callElim                   + | V : : :           :   :   : : : : +     |   :     ' |   | |   | |
 6 termCheck                  ' | | : : :     :     :   :   :       + :   |   :       |   | |   | |
 7 precondElim                  | | : : :     :     V V :   :     : + :   |   :     : |   | |   | |
 8 seqTotalize                : | | : : : : : : : : + + : : : : : : | : : | : :       |   | |   | |
 9 insertLoopInvariantAsserts   | | : V V     : :   | ' :   : : : : +     |   :     : |   | |   | |
10 loopElim                     | | V + +       :   |   :   : : : : +     |   :     : |   | |   | |
11 genOpaqueTypeParams          | + | | |     : :   |   :   : V V : + :   |   :     : |   | |   | |
12 monomorphizeFunctions        | | | | |     : :   |   :   : + + V + :   |   :       | V | | V | |
13 simplify                     | + | | |     :     +   : : : | | | + : : |   :   :   | | ' | | | |
14 nondetElim                   | + | | |       :   |   V   : | | | +     |   :   :   | |   | | | |
15 declObligations              | | | | |           +   |     | | | +     |   :   :   | |   | | | |
16 wp                           + + + | |           |   -   V | | | +   V + V     :   | |   | | | -
17 ssa                          + | | | |     V     |     V + | | | +   - | +     :   | |   | | |
18 wpLoop                     : + + + | |     +     +   : + | | | | + : : | |     :   | |   | | | :
19 betaReduce                   | | | | |     | V   |   : | | | | | + : : | | :   :   | | : | | | :
20 contextualRewrite          : | + | | | : : | |   +   : | | | | | + : : | | :   :   | |   | | | :
21 lambdaLift                   + | | | |     | + V |   : | | + | + + : : | |         | |   | | | :
22 separateVarNames           : | | | | | : : | | | |   : | | | | | | : : | | : V     | |   | | | :
23 stringsToSmt               : + | | | | : : | | | |   : | | | ' + + : : | | : '     + + : + - + :
   the backend                  + + +         + + + +     + + +   + +

established and preserved, name it once: none
required and established, that is a preserve: none
required then dropped:
  wp: noNondetGuards, noAssertOnlyCheckAssume
  ssa: treeForm
  stringsToSmt: opsCoreOrMonotyped
-/
#guard_msgs in
#eval IO.println (contractTable corePipelinePhases)

/-! The two cells that report trouble, on a deliberately broken list:
`testNoop` neither establishes nor preserves the fact `testEstablisher` just
established, so that fact is dropped (`'`), and `testRequirer` then asks for it
where it does not hold (`#`). The walk carries on past the unmet requirement
rather than stopping at it, which is what shows both cells at once. -/

/--
info: # required here, and does not hold   V starts holding here   ' was holding, and is dropped here
(blank) not holding, and would not be carried
WF: wellFormedCalls   CF: noCFGBodies   Ca: noCalls   Lo: noLoops
LI: noLoopInvariants   LM: noLoopMeasures   UI: uniqueInits   LB: loopBodyNoInits   SS: staticSingleAssignment   BR: noBetaRedexes   La: noLambdas   PF: noPrecondsFromFuncs   PO: precondObligationsEmitted   NG: noNondetGuards   HO: hasObligationForm   PC: noProcedureContracts   PP: noPolymorphicProcedures   PL: noPolymorphicLemmas   Po: noPolymorphicFunctions   TA: typeAnnotated   In: noInits   TF: treeForm   EC: exitsCovered   AH: armsHaveObligations   Cb: noCFGCycles   VN: varsNotFunctions   OS: onlySmtStrings   OR: opsResolved   Cl: closedFunctionBodies   GF: groundFunctionBodies   TW: typesWellKinded   Ty: typesWellKindedAtDeclared   OC: opsCoreOrMonotyped   TO: triggerOpsInTriggers   AO: noAssertOnlyCheckAssume

                   WF  Ca  LI  UI  SS  La  PO  HO  PP  Po  In  EC  Cb  OS  Cl  TW  OC  AO
phase                CF  Lo  LM  LB  BR  PF  NG  PC  PL  TA  TF  AH  VN  OR  GF  Ty  TO
 1 testEstablisher   V
 2 testNoop          '
 3 testRequirer      #
-/
#guard_msgs in
#eval IO.println (phaseTable [testEstablisher, testNoop, testRequirer])

private def glossaryLabels : List String :=
  let rendered := phaseTable corePipelinePhases
  ProgramFact.all.map fun f =>
    ((rendered.splitOn s!": {f.name}").head!.takeEnd 2).trimAscii.toString

#guard glossaryLabels.Nodup

/-- info: assertNoCFGBodies establishes noCFGBodies, proved: true, preserves all: true -/
#guard_msgs in
#eval IO.println s!"{(ProgramFact.assertPhase .noCFGBodies).phase.name} establishes \
{factNames (ProgramFact.assertPhase .noCFGBodies).establishes}, \
proved: {(ProgramFact.assertPhase .noCFGBodies).unproved.facts.isEmpty}, \
preserves all: {(ProgramFact.assertPhase .noCFGBodies).preserves.facts == ProgramFact.all}"

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  declObligations
  wp
  ssa
  wpLoop
  betaReduce
  contextualRewrite
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, armsHaveObligations, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval report coreValidatedPipeline

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  filterProcedures
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  filterProcedures
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  declObligations
  wp
  ssa
  wpLoop
  betaReduce
  contextualRewrite
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, armsHaveObligations, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval report (coreValidatedPipeline
  (options := { Core.VerifyOptions.default with proceduresToVerify := some ["main"] }))

/-! A phase list assembled by hand is validated the same way. `splicePhasesAfter`
places procedure inlining just after the structured-body assertion, where it composes
because the type check and the assertion have established the facts it requires. -/

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  inlineProcedures
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval report (do
  let phases ← Strata.Core.splicePhasesAfter "assertNoCFGBodies"
    [procedureInliningPipelinePhase] symPhases
  Strata.Core.validatePipeline phases)

/-! An anchor that is not in the list is refused, rather than the phases landing
somewhere the caller did not ask for. -/

/-- info: rejected: Cannot splice after phase 'noSuchPhase': no phase of that name is in the list. -/
#guard_msgs in
#eval report (do
  let phases ← Strata.Core.splicePhasesAfter "noSuchPhase"
    [procedureInliningPipelinePhase] symPhases
  Strata.Core.validatePipeline phases)

/-! Anchoring on the last phase is the boundary where nothing follows it, so the
spliced phases end the list. -/

/--
info: [typeCheck, desugarAsserts, eraseAscriptions, assertNoCFGBodies, callElim, termCheck, precondElim, seqTotalize, insertLoopInvariantAsserts, loopElim, genOpaqueTypeParams, monomorphizeFunctions, simplify, nondetElim, symbolicEval, betaReduce, commonSubexprElim, inlineProcedures, lambdaLift, separateVarNames, stringsToSmt]
-/
#guard_msgs in
#eval IO.println (match Strata.Core.splicePhasesAfter "commonSubexprElim"
    [procedureInliningPipelinePhase] symPhases with
  | .ok ps => toString (ps.map Strata.Core.phaseName)
  | .error e => e)

/-! Function inlining and bounded-quantifier unrolling are in no default order, so a pipeline
that wants either names it. Both belong after `symbolicEval`, and unrolling wants a reduction
ahead of it, since its eligibility matchers read a guard syntactically. -/

private def withInlining : List PipelinePhase :=
  (Strata.Core.splicePhasesAfter "symbolicEval" [Strata.Core.passFunctionInlining]
    symPhases).toOption.getD symPhases

private def withUnrolling : List PipelinePhase :=
  (Strata.Core.splicePhasesAfter "symbolicEval"
    [Strata.Core.passBetaReduce, Strata.Core.passUnrollBoundedQuantifiers]
    symPhases).toOption.getD symPhases

private def withInliningAndUnrolling : List PipelinePhase :=
  (Strata.Core.splicePhasesAfter "symbolicEval"
    [Strata.Core.passFunctionInlining, Strata.Core.passBetaReduce,
     Strata.Core.passUnrollBoundedQuantifiers]
    symPhases).toOption.getD symPhases

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  functionInlining
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval check withInlining

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  betaReduce
  unrollBoundedQuantifiers
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval check withUnrolling

/-! Dead-definition elimination is in no default order either. It requires `noCalls`, `noLoops`,
`noPrecondsFromFuncs` and `typeAnnotated` and keeps every fact, so it fits after `symbolicEval`
and leaves the facts at exit unchanged. -/

private def withDeadDefElim : List PipelinePhase :=
  (Strata.Core.splicePhasesAfter "symbolicEval" [Strata.Core.passDeadDefElim]
    symPhases).toOption.getD symPhases

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  deadDefElim
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval check withDeadDefElim

/-! Run first, before `callElim`, `precondElim`, `loopElim` and `typeCheck`, the phase is
rejected: its required `noCalls`, `noLoops`, `noPrecondsFromFuncs` and `typeAnnotated` do not
hold yet. Erasing an unread `init` before `precondElim` would erase the precondition checks of
the functions it calls. -/

/--
info: rejected: phase #1 `deadDefElim` requires:
  • `noCalls`: no preceding phase guarantees it — phase #6 `callElim` later in this pipeline establishes it, so it may be ordered too late
  • `noLoops`: no preceding phase guarantees it — phase #11 `loopElim` later in this pipeline establishes it, so it may be ordered too late
  • `noPrecondsFromFuncs`: no preceding phase guarantees it — phase #8 `precondElim` later in this pipeline establishes it, so it may be ordered too late
  • `typeAnnotated`: no preceding phase guarantees it — phase #2 `typeCheck` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval report (Strata.Core.validatePipeline (Strata.Core.passDeadDefElim :: symPhases))

/-! A phase that can delete ill-typed code requires `typeAnnotated`, so it is
rejected before `typeCheck`. -/

/--
info: rejected: phase #1 `filterProcedures` requires `typeAnnotated` but no preceding phase guarantees it — phase #2 `typeCheck` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval report (Strata.Core.validatePipeline
  (Core.filterProceduresPipelinePhase ["main"] :: symPhases))

/-! After `callElim`, `noCalls` holds, but `noLoops` and `noPrecondsFromFuncs` do not yet. -/

/--
info: rejected: phase #6 `deadDefElim` requires:
  • `noLoops`: preceding phases only guarantee `wellFormedCalls, noCFGBodies, noCalls, typeAnnotated, exitsCovered, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers, noAssertOnlyCheckAssume` — phase #11 `loopElim` later in this pipeline establishes it, so it may be ordered too late
  • `noPrecondsFromFuncs`: preceding phases only guarantee `wellFormedCalls, noCFGBodies, noCalls, typeAnnotated, exitsCovered, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers, noAssertOnlyCheckAssume` — phase #8 `precondElim` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval report (do
  let phases ← Strata.Core.splicePhasesAfter "callElim"
    [Strata.Core.passDeadDefElim] symPhases
  Strata.Core.validatePipeline phases)

/-! Placed right after `loopElim`, the phase is accepted: every fact it requires holds by then. -/

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  deadDefElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval report (do
  let phases ← Strata.Core.splicePhasesAfter "loopElim"
    [Strata.Core.passDeadDefElim] symPhases
  Strata.Core.validatePipeline phases)

/-! `seqTotalize` requires `precondObligationsEmitted`, which only `precondElim` establishes. An
order that asserts `noPrecondsFromFuncs` and runs `seqTotalize` before `precondElim` is
rejected: run in that order, the rewrite would leave `precondElim` no checked operation to emit
a bounds obligation for. -/

/--
info: rejected: phase #8 `seqTotalize` requires `precondObligationsEmitted` but preceding phases only guarantee `noCFGBodies, noCalls, noPrecondsFromFuncs, typeAnnotated, exitsCovered, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers, noAssertOnlyCheckAssume` — phase #9 `precondElim` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval report (do
  let rest := corePipelinePhases.filter fun p =>
    p.phase.name != "precondElim" && p.phase.name != "seqTotalize"
  let phases ← Strata.Core.splicePhasesAfter "termCheck"
    [Strata.Core.assertPhase .noPrecondsFromFuncs, Strata.Core.passSeqTotalize,
     Strata.Core.passPrecondElim] rest
  Strata.Core.validatePipeline phases)

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  deadDefElim
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval report (do
  let phases ← Strata.Core.splicePhasesAfter "genOpaqueTypeParams"
    [Strata.Core.passDeadDefElim] symPhases
  Strata.Core.validatePipeline phases)

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  insertLoopInvariantAsserts
  loopElim
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  functionInlining
  betaReduce
  unrollBoundedQuantifiers
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval check withInliningAndUnrolling

/-! Unrolling on its own, with nothing established about the program, is refused. -/

/--
info: rejected: phase #1 `unrollBoundedQuantifiers` requires:
  • `noCFGBodies`: no preceding phase guarantees it
  • `noLoops`: no preceding phase guarantees it
  • `staticSingleAssignment`: no preceding phase guarantees it
  • `hasObligationForm`: no preceding phase guarantees it
  • `typeAnnotated`: no preceding phase guarantees it
-/
#guard_msgs in
#eval check [unrollBoundedQuantifiersPipelinePhase]

/-! Unrolling before symbolic evaluation is refused, even when an assert phase
supplies `staticSingleAssignment`: only symbolic evaluation establishes
`hasObligationForm`. -/

/--
info: rejected: phase #17 `unrollBoundedQuantifiers` requires `hasObligationForm` but preceding phases only guarantee `noCFGBodies, noCalls, noLoops, noLoopInvariants, noLoopMeasures, staticSingleAssignment, noBetaRedexes, noPrecondsFromFuncs, noNondetGuards, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers, noAssertOnlyCheckAssume` — phase #18 `symbolicEval` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval report (match Strata.Core.resolvePhases
    (symPhases ++ [Strata.Core.passUnrollBoundedQuantifiers])
    ((symPhases.map Strata.Core.phaseName).takeWhile (· != "symbolicEval") ++
     ["assertStaticSingleAssignment", "betaReduce", "unrollBoundedQuantifiers",
      "symbolicEval", "betaReduce"]) with
  | .ok ps => ValidatedPipeline.ofList ps
  | .error e => .error e)

/-! Every fact either phase requires it also preserves. -/

#guard requiredThenDropped unrollBoundedQuantifiersPipelinePhase == []

#guard requiredThenDropped functionInliningPipelinePhase == []

/--
info: rejected: phase #2 `functionInlining` requires `noPrecondsFromFuncs` but preceding phases only guarantee `wellFormedCalls, typeAnnotated, exitsCovered, opsResolved, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers` — phase #8 `precondElim` later in this pipeline establishes it, so it may be ordered too late
-/
#guard_msgs in
#eval report (Strata.Core.validatePipeline
  (match Strata.Core.splicePhasesAfter "typeCheck" [functionInliningPipelinePhase]
           symPhases with
   | .ok phases => phases
   | .error _ => []))

/-! Naming procedures to verify drops the others before the structured-body assertion, so it
does not reject a CFG body the caller did not ask about. Asking about the CFG-bodied procedure
itself still fails. -/

/-- The procedure `n` with body `b`, inputs `inputs`, contract `spec` and no outputs. -/
private def namedProc (n : String) (b : Procedure.Body)
    (inputs : @Lambda.LMonoTySignature Unit := []) (spec : Procedure.Spec := default) : Decl :=
  .proc { header := { name := n, typeArgs := [], inputs, outputs := [] }, spec, body := b }
    default

private def namedMixedProgram : Program :=
  { decls :=
      [namedProc "structured" (.structured [] false),
       namedProc "cfgHelper" (.cfg { entry := "entry", blocks :=
         [("entry", { cmds := [], transfer := .finish {} })] } false)] }

private def runPhases (phases : List PipelinePhase) (p : Program) : String :=
  let step (prog : Program) (ph : PipelinePhase) : Transform.CoreTransformM Program := do
    let (_, out) ← ph.transform prog
    return out
  match (phases.foldlM step p).run .emp with
  | (.ok _, _)    => "accepted"
  | (.error e, _) => s!"rejected: {e.message}"

/-- info: accepted -/
#guard_msgs in
#eval IO.println (runPhases (transformPipelinePhases
    { Core.VerifyOptions.quiet with proceduresToVerify := some ["structured"] }) namedMixedProgram)

/--
info: rejected: ❌ Expected every procedure body to be structured, but found procedure cfgHelper with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
-/
#guard_msgs in
#eval IO.println (runPhases (transformPipelinePhases
    { Core.VerifyOptions.quiet with proceduresToVerify := some ["cfgHelper"] }) namedMixedProgram)

/-! The type check runs before the filter and checks every CFG body, so an unrequested CFG
procedure that declares a local at two types still rejects the run. -/

private def cfgDuplicateLocalProgram : Program :=
  { decls :=
      [namedProc "structured" (.structured [] false),
       namedProc "cfgHelper" (.cfg { entry := "entry", blocks :=
         [("entry", { cmds := [.cmd (.init "w" (.forAll [] .bool) .nondet {})],
                      transfer := .finish {} }),
          ("next", { cmds := [.cmd (.init "w" (.forAll [] .int) .nondet {})],
                     transfer := .finish {} })] } false)] }

/--
info: rejected: ❌ Type checking error.
Procedure 'cfgHelper': [cfgHelper]: CFG-local `w` is declared at different types in different blocks.
-/
#guard_msgs in
#eval IO.println (runPhases (transformPipelinePhases
    { Core.VerifyOptions.quiet with proceduresToVerify := some ["structured"] })
    cfgDuplicateLocalProgram)

/-! The type check annotates both the contract and the body of a CFG procedure. Here the
precondition and a CFG command use the input `x` without a type; after the type check every
expression is annotated. -/

private def cfgUnannotatedProgram : Program :=
  { decls :=
      [namedProc "cfgHelper"
         (.cfg { entry := "entry", blocks :=
           [("entry", { cmds := [.cmd (.check "a" (Transform.createFvar "x") {})],
                        transfer := .finish {} })] } false)
         (inputs := [("x", .bool)])
         (spec := { preconditions := [("pre", { expr := Transform.createFvar "x" })],
                    postconditions := [] })] }

/-- info: annotated: true -/
#guard_msgs in
#eval IO.println (match Core.typeCheck .quiet cfgUnannotatedProgram with
  | .ok p =>
    s!"annotated: {Program.allExprs Lambda.LExpr.fullyAnnotated p}"
  | .error e => s!"rejected: {e.message}")

private def cfgBodiedProgram : Program :=
  { decls := [.proc
      { (default : Procedure) with
          header := { (default : Procedure.Header) with name := ⟨"cfgProc", ()⟩ }
          body := .cfg { entry := "entry", blocks := [] } false }
      default] }

/-! ### Configuring a pipeline by name

`--phases` resolves names against the option-derived phase list plus the extra
phases a user may name, and accepts an `assert<Fact>` form for every fact that
has an executable check. These pin that resolution, and that the resulting list
is validated the same way the default one is. The helpers live in the curated
`Strata.Core` API surface, so they are named in full here. -/

/-! An unknown name is a user error. The hint that follows it belongs to the command, which
knows the flags it offers, so this package adds only what the caller passes. -/

/-- info: Unknown phase name 'noSuchPhase'. -/
#guard_msgs in
#eval IO.println (match Strata.Core.resolvePhases symPhases ["noSuchPhase"] with
  | .ok ps => toString (ps.map Strata.Core.phaseName)
  | .error e => e)

/-- info: Unknown phase name 'noSuchPhase'. Use --display-phases to see the available phases. -/
#guard_msgs in
#eval IO.println (match Strata.Core.resolvePhases symPhases ["noSuchPhase"]
    (hint := "Use --display-phases to see the available phases.") with
  | .ok ps => toString (ps.map Strata.Core.phaseName)
  | .error e => e)

/-! Every fact with a check has an assert form; `typeAnnotated`, which has none,
does not, so `typeCheck` stays its only source. -/

/--
info: assertWellFormedCalls, assertNoCFGBodies, assertNoCalls, assertNoLoops, assertNoLoopInvariants, assertNoLoopMeasures, assertUniqueInits, assertLoopBodyNoInits, assertStaticSingleAssignment, assertNoBetaRedexes, assertNoLambdas, assertNoPrecondsFromFuncs, assertNoNondetGuards, assertHasObligationForm, assertNoProcedureContracts, assertNoPolymorphicProcedures, assertNoPolymorphicLemmas, assertNoPolymorphicFunctions, assertNoInits, assertTreeForm, assertExitsCovered, assertArmsHaveObligations, assertNoCFGCycles, assertVarsNotFunctions, assertOnlySmtStrings, assertNoAssertOnlyCheckAssume
-/
#guard_msgs (whitespace := lax) in
#eval IO.println (", ".intercalate (ProgramFact.all.filterMap fun f =>
  let nm := Strata.Core.assertPhaseName f
  (Strata.Core.assertPhaseFor nm).map (fun _ => nm)))

/-! An assert phase establishes just the fact it names and carries everything
else, which is what lets it stand in for the transform that established it. -/

/-- info: assertNoLoops establishes noLoops, preserves all: true -/
#guard_msgs in
#eval IO.println (match Strata.Core.assertPhaseFor "assertNoLoops" with
  | some p => s!"{Strata.Core.phaseName p} establishes {factNames p.establishes}, \
                 preserves all: {p.preserves.facts == ProgramFact.all}"
  | none => "no such assert phase")

/-! An all-assert pipeline is what a front end emitting already-passive Core
runs: the structured-body assertion, type checking, then one assert per remaining
fact the back end requires. It composes, transforms nothing, and checks everything. -/

private def allAssertNames : List String :=
  Strata.Core.assertPhaseName .noCFGBodies :: "typeCheck" ::
    ((backEndRequiredFacts.facts.filter (· != .noCFGBodies)).filterMap fun f =>
    let nm := Strata.Core.assertPhaseName f
    (Strata.Core.assertPhaseFor nm).map (fun _ => nm))

/--
info: accepted
phases:
  assertNoCFGBodies
  typeCheck
  assertNoCalls
  assertNoLoops
  assertStaticSingleAssignment
  assertNoBetaRedexes
  assertNoLambdas
  assertNoPrecondsFromFuncs
  assertHasObligationForm
  assertNoProcedureContracts
  assertNoPolymorphicProcedures
  assertNoPolymorphicFunctions
exit: wellFormedCalls, noCFGBodies, noCalls, noLoops, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, opsResolved, closedFunctionBodies, typesWellKinded, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval report (match Strata.Core.resolvePhases
                     (symPhases ++ [Strata.Core.passInlineAll])
                     allAssertNames with
  | .ok ps => Strata.Core.validatePipeline ps
  | .error e => .error e)

/-! An empty name list resolves to an empty pipeline. `ofList` accepts it — no
phase requires anything, so nothing can be violated — while `validatePipeline`
rejects it, since it checks delivery to the back end as well. -/

/-- info: resolves to [] -/
#guard_msgs in
#eval IO.println (match Strata.Core.resolvePhases symPhases [] with
  | .ok ps => s!"resolves to {ps.map Strata.Core.phaseName}"
  | .error e => s!"unexpected: {e}")

/-- info: accepted
phases: (none)
exit: (none) -/
#guard_msgs in
#eval check []

/--
info: rejected: phase #1 `the verification back end` requires:
  • `noCFGBodies`: no preceding phase guarantees it
  • `noCalls`: no preceding phase guarantees it
  • `noLoops`: no preceding phase guarantees it
  • `staticSingleAssignment`: no preceding phase guarantees it
  • `noBetaRedexes`: no preceding phase guarantees it
  • `noLambdas`: no preceding phase guarantees it
  • `noPrecondsFromFuncs`: no preceding phase guarantees it
  • `hasObligationForm`: no preceding phase guarantees it
  • `noProcedureContracts`: no preceding phase guarantees it
  • `noPolymorphicProcedures`: no preceding phase guarantees it
  • `noPolymorphicFunctions`: no preceding phase guarantees it
  • `typeAnnotated`: no preceding phase guarantees it
-/
#guard_msgs in
#eval report (Strata.Core.validatePipeline [])

/-! A caller that can prove facts of its own output assumes them at entry
instead, and the phases they made unnecessary can go. Here `noLoops` assumed at
entry lets both loop phases drop out, and the result still delivers what the
back end needs. -/

/--
info: accepted
phases:
  typeCheck
  desugarAsserts
  eraseAscriptions
  assertNoCFGBodies
  callElim
  termCheck
  precondElim
  seqTotalize
  genOpaqueTypeParams
  monomorphizeFunctions
  simplify
  nondetElim
  symbolicEval
  betaReduce
  commonSubexprElim
  lambdaLift
  separateVarNames
  stringsToSmt
exit: noCFGBodies, noCalls, noLoops, staticSingleAssignment, noBetaRedexes, noLambdas, noPrecondsFromFuncs, hasObligationForm, noProcedureContracts, noPolymorphicProcedures, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, triggerOpsInTriggers
-/
#guard_msgs in
#eval report (Strata.Core.validatePipelineFrom factSet![.noLoops]
  (symPhases.filter fun p =>
    Strata.Core.phaseName p ∉ ["loopElim", "insertLoopInvariantAsserts"]))

/-! Dropping those two phases without assuming the fact is rejected, naming the
phase that needed it. -/

/--
info: rejected: phase #13 `symbolicEval` requires `noLoops` but preceding phases only guarantee `noCFGBodies, noCalls, noPrecondsFromFuncs, noNondetGuards, noPolymorphicProcedures, noPolymorphicLemmas, noPolymorphicFunctions, typeAnnotated, exitsCovered, closedFunctionBodies, groundFunctionBodies, typesWellKindedAtDeclared, opsCoreOrMonotyped, triggerOpsInTriggers, noAssertOnlyCheckAssume`
-/
#guard_msgs in
#eval report (Strata.Core.validatePipeline
  (symPhases.filter fun p =>
    Strata.Core.phaseName p ∉ ["loopElim", "insertLoopInvariantAsserts"]))

/-! The `--display-phases` text: the default order as a pasteable argument, then
the phases that exist but are not in it. -/

/--
info: To run the phases in the default order:

  --phases typeCheck,desugarAsserts,eraseAscriptions,assertNoCFGBodies,callElim,termCheck,precondElim,seqTotalize,insertLoopInvariantAsserts,loopElim,genOpaqueTypeParams,monomorphizeFunctions,simplify,nondetElim,declObligations,wp,ssa,wpLoop,betaReduce,contextualRewrite,lambdaLift,separateVarNames,stringsToSmt

You can change this order. Give it back to --phases with no input file and
Strata reports whether it composes without verifying anything.
To see what each phase requires and delivers, use --display-phase-contracts.

Available, not in the default order:

  inlineProcedures
-/
#guard_msgs in
#eval IO.println (Strata.Core.displayPhasesText
  { select := "--phases", displayContracts := "--display-phase-contracts" }
  corePipelinePhases (extras := [Strata.Core.passInlineAll]))

/-! The flag that sentence names prints each phase's contract, which is what a reader
assembling a phase list has to compare. -/

/--
info: # required here, and does not hold   V starts holding here   | holds, and is carried on
+ required here, holds, and is carried on   : not holding, but would be carried   (blank) not holding, and would not be carried
WF: wellFormedCalls   CF: noCFGBodies   Ca: noCalls   Lo: noLoops
LI: noLoopInvariants   LM: noLoopMeasures   UI: uniqueInits   LB: loopBodyNoInits   SS: staticSingleAssignment   BR: noBetaRedexes   La: noLambdas   PF: noPrecondsFromFuncs   PO: precondObligationsEmitted   NG: noNondetGuards   HO: hasObligationForm   PC: noProcedureContracts   PP: noPolymorphicProcedures   PL: noPolymorphicLemmas   Po: noPolymorphicFunctions   TA: typeAnnotated   In: noInits   TF: treeForm   EC: exitsCovered   AH: armsHaveObligations   Cb: noCFGCycles   VN: varsNotFunctions   OS: onlySmtStrings   OR: opsResolved   Cl: closedFunctionBodies   GF: groundFunctionBodies   TW: typesWellKinded   Ty: typesWellKindedAtDeclared   OC: opsCoreOrMonotyped   TO: triggerOpsInTriggers   AO: noAssertOnlyCheckAssume

                             WF  Ca  LI  UI  SS  La  PO  HO  PP  Po  In  EC  Cb  OS  Cl  TW  OC  AO
phase                          CF  Lo  LM  LB  BR  PF  NG  PC  PL  TA  TF  AH  VN  OR  GF  Ty  TO
 1 callElim                  # : V : : :           :   :   : : : : #     :   :       :   : :   : :
 2 betaReduce                  : | : : :     : V   :   : : : : : : # : : : : :   :   : : : : : : :
   the verification back end   # + #         # + # #     # # #   # #
-/
#guard_msgs in
#eval IO.println (Strata.Core.displayPhaseContractsText
  [Strata.Core.passCallElim, Strata.Core.passBetaReduce])

/-! Feeding `--display-phases`' output back through `--phases` reproduces the
default pipeline, which is the round-trip the two flags promise. -/

/-- info: true -/
#guard_msgs in
#eval IO.println (toString (match Strata.Core.resolvePhases
    (symPhases ++ [Strata.Core.passInlineAll])
    (symPhases.map Strata.Core.phaseName) with
  | .ok ps => ps.map Strata.Core.phaseName == symPhases.map Strata.Core.phaseName
  | .error _ => false))

private def runAsserter (phase : PipelinePhase) (p : Program) : String :=
  match (phase.transform p).run .emp with
  | (.ok _, _)    => "accepted"
  | (.error e, _) => s!"rejected: {e.message}"

/--
info: rejected: ❌ Expected every procedure body to be structured, but found procedure cfgProc with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
-/
#guard_msgs in
#eval IO.println (runAsserter (ProgramFact.assertPhase .noCFGBodies) cfgBodiedProgram)

/-- info: accepted -/
#guard_msgs in
#eval IO.println (runAsserter (ProgramFact.assertPhase .noCFGBodies) { decls := [] })

-- The phase that `--phases assertNoCFGBodies` names reports the same message.
/--
info: rejected: ❌ Expected every procedure body to be structured, but found procedure cfgProc with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
-/
#guard_msgs in
#eval IO.println (match Strata.Core.assertPhaseFor "assertNoCFGBodies" with
  | some phase => runAsserter phase cfgBodiedProgram
  | none => "no such phase")

/-! ### Requirements are enforced on the program, not only on the contracts

A phase rejects a program that fails a fact it requires, where its own walk meets
the offending construct. A caller invoking a phase directly, or a broken
`establishes` claim upstream, therefore gets an error naming the phase and the
construct. -/

/-- info: rejected: ❌ CommonSubexprElim: procedure cfgProc has a CFG body; common subexpressions can only be eliminated from structured bodies. -/
#guard_msgs in
#eval IO.println (runAsserter commonSubexprElimPhase cfgBodiedProgram)

/-! The phases that do not require `noCFGBodies` accept a CFG body: call elimination and
    precondition elimination rewrite the commands of its blocks, and the others keep it. -/
/-- info: [accepted, accepted, accepted, accepted, accepted, accepted] -/
#guard_msgs in
#eval IO.println ([callElimPipelinePhase, precondElimPipelinePhase, termCheckPipelinePhase,
  insertLoopInvariantAssertsPipelinePhase, loopElimPipelinePhase,
  NondetElim.nondetElimPipelinePhase].map (runAsserter · cfgBodiedProgram))

/-! A non-polymorphic procedure with a CFG body is passed through unchanged:
    there is nothing to monomorphize, so structural checks are skipped. -/
/-- info: accepted -/
#guard_msgs in
#eval IO.println (runAsserter genOpaqueTypeParamsPipelinePhase cfgBodiedProgram)

/-! For a *polymorphic* procedure the noCalls check fires, in a structured body and in the
    blocks of a CFG body, because monomorphization per procedure is only sound once calls are
    gone. A polymorphic CFG body without calls is substituted block by block. -/

private def polyProgOf (typeArgs : List String) (body : Procedure.Body) : Program :=
  { decls := [.proc { (default : Procedure) with header.typeArgs := typeArgs, body := body }
      default] }

/-- info: accepted -/
#guard_msgs in
#eval IO.println (runAsserter genOpaqueTypeParamsPipelinePhase
  (polyProgOf ["T"] (.cfg { entry := "entry", blocks := [] } false)))

/-- A CFG body whose one block calls `f`. -/
private def cfgCallBody : Procedure.Body :=
  .cfg {
    entry := "entry"
    blocks := [("entry", { cmds := [.call "f" none [] #[]], transfer := .finish #[] })] } false

/-- info: rejected: ❌ GenOpaqueTypeParams: procedure _ still contains a call; eliminate calls before running this pass. -/
#guard_msgs in
#eval IO.println (runAsserter genOpaqueTypeParamsPipelinePhase (polyProgOf ["T"] cfgCallBody))

/-- info: rejected: ❌ GenOpaqueTypeParams: procedure _ still contains a call; eliminate calls before running this pass. -/
#guard_msgs in
#eval IO.println (runAsserter genOpaqueTypeParamsPipelinePhase
  (polyProgOf ["T"] (.structured [Statement.call "f" none [] {}] false)))

/-! A non-polymorphic procedure with a call is similarly accepted:
    monomorphization is a no-op, so the noCalls precondition does not apply. -/
/-- info: accepted -/
#guard_msgs in
#eval IO.println (runAsserter genOpaqueTypeParamsPipelinePhase
  (progOf [Statement.call "f" none [] {}]))

/-! Symbolic evaluation reports a `loop` and a CFG body through the evaluator's
error channel. -/

/-- A loop with a deterministic guard: a nondeterministic one is refused earlier,
    by the check that `nondetElim` has run, so it would not reach the loop case. -/
private def loopProgram : Program :=
  progOf [.loop (.det trueExpr) none [] [] {}]

/--
info: rejected: ❌ Symbolic evaluation error.
procedure '_': [ERROR] cannot evaluate a `loop` statement: eliminate loops before symbolic evaluation
-/
#guard_msgs in
#eval IO.println (runAsserter (symbolicEvalPipelinePhase) loopProgram)

/--
info: rejected: ❌ Symbolic evaluation error.
toCoreProofObligationProgram: procedure 'cfgProc' has a CFG body; symbolic evaluation supports only structured bodies. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound).
-/
#guard_msgs in
#eval IO.println (runAsserter (symbolicEvalPipelinePhase) cfgBodiedProgram)

/-! The back end enforces its own requirements the same way. A CFG body would
otherwise yield no obligations at all, leaving a procedure's assertions unchecked
and unreported, and a function precondition surviving `precondElim` is an
obligation nothing generates while the encoder emits total safe arithmetic on the
strength of it having been checked. -/

/-- Render an extraction outcome. -/
private def runExtraction (p : Program) : String :=
  match Core.ObligationExtraction.extractObligations p with
  | .ok obs => s!"extracted {obs.size}"
  | .error e => s!"rejected: {e}"

/-- info: rejected: ObligationExtraction: procedure 'cfgProc' has a CFG body; obligations can only be extracted from structured bodies -/
#guard_msgs in
#eval IO.println (runExtraction cfgBodiedProgram)

/-- info: rejected: ObligationExtraction: function 'f' still carries a precondition; run precondition elimination before extracting obligations -/
#guard_msgs in
#eval IO.println (runExtraction
  { decls := [.func { name := "f", inputs := .empty, output := Lambda.LMonoTy.tcons "int" [],
                      preconditions := [{ expr := trueExpr, md := default }] } default] })

/-! A precondition can survive on a recursive-function block as well as on a
plain function, and `Program.noFuncPreconditions` inspects both, so extraction
rejects both. -/

/-- info: rejected: ObligationExtraction: function 'f' still carries a precondition; run precondition elimination before extracting obligations -/
#guard_msgs in
#eval IO.println (runExtraction
  { decls := [.recFuncBlock
      [{ name := "f", inputs := .empty, output := Lambda.LMonoTy.tcons "int" [],
         preconditions := [{ expr := trueExpr, md := default }] }] default] })

/-! A block whose functions carry no precondition is accepted, so the guard
rejects the precondition rather than the declaration kind. -/

/-- info: extracted 0 -/
#guard_msgs in
#eval IO.println (runExtraction
  { decls := [.recFuncBlock
      [{ name := "f", inputs := .empty, output := Lambda.LMonoTy.tcons "int" [],
         body := some trueExpr }] default] })

/-! A procedure contract survives only if symbolic evaluation did not run, which turns
it into assumptions and assertions. Extraction walks bodies only, so it rejects such a
procedure rather than drop the contract, and `assertPhase .noProcedureContracts` rejects
it when a pipeline checks the fact. -/

/-- A program whose procedure `p` still carries an `ensures` clause. -/
private def withEnsures : Program :=
  { decls := [.proc { header := { name := "p", typeArgs := [], inputs := [], outputs := [] },
                      spec := { preconditions := [],
                                postconditions := [("post", { expr := trueExpr, md := default })] },
                      body := .structured [] false } default] }

/-- info: rejected: ObligationExtraction: procedure 'p' still carries a requires or ensures clause; obligations can only be extracted from procedures without a contract -/
#guard_msgs in
#eval IO.println (runExtraction withEnsures)

/-- info: rejected: ❌ Expected noProcedureContracts, but the program does not satisfy it. -/
#guard_msgs in
#eval IO.println (match Strata.Core.assertPhaseFor
    (Strata.Core.assertPhaseName .noProcedureContracts) with
  | some phase => runAsserter phase withEnsures
  | none => "no such phase")

/-! A procedure's parameters reach the obligations as free variables under their own
names. One named like a constant would be read as that constant, constrained by its
axioms, so the back end's last phase gives it a fresh name first (`separated`, as
`separateVarNames` does), and extraction refuses a program where that has not happened. -/

/-- info: rejected: ObligationExtraction: a procedure variable has the name of a function or constant, which the obligations would read as that function; end the pipeline with separateVarNames -/
#guard_msgs in
#eval IO.println (match Core.ObligationExtraction.extractObligations
    { decls := [.func { name := "r", inputs := .empty, output := Lambda.LMonoTy.tcons "int" [] }
                  default,
                .proc { header := { name := "p", typeArgs := [],
                                    inputs := [("r", Lambda.LMonoTy.tcons "int" [])],
                                    outputs := [] },
                        spec := { preconditions := [], postconditions := [] },
                        body := .structured [] false } default] } with
  | .ok _ => "extracted"
  | .error e => s!"rejected: {e}")

/-- The goals extraction produces, as text, from the program with its variables named like a
    function renamed apart. -/
private def extractedGoals (p : Program) : String :=
  match Core.ObligationExtraction.extractObligations (Core.ObligationExtraction.separated p) with
  | .ok obs => toString (obs.toList.map fun o => Std.format o.obligation)
  | .error e => s!"rejected: {e}"

/-- A program whose procedure checks its parameter `x` next to a constant `c`. -/
private def paramNextToConst (x c : String) : Program :=
  { decls := [.func { name := c, inputs := .empty, output := Lambda.LMonoTy.tcons "int" [] } default,
              .proc { header := { name := "p", typeArgs := [],
                                  inputs := [(x, Lambda.LMonoTy.tcons "int" [])], outputs := [] },
                      spec := { preconditions := [], postconditions := [] },
                      body := .structured [Statement.check "nz"
                        (.eq testLoc (.read testLoc x (some (Lambda.LMonoTy.tcons "int" [])))
                          (.intConst testLoc 0)) {}] false } default] }

/-- info: [r@1 == 0] -/
#guard_msgs in
#eval IO.println (extractedGoals (paramNextToConst "r" "r"))

/-! The fresh name avoids the body's own variables: with a local `r@1` already in the
body, the parameter becomes `r@2`. -/

/-- info: [r@2 == r@1] -/
#guard_msgs in
#eval IO.println (extractedGoals
  { decls := [.func { name := "r", inputs := .empty, output := Lambda.LMonoTy.tcons "int" [] } default,
              .proc { header := { name := "p", typeArgs := [],
                                  inputs := [("r", Lambda.LMonoTy.tcons "int" [])], outputs := [] },
                      spec := { preconditions := [], postconditions := [] },
                      body := .structured [
                        Statement.init "r@1" (.forAll [] (Lambda.LMonoTy.tcons "int" []))
                          (.det (.intConst testLoc 0)) {},
                        Statement.check "eq"
                          (.eq testLoc (.read testLoc "r" (some (Lambda.LMonoTy.tcons "int" [])))
                            (.read testLoc "r@1" (some (Lambda.LMonoTy.tcons "int"
                                [])))) {}] false } default] })

/-! A parameter named like a nullary constructor is renamed too: `Nil` is a constant of
the datatype's factory. -/

/-- info: [Nil@1 == 0] -/
#guard_msgs in
#eval IO.println (extractedGoals
  { decls := [.type (.data [{ name := "L", typeArgs := [],
                               constrs := [{ name := "Nil", args := [], testerName := "L..isNil" }],
                               constrs_ne := by simp }]) default,
              .proc { header := { name := "p", typeArgs := [],
                                  inputs := [("Nil", Lambda.LMonoTy.tcons "int" [])], outputs := [] },
                      spec := { preconditions := [], postconditions := [] },
                      body := .structured [Statement.check "nz"
                        (.eq testLoc (.read testLoc "Nil" (some (Lambda.LMonoTy.tcons "int" [])))
                          (.intConst testLoc 0)) {}] false } default] })

/-! A parameter with a name of its own keeps it. -/

/-- info: [y == 0] -/
#guard_msgs in
#eval IO.println (extractedGoals (paramNextToConst "y" "r"))

/-! An unevaluable procedure stops the run rather than being skipped: a program
where a good procedure and a bad one sit side by side would otherwise verify the
good one and report nothing about the other, whose assertions were never
checked. -/

private def mixedProgram : Program :=
  { decls :=
      [.proc { (default : Procedure) with body := .structured [] false } default,
       .proc { (default : Procedure) with body := .cfg { entry := "entry", blocks := [] } false } default] }

/--
info: rejected: ❌ Symbolic evaluation error.
toCoreProofObligationProgram: procedure '_' has a CFG body; symbolic evaluation supports only structured bodies. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound).
-/
#guard_msgs in
#eval IO.println (runAsserter (symbolicEvalPipelinePhase) mixedProgram)

/-! Linked extraction rejects a lemma declaration: symbolic evaluation turns lemmas into
obligations, so a lemma reaching extraction would otherwise go unchecked. -/

/-- Render a linked-extraction outcome. -/
private def runLinkedExtraction (p : Program) : String :=
  match Core.ObligationExtraction.extractLinkedObligations p with
  | .ok obs => s!"extracted {obs.size}"
  | .error e => s!"rejected: {e}"

/-- info: rejected: ObligationExtraction: lemma 'l' reached linked obligation extraction; lemmas must be turned into obligations before extraction -/
#guard_msgs in
#eval IO.println (runLinkedExtraction { decls := [.lemma { name := "l", e := trueExpr } default] })

/-! Linked extraction rejects a procedure that still carries a contract, as `extractObligations`
does. -/

/-- info: rejected: ObligationExtraction: procedure 'p' still carries a requires or ensures clause; obligations can only be extracted from procedures without a contract -/
#guard_msgs in
#eval IO.println (runLinkedExtraction withEnsures)
