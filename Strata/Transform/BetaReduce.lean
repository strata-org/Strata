/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
import all Strata.DL.Imperative.Stmt

/-! # Beta Reduction

Core-to-Core transformation that beta-reduces directly-applied lambda redexes
(`(fun x => body)(arg)`) in every expression of the program: function
definition bodies and axioms (top-level and recursive), top-level axioms,
`distinct` facts, procedure spec clauses, and all statement expressions in
procedure bodies (structured and CFG form).

Such redexes arise from front-end lowerings that name an intermediate value
with a `let`-style binding. For example, a pattern-match binding like Java's
`instanceof` pattern (`if (r instanceof Circle c) { … c … }`, which introduces
`c` as a name for the checked value `r`) lowers to the redex
`(fun c => … c …)(r)` — a *let-alias* redex. Argument-value preconditions
supplied by a front end can likewise inject constant-lambda redexes
`(fun ignored => e)(arg)` into obligation expressions. The SMT encoder cannot
encode an `.app` of an abstraction, so such redexes must be contracted before
encoding.

The phase is currently scheduled at the end of `corePipelinePhases`; in
principle it could run at any point after type checking. Reduction uses the
erasing `LExpr.betaReduceRedexesWith`, with the evaluator's location merging
(`LExpr.mergeMetadataForSubst`). The termination checker — the one consumer
that must not erase calls hidden in dead arguments — does not rely on this
phase: it runs on the unreduced program with its own non-erasing
`betaReduceRedexesPreservingArgs`.

Genuine higher-order function bodies still contain an abstraction after
reduction; the SMT encoder continues to reject those with its existing
diagnostics.
-/

public section

namespace Core.BetaReduce

open Lambda Imperative

/-- Beta-reduce the redexes of `e`. See the module header for how locations are
merged during reduction. -/
private def reduceExpr (e : Expression.Expr) : Expression.Expr :=
  LExpr.betaReduceRedexesWith LExpr.mergeMetadataForSubst e

/-- Beta-reduce every expression of a top-level function declaration: its body,
    axioms, preconditions, and measure. -/
private def reduceFunction (f : Function) : Function :=
  f.mapExprs reduceExpr

mutual
/-- Beta-reduce all expressions in a statement, recursing into the statements
    nested in blocks, conditional branches, and loop bodies. -/
private def reduceStmt (s : Statement) : Statement :=
  match s with
  | .cmd c => .cmd (Command.mapExpr reduceExpr c)
  | .block l ss md => .block l (reduceBlock ss) md
  | .ite (.det c) tss ess md =>
    .ite (.det (reduceExpr c)) (reduceBlock tss) (reduceBlock ess) md
  | .ite .nondet tss ess md =>
    .ite .nondet (reduceBlock tss) (reduceBlock ess) md
  | .loop (.det g) measure inv body md =>
    .loop (.det (reduceExpr g)) (measure.map reduceExpr)
      (inv.map fun (l, e) => (l, reduceExpr e)) (reduceBlock body) md
  | .loop .nondet measure inv body md =>
    .loop .nondet (measure.map reduceExpr)
      (inv.map fun (l, e) => (l, reduceExpr e)) (reduceBlock body) md
  | .exit l md => .exit l md
  termination_by Imperative.Stmt.sizeOf s

/-- Beta-reduce all expressions in a block of statements. -/
private def reduceBlock (ss : List Statement) : List Statement :=
  match ss with
  | [] => []
  | s :: rest => reduceStmt s :: reduceBlock rest
  termination_by Imperative.Block.sizeOf ss
end

/-- **Beta reduction of a statement list**: every expression of every statement, nested ones
    included, with its directly applied abstractions contracted, as the phase rewrites a
    structured procedure body. -/
def betaReduceBlock (ss : List Statement) : List Statement :=
  reduceBlock ss

/-- Beta-reduce all expressions in a basic block: its commands, its transfer guard and its
    metadata. -/
private def reduceBasicBlock (blk : Imperative.BasicBlock String Command Expression) :
    Imperative.BasicBlock String Command Expression :=
  { cmds := blk.cmds.map (Command.mapExpr reduceExpr)
    transfer := blk.transfer.mapGuard reduceExpr
    md := blk.md.mapExprs reduceExpr }

/-- Beta-reduce all lambda redexes in every expression of the program. -/
def betaReduceProgram (p : Program) : Program :=
  { p with decls := p.decls.map fun decl =>
      match decl with
      | .proc proc md =>
        let spec := { proc.spec with
          preconditions := proc.spec.preconditions.map
            fun (n, c) => (n, { c with expr := reduceExpr c.expr }),
          postconditions := proc.spec.postconditions.map
            fun (n, c) => (n, { c with expr := reduceExpr c.expr }) }
        let body := match proc.body with
          | .structured ss o => .structured (reduceBlock ss) o
          | .cfg g o => .cfg { g with blocks := g.blocks.map fun (l, b) => (l, reduceBasicBlock b) } o
          | .abstract => .abstract
        .proc { proc with spec := spec, body := body } md
      | .func f md => .func (reduceFunction f) md
      | .recFuncBlock fs md => .recFuncBlock (fs.map reduceFunction) md
      | .ax a md => .ax { a with e := reduceExpr a.e } md
      | .lemma l md => .lemma { l with e := reduceExpr l.e } md
      | .distinct n es md => .distinct n (es.map reduceExpr) md
      | d => d }

end Core.BetaReduce

/-- BetaReduce pipeline phase: contracts directly-applied lambda redexes in
    every program expression, so the SMT encoder never sees a reducible `.app`
    of an abstraction. Model-preserving: beta reduction does not change the
    value of any expression. -/
def Core.betaReducePipelinePhase : Core.PipelinePhase :=
  -- Contracting every redex is the phase's whole purpose, hence
  -- `noBetaRedexes`. `betaReduceRedexesWith` is fuel-bounded, so a term no budget
  -- normalizes, such as an ill-typed self-application, comes back with a
  -- redex intact: that is the one way the claim can fail. Contracting `(λx. b) a` to `b[a/x]`
  -- leaves every free-variable occurrence of the redex as it is, and adds none: a function's
  -- body stays closed and its axioms annotated (`closedFunctionBodies`). Its annotations are
  -- among the redex's, so the types it writes stay well kinded (`typesWellKinded`,
  -- `typesWellKindedAtDeclared`) and ground
  -- (`groundFunctionBodies`), and its operators are the redex's at their annotations
  -- (`opsCoreOrMonotyped`). These, which `stringsToSmt` requires after it, are declared, not
  -- proved, like every fact of this phase (`unproved` is all of them).
  Core.modelPreservingPipelinePhase "betaReduce" (maintainsIdentPrefixes := true)
    (requires := factSet![.typeAnnotated])
    (establishes := factSet![.noBetaRedexes])
    -- `noAssertOnlyCheckAssume` is declared, not proved: the phase rewrites expressions only.
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment, .noPrecondsFromFuncs, .noNondetGuards,
                         .hasObligationForm, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .noInits, .treeForm,
                         .exitsCovered, .armsHaveObligations, .noCFGCycles, .onlySmtStrings,
                         .closedFunctionBodies, .groundFunctionBodies, .typesWellKinded, .typesWellKindedAtDeclared,
                         .opsCoreOrMonotyped, .triggerOpsInTriggers, .noAssertOnlyCheckAssume])
    fun prog => do
      return (true, Core.BetaReduce.betaReduceProgram prog)

end -- public section
