/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.CFGCorrect
public import Strata.Transform.ContextualRewrite.RulesCorrect
public import Strata.Transform.Specification
public import Strata.Transform.FoldAxiomsCorrect
public import Strata.Languages.Core.Logic.LangDef
public import Strata.Transform.ContextualRewrite.GatesCorrect
public import Strata.DL.Imperative.BigStep.GoalRewrite
public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Analysis.ProcedureCorrectness
public import Strata.Languages.Core.DeclFormulas
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTransform
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.DL.Imperative.BigStep.GoalRewriteProps
import Strata.Transform.SpecificationProps
import Strata.Transform.SpecHoareConnection
import Strata.Languages.Core.StmtExtendCallBridgeProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.Transform.FoldAxiomsEntry
import Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote

/-! # The contextual rewriting phase keeps assertions valid

A run of `contextualRewritePhase` builds the engine's environment from the program's function
table `F` (`Simplify.programFactory` of the program without copy marks, `withoutCopyMarks`),
replaces each procedure body by the one the walk writes from the facts of the ground axioms
declared before the procedure (`contextualRewritePhase_body`), and each lemma's goal by the
one the engine writes; everything else is kept, in order (`contextualRewritePhase_decls`).
On a program without lemmas and without control-flow graph bodies, it only replaces the goals
of some `assert`s of structured bodies by `true` (`contextualRewritePhase_bodyRel`).

The theorems are about one body at a time, structured or a control-flow graph, over Core's
event semantics; the phase leaves an abstract body as it is. A structured body is taken to make no call (`StructuredOk`), which the phase's
requirement `noCalls` gives. The walk itself handles calls: it forgets the variables a call
writes back to and assumes nothing about the callee. But the phase rewrites the callees' bodies
too, so the same theorems for bodies with calls would read the runs of the input and of the
output under two procedure tables, one relating each callee to its rewrite. A call-free body
reads no table, so the theorems about structured bodies hold for every table `π`; those about
graphs fix one table `π` for the calls on both sides, which in the pipeline plays no part. For
each body:

* the rewritten body over-approximates the traces of the original, and conversely, in the
  form of `Specification.OverapproximatesTracesUptoWhen`, event for event up to the first
  assumption that fails, from every entry where the phase is sound (`EntryOK`)
  (`rewriteStructured_overapproximates`, `rewriteStructured_overapproximates_rev`,
  `rewriteCFG_overapproximates`, `rewriteCFG_overapproximates_rev`,
  `contextualRewritePhase_overapproximates`);
* the phase preserves assertion validity, in the form of
  `Specification.AssertValidityPreservedWhen`: an assertion valid on the traces of the
  rewritten body, from the gated entries that satisfy a predicate `Pre`, is valid on those of
  the original from the gated entries that satisfy `Pre`, where the phase is sound and the
  original's goals have values (`contextualRewritePhase_assertValid`, with the entry
  conditions in the languages `coreBlockWhen` and `coreCFGWhen`);
* where the original's goals have values, the traces correspond by a relation that carries
  validity back (`UpToFailedAssumeValued EvRel`, `rewriteStructured_overapproximates_valued`,
  `rewriteCFG_overapproximates_valued`), so the generic verifier lemma of `Specification`
  applies: a verifier sound on the gated entries that passes the rewritten body makes every
  assertion of the original valid (`contextualRewritePhase_validOnTracesVerifier`);
* a Core Hoare triple proved on a rewritten structured body holds of the original, from the
  entries where the phase is sound and the original's goals have values
  (`contextualRewrite_triple`);
* for bug finding, a failure of an assertion on a trace of the original, after assumptions
  that hold, is one on a trace of the rewrite; conversely, where the original's goals have
  values, a failure or a satisfying occurrence on a trace of the rewrite is one on a trace of
  the original, so satisfiability carries back (`rewriteStructured_bugFinding`,
  `rewriteCFG_bugFinding`, `contextualRewritePhase_assertSatisfiable`);
* a lemma's new goal has the old one's value in every model of the table where the ground
  axioms declared before it hold (`contextualRewritePhase_lemma`);
* for a structured body whose goals are typed (`GoalsTyped`), validity, a verifier's verdict
  and Hoare triples carry back from the verifier's entries (`VerifierEntry`: the parts of
  `ProcEntryEnv`, and of the precondition of `Procedure.contractTriple`, that the phase reads),
  with `EntryOK` and `GoalsHaveValues` derived (`contextualRewritePhase_assertValid_fromEntry`,
  `contextualRewritePhase_validOnTracesVerifier_fromEntry`,
  `contextualRewrite_triple_fromEntry`).

The traces need not correspond after an assumption that fails: the facts an assumption gives
hold only where it does, and Core's semantics runs past an assumption that fails, so after one
a rewritten goal may have another value. Such a goal claims nothing, as validity reads an
assertion only where the assumptions before it hold.

## Hypotheses

Each is assumed; the reason it is expected to hold is given, and none of these reasons is
proved here.

* `FactoryFacts F program`, about the program's function table, which depends on what the
  earlier phases put in the transform state's factory. Proving its two parts needs
  invariants of the transform state and of type checking, given below; those proofs belong in
  a change of their own.
  * it keeps Core's Boolean connectives and integer operations (`BuiltinsKept`). Reason: the
    transform state's factory starts as Core's, type checking rejects a function declaration
    named like one of its functions (a variable may be named like a function, but it is a
    free variable of the expressions, not an operator), and monomorphization copies only
    polymorphic functions. A proof needs an invariant that the factory starts as Core's and
    that no pass replaces a function named like a Core connective or integer operation;
  * its datatype functions are the generated ones (`DatatypeFuncs`, for the program's
    datatype blocks): a function read by the name of a generated constructor, tester,
    selector or eliminator (`readName`: its own name, or, for a function marked as a copy
    with `FuncAttr.monoCopyOf`, the name of the function it copies) is that function at an
    instance of its type parameters, with its evaluator and its `isConstr` flag
    (`instances`); every constructor of the table is that of a constructor of a block
    (`constrs`); generating the functions of each block succeeds (`generated`); and the
    blocks pass the checks type checking runs when it adds them (`names`, `checked`).
    Reason: type checking rejects a function declaration named like a generated function.
    Only monomorphization marks a function as a copy (`MonomorphizeFunctions.markCopyOf`), and
    only the copies it adds to the transform state's factory, which it builds from the
    original by record updates that keep `isConstr` (a field of `Lambda.Func`), taking the
    original's evaluator by name (`MonomorphizeFunctions.updateFactory`). `instances` relies
    on these marks being unforgeable: a mark on any other function is dropped before the
    theories read it: on the functions the program declares, by the phase
    (`withoutCopyMarks`, which `Env.ofProgram` applies, with `FuncAttr.withoutMonoCopyOf`) and
    by type checking (`Core.Env.addFactoryFunc`, with `FuncAttr.withoutFactoryMarks`); on the
    functions a caller of `Core.verifyPipeline` supplies (its `moreFns`), by `verifyPipeline`
    before it adds them to the factory, with `FuncAttr.withoutFactoryMarks`. A
    declaration named like a copy, which a pipeline that skips monomorphization can keep, is
    read by its own name. A proof needs that type checking rejects declarations named like
    generated functions and that monomorphization keeps the evaluator and `isConstr` of what
    it copies; `constrs`, `generated`, `names` and `checked` would follow from
    `TypeFactory.addMutualBlock`.
* `AxiomsOk F pre`, `StructuredOk F ss`, `CFGOk F cfg`: the ground axioms declared before the
  procedure and the expressions of its body have operators annotated at instances of their
  signatures in `F`, and are fully annotated, and a structured body makes no call. Reason: type
  checking annotates operators so, and `typeAnnotated` and `noCalls` are requirements of the
  phase.
* `EntryOK` on the entry environment, part of the entry relation. Its parts are what the
  solver provides, as it checks each obligation in every model of the program's declarations
  where the axioms hold. The last section derives it at the verifier's entries
  (`entryOK_of_verifierEntry`), whose function table is the one the procedure sees
  (`Program.factoryBeforeProcedure`) and where the axioms and `distinct` declarations before
  it hold (`AxiomsBeforeProcedureDecl`):
  * its model is a model of `F` (`ModelOf`). Every model's sorts are inhabited
    (`M.model.allInhabited`), as the map and sequence laws, stated for every valuation, need.
    The testers of the program's datatypes then mean what they say in it, by their generated
    evaluators and `FactoryG.InterpConsistent` (`testerModeled_of_generated`), so no hypothesis
    states it. A model of the table the procedure sees is one of `F` when it interprets the
    functions of `F` beyond that table as their definitions say (`ExtrasModeled`,
    `modelOf_of_extrasModeled`), which holds when that table is `F` (`extrasModeled_self`).
    Otherwise this stays assumed: `F` also holds the functions and datatypes declared after
    the procedure, the copies monomorphization adds and the functions a caller of
    `Core.verifyPipeline` supplies, which the verifier's entry leaves unconstrained. A
    procedure entry over the transform state's table, as the declarations entry is
    (`Specification.Analysis.IsCoreEntryAt`), would give it;
  * the ground axioms declared before the procedure hold in a store that agrees with the
    entry store outside the procedure's parameters and the variables its body declares
    (`procLocals`), with their annotations agreeing with it. The body starts from the axioms'
    facts without those that mention one of these, so the two stores may differ on them. At
    a verifier's entry the
    axioms hold in the entry store, which gives this when they are closed (`AxiomsClosed`.
    Reason: type checking checks an axiom with no variable in scope) and no earlier procedure
    has the procedure's name (type checking rejects a second declaration of a name).
* The gate of the event language at the entry (`BlockInitEnvWF`, `CFGInitEnvWF`), which every
  trace statement takes: Core's semantics runs from such entries. For a statement list its
  typing of the store makes the annotations of the list agree with the values the store
  holds. The rewrite satisfies the gate wherever the original does, since `true` reads
  nothing (`blockInitEnvWF_of_goalsReplaced`, `cfgInitEnvWF_of_goalsReplaced`); the
  converse takes the original's gate in its entry relation (`EntryRelRev`, `EntryRelCFGRev`),
  since the original reads the variables of the goals the rewrite replaced.
* For a graph, the entry store types the graph's annotations (`CFGTyped`, in `EntryRelCFG`):
  there is a typing at the start of each block, with the store typed by the entry's, such
  that each annotation of a block agrees with its typing extended with the declarations before
  it, and the typing at the end of a block contains that of each target. A name may be declared at
  two types in two blocks. The graph theorems hold from entries whose store is typed so. The
  gate of graphs (`CFGInitEnvWF`), unlike that of statement lists (`BlockInitEnvWF`, whose
  `fvarTypesOk` gives the typing), has no typing field, so this is a hypothesis on the entry.
  A typing field in `CFGInitEnvWF` would let the gate supply it; that narrows every theorem
  about graphs that uses the gate, so it is a change of its own.
* `GoalsHaveValues`, `CFGGoalsHaveValues`, for validity and for carrying failures and
  satisfiability back: each occurrence of the assertion in question that a run reaches with
  its assumptions holding has a goal with a value. The phase may replace a goal with no value
  by `true`. This is about runs. For a structured body it follows from the program text at an
  entry that satisfies the gate, when the goal of each `assert` has a type under its own
  annotations (`GoalsTyped`, the judgment `TypeCheckWellTypes` asks of type-checked programs;
  `goalsHaveValues_of_typed`). For a graph it covers the assertions a call emits for its
  callee, and the gate of graphs does not say that the variables a goal reads are defined, so
  it does not follow from the typing of the goals alone.

No hypothesis says that functions have no preconditions: the semantics gives every function
application a value. The phase requires `noPrecondsFromFuncs` for the pipeline, not for these
theorems (see `Core.contextualRewritePhase`). -/

namespace Core.ContextualRewrite

open Lambda Imperative Imperative.BigStep Imperative.BigStep.GoalRewrite Imperative.Specification
  Imperative.Specification.Transform Core.Logic Strata.Logic Core.FoldAxioms

public section

/-! ## What the phase writes -/

/-- The datatype blocks `p` declares. -/
@[expose] def programBlocks (p : Program) : List (List (LDatatype Unit)) :=
  p.decls.filterMap fun | .type (.data block) _ => some block | _ => none

/-- The datatypes of `p` are those of its blocks. -/
private theorem programDatatypes_eq (p : Program) : programDatatypes p = (programBlocks p).flatten := by
  unfold programDatatypes programBlocks
  induction p.decls with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, List.filterMap_cons, ih]
    split <;> split <;> simp_all

/-- The facts the walk has after the declarations `pre`: those of their ground axioms. -/
@[expose] def declFacts (env : Env Theories) (pre : List Decl) : Facts :=
  pre.foldl (fun fs d => ((rewriteDecl env fs d).run {}).1.2) Facts.empty

/-- The variables the facts of the ground axioms say nothing about at the start of the body
    of `q`: its parameters and the variables its body declares. -/
@[expose] def procLocals (q : Procedure) : List CoreIdent :=
  q.header.inputs.keys ++ q.header.outputs.keys ++ bodyDeclaredVars q.body

/-- The facts the body of `q`, declared after `pre`, starts from: those of the ground axioms
    of `pre`, without those that mention a parameter of `q` or a variable its body declares. -/
@[expose] def procFacts (env : Env Theories) (pre : List Decl) (q : Procedure) : Facts :=
  (declFacts env pre).forget (procLocals q)

/-- The body the phase writes for the body `b` from the facts `fs`: an abstract body is kept
    as it is. -/
@[expose] def rewriteBody (env : Env Theories) (fs : Facts) :
    Imperative.Body Expression Command → Imperative.Body Expression Command
  | .structured ss o => .structured (walkStmts env fs ss) o
  | .cfg cfg o => .cfg (walkCFG env fs cfg) o
  | .abstract => .abstract

/-! ### The run of the phase -/

/-- Running `x` and then returning `k` of its result, from the counts `c`, gives `k` of the
    result of running `x` from `c`. -/
private theorem run_bind_pure_fst {α β : Type} (x : WalkM α) (k : α → β) (c : Counts) :
    ((x >>= fun a => pure (k a)).run c).1 = k (x.run c).1 := rfl

/-- The procedure `rewriteProc` writes, from any counts. -/
private theorem rewriteProc_run_fst (env : Env Theories) (fs : Facts) (q : Procedure)
    (c : Counts) :
    ((rewriteProc env fs q).run c).1 =
      { q with body := (rewriteBody env (fs.forget (procLocals q)) q.body) } := by
  rcases q with ⟨header, spec, body⟩
  cases body with
  | structured ss o =>
    simp only [rewriteProc, rewriteBody, walkStmts, procLocals, WalkM.run_bind]
    rw [envForExprs_run_fst, stepStmts_run_fst _ _ ss none false {}]
    rfl
  | cfg cfg o =>
    simp only [rewriteProc, rewriteBody, walkCFG, procLocals, WalkM.run_bind]
    rw [envForExprs_run_fst, rewriteCFG_run_fst _ _ cfg {}]
    rfl
  | abstract => rfl

/-- What `rewriteDecl` writes and the facts it gives do not depend on the counts it starts
    from. -/
private theorem rewriteDecl_run_fst (env : Env Theories) (fs : Facts) (d : Decl)
    (c c' : Counts) : ((rewriteDecl env fs d).run c).1 = ((rewriteDecl env fs d).run c').1 := by
  cases d with
  | proc q md =>
    have h1 := rewriteProc_run_fst env fs q c
    have h2 := rewriteProc_run_fst env fs q c'
    simp only [rewriteDecl]
    rw [run_bind_pure_fst, run_bind_pure_fst, h1, h2]
  | lemma l md =>
    have hcf := CFGDriver.replaceGoal_countFree env fs l.e c c'
    simp only [rewriteDecl]
    rw [run_bind_pure_fst, run_bind_pure_fst, hcf]
  | ax a md =>
    simp only [rewriteDecl]
    split
    · rfl
    · have := CFGDriver.assumeFact_countFree env fs a.e c c'
      rw [run_bind_pure_fst, run_bind_pure_fst, this]
  | _ => rfl

/-- The declarations the phase writes for `ds` from the facts `fs`: each declaration as
    `rewriteDecl` writes it, from the facts of the declarations before it. -/
private def walkDecls (env : Env Theories) : Facts → List Decl → List Decl
  | _, [] => []
  | fs, d :: ds => ((rewriteDecl env fs d).run {}).1.1 ::
      walkDecls env ((rewriteDecl env fs d).run {}).1.2 ds

/-- The fold of `rewriteProgram` builds the declarations of `walkDecls`, reversed onto the
    accumulator. -/
private theorem foldlM_walk (env : Env Theories)
    (f : List Decl × Facts → Decl → WalkM (List Decl × Facts))
    (hf : ∀ acc fs d c, ((f (acc, fs) d).run c).1 =
      (((rewriteDecl env fs d).run c).1.1 :: acc, ((rewriteDecl env fs d).run c).1.2)) :
    ∀ (ds acc : List Decl) (fs : Facts) (c : Counts),
      ((ds.foldlM f (acc, fs)).run c).1.1 = (walkDecls env fs ds).reverse ++ acc
  | [], acc, fs, c => rfl
  | d :: ds, acc, fs, c => by
    rw [List.foldlM_cons, WalkM.run_bind, hf, foldlM_walk env f hf ds,
      rewriteDecl_run_fst env fs d c {}]
    simp [walkDecls]

/-- The declarations of the program `rewriteProgram` writes are those of `walkDecls` from the
    empty facts. -/
private theorem rewriteProgram_decls (env : Env Theories) (p : Program) (c : Counts) :
    ((rewriteProgram env p).run c).1.decls = walkDecls env Facts.empty p.decls := by
  simp only [rewriteProgram]
  rw [run_bind_pure_fst, foldlM_walk env _ (fun _ _ _ _ => rfl)]
  simp

/-- `walkDecls` on a concatenation walks the second part from the facts of the first. -/
private theorem walkDecls_append (env : Env Theories) :
    ∀ (pre rest : List Decl) (fs : Facts),
      walkDecls env fs (pre ++ rest) =
        walkDecls env fs pre ++
          walkDecls env (pre.foldl (fun fs d => ((rewriteDecl env fs d).run {}).1.2) fs) rest
  | [], _, _ => rfl
  | d :: pre, rest, fs => by
    simp only [List.cons_append, walkDecls, List.foldl_cons]
    rw [walkDecls_append env pre rest]

/-- A successful run of the phase on `program` computes the program's function table `F`, and
    returns the program `rewriteProgram` writes with the environment of `F`. -/
private theorem contextualRewritePhase_run {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s')) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      out = ((rewriteProgram (Env.ofFactory F (programDatatypes program)) program).run {}).1 := by
  change (runContextualRewrite program).run s = _ at h
  simp only [runContextualRewrite, Env.ofProgram, ExceptT.run_bind] at h
  rcases hF : (Simplify.programFactory (withoutCopyMarks program)).run s with ⟨r, s1⟩
  simp only [bind, StateT.bind, hF] at h
  cases r with
  | error => cases h
  | ok F =>
    refine ⟨F, s1, rfl, ?_⟩
    simp only [pure] at h
    rcases hr : (rewriteProgram (Env.ofFactory F (programDatatypes program)) program).run {}
      with ⟨p', n⟩
    have hp : ExceptT.run (ExceptT.pure (m := StateM Transform.CoreTransformState)
        (ε := Transform.Err) (Env.ofFactory F (programDatatypes program))) s1 =
        (Except.ok (Env.ofFactory F (programDatatypes program)), s1) := rfl
    rw [hp] at h
    dsimp only at h
    rw [hr] at h
    have h1 := congrArg Prod.fst h
    change (Except.ok (n.proved != 0, p') : Except Transform.Err (Bool × Program)) =
      Except.ok (b, out) at h1
    cases h1
    rfl

/-- A successful run of the phase on `program` computes its function table `F`, and writes
    each declaration `d` of `program`, declared after `pre`, as `rewriteDecl` does from the
    facts of `pre`. -/
private theorem contextualRewritePhase_decl {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {d : Decl} (hd : d ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ d :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        ((rewriteDecl env (declFacts env pre) d).run {}).1.1 ∈ out.decls := by
  obtain ⟨F, s1, hF, rfl⟩ := contextualRewritePhase_run h
  obtain ⟨pre, post, hpp⟩ := List.append_of_mem hd
  refine ⟨F, s1, hF, pre, ⟨post, hpp⟩, ?_⟩
  rw [rewriteProgram_decls, hpp, walkDecls_append]
  simp only [walkDecls, List.mem_append, List.mem_cons]
  exact .inr (.inl rfl)

/-- **What a run of the phase writes.** A successful run on `program` computes the program's
    function table `F`, and replaces each procedure `q` of `program`, declared after the
    declarations `pre`, by `q` with the body the walk writes from the facts of `pre` in the
    environment `Env.ofFactory F (programDatatypes program)`. -/
theorem contextualRewritePhase_body {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression}
    (hq : Decl.proc q md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        Decl.proc { q with body := rewriteBody env (procFacts env pre q) q.body } md ∈
          out.decls := by
  obtain ⟨F, s1, hF, pre, hpre, hmem⟩ := contextualRewritePhase_decl h hq
  refine ⟨F, s1, hF, pre, hpre, ?_⟩
  simp only [rewriteDecl] at hmem
  rw [run_bind_pure_fst, rewriteProc_run_fst] at hmem
  exact hmem

/-- The declaration `d'` is `d`, or `d` with the body of a procedure or the goal of a lemma
    replaced: names, headers, contracts, metadata and every other declaration are kept. -/
inductive DeclRewritten : Decl → Decl → Prop where
  | same (d : Decl) : DeclRewritten d d
  | body (q : Procedure) (b : Procedure.Body) (md : Imperative.MetaData Expression) :
      DeclRewritten (.proc q md) (.proc { q with body := b } md)
  | goal (l : Lemma) (e : Expression.Expr) (md : Imperative.MetaData Expression) :
      DeclRewritten (.lemma l md) (.lemma { l with e := e } md)

/-- `rewriteDecl` keeps a declaration but for a procedure body or a lemma's goal. -/
private theorem rewriteDecl_rewritten (env : Env Theories) (fs : Facts) (d : Decl) :
    DeclRewritten d ((rewriteDecl env fs d).run {}).1.1 := by
  cases d with
  | proc q md =>
    simp only [rewriteDecl]
    rw [run_bind_pure_fst, rewriteProc_run_fst]
    exact .body ..
  | lemma l md =>
    simp only [rewriteDecl]
    rw [run_bind_pure_fst]
    exact .goal ..
  | ax a md =>
    simp only [rewriteDecl]
    split
    · exact .same _
    · rw [run_bind_pure_fst]
      exact .same _
  | _ => exact .same _

/-- `walkDecls` keeps the declarations, in order, but for procedure bodies and lemma goals. -/
private theorem walkDecls_rewritten (env : Env Theories) :
    ∀ (ds : List Decl) (fs : Facts), List.Rel₂ DeclRewritten ds (walkDecls env fs ds)
  | [], _ => .nil
  | d :: ds, fs => .cons (rewriteDecl_rewritten env fs d) (walkDecls_rewritten env ds _)

/-- **The phase keeps the program's declarations.** A successful run on `program` writes, in
    order, one declaration for each of `program`'s, the same but for the body of a procedure
    or the goal of a lemma. With `contextualRewritePhase_body` and
    `contextualRewritePhase_lemma`, which say what the new bodies and goals are, this says
    what the output is. -/
theorem contextualRewritePhase_decls {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s')) :
    List.Rel₂ DeclRewritten program.decls out.decls := by
  obtain ⟨F, s1, -, rfl⟩ := contextualRewritePhase_run h
  rw [rewriteProgram_decls]
  exact walkDecls_rewritten _ _ _

/-- `walkDecls` on declarations without lemmas and without control-flow graph bodies keeps each
    declaration but for the goals of some `assert`s of structured bodies, replaced by `true`. -/
private theorem walkDecls_bodyRel (env : Env Theories) : ∀ (ds : List Decl) (fs : Facts),
    (∀ l md, Decl.lemma l md ∉ ds) → (∀ q md, Decl.proc q md ∈ ds → ∀ g o, q.body ≠ .cfg g o) →
    List.Rel₂ (Decl.BodyRel StmtsGoalsReplaced) ds (walkDecls env fs ds)
  | [], _, _, _ => .nil
  | d :: ds, fs, hl, hc => by
    refine .cons ?_ (walkDecls_bodyRel env ds _ (fun l md h => hl l md (.tail _ h))
      fun q md h => hc q md (.tail _ h))
    cases d with
    | proc q md =>
      simp only [rewriteDecl]
      rw [run_bind_pure_fst, rewriteProc_run_fst]
      rcases q with ⟨header, spec, _ | ⟨g, o⟩ | _⟩
      · exact ⟨_, stepStmts_goalsReplaced .., rfl⟩
      · exact (hc _ md (.head _) g o rfl).elim
      · rfl
    | lemma l md => exact (hl l md (.head _)).elim
    | ax a md =>
      simp only [rewriteDecl]
      split <;> rfl
    | _ => rfl

/-- **The phase changes only goals of structured bodies**, on a program without lemmas and
    without control-flow graph bodies: a successful run writes, in order, one declaration for
    each of the program's, the same but for the goals of some `assert`s of the structured
    procedure bodies, replaced by `true`. -/
theorem contextualRewritePhase_bodyRel {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    (hl : ∀ l md, Decl.lemma l md ∉ program.decls)
    (hc : ∀ q md, Decl.proc q md ∈ program.decls → ∀ g o, q.body ≠ .cfg g o) :
    List.Rel₂ (Decl.BodyRel StmtsGoalsReplaced) program.decls out.decls := by
  obtain ⟨F, s1, -, rfl⟩ := contextualRewritePhase_run h
  rw [rewriteProgram_decls]
  exact walkDecls_bodyRel _ _ _ hl hc

/-! ## The hypotheses -/

/-- **The facts about the program's function table the phase rests on**: it keeps Core's
    Boolean connectives and integer operations, and its datatype functions are the ones
    generated for the program's datatypes. -/
structure FactoryFacts (F : Lambda.Factory CoreLParams) (p : Program) : Prop where
  builtinsKept : BuiltinsKept F
  datatypeFuncs : DatatypeFuncs F (programBlocks p)

/-- The model of a runtime factory whose function table is `F` is a model of `F`: a runtime
    factory carries a model consistent with its own table. -/
theorem modelOf_of_factory {F : Lambda.Factory CoreLParams} {M : Expression.Factory}
    (h : M.factory = F) : ModelOf F M := by
  subst h
  exact ⟨M.model.interpConsistent, M.model.constrConsistent, M.model.axiomsSatisfied⟩

/-- The ground axioms of `pre` are expressions the walk may assume: their operators are
    consistent with `F` and they are fully annotated. -/
@[expose] def AxiomsOk (F : Lambda.Factory CoreLParams) (pre : List Decl) : Prop :=
  ∀ a md, Decl.ax a md ∈ pre → a.e.hasBVar = false → WalkExprOk F a.e

/-- The annotations of the ground axioms of `pre` agree with the values of `σ`. -/
@[expose] def AxiomsAnnotated (σ : SemanticStore Expression) (pre : List Decl) : Prop :=
  ∀ a md, Decl.ax a md ∈ pre → a.e.hasBVar = false → AnnotationsAgree σ a.e

/-- **An entry where the phase is sound** for the body of `q`, declared after `pre` in a
    program whose function table is `F`: its model is a model of `F`, and the ground axioms of
    `pre` hold, with agreeing annotations, in a store that agrees with its store outside `q`'s
    parameters and the variables its body declares (`procLocals`). A verifier's entry is one
    (`entryOK_of_verifierEntry`). -/
@[expose] def EntryOK (F : Lambda.Factory CoreLParams) (pre : List Decl) (q : Procedure)
    (ρ : Imperative.Env Expression) : Prop :=
  ModelOf F ρ.factory ∧
    ∃ σ₀, AxiomsHold ρ.factory pre σ₀ ∧ AxiomsAnnotated σ₀ pre ∧
      ∀ x, x ∉ procLocals q → σ₀ x = ρ.store x

/-- The entry relation of the trace statements: equal environments where the phase is sound. -/
@[expose] def EntryRel (F : Lambda.Factory CoreLParams) (pre : List Decl) (q : Procedure)
    (ρ ρ' : Imperative.Env Expression) : Prop :=
  ρ = ρ' ∧ EntryOK F pre q ρ

/-- The entry relation of the converse for a statement list `ss`: the entry relation, with the
    input's gate, which types the store the original's goals are evaluated in. -/
@[expose] def EntryRelRev (F : Lambda.Factory CoreLParams) (pre : List Decl) (q : Procedure)
    (params : InitEnvWFParams) (ss : Statements)
    (ρ ρ' : Imperative.Env Expression) : Prop :=
  EntryRel F pre q ρ ρ' ∧ BlockInitEnvWF params ss ρ

/-- The entry relation for a graph `cfg`: the entry relation, at an entry whose store types the
    graph's annotations (`CFGTyped`). The gate of graphs has no typing field, unlike that of
    statement lists, so the typing is part of the entry relation. -/
@[expose] def EntryRelCFG (F : Lambda.Factory CoreLParams) (pre : List Decl) (q : Procedure)
    (cfg : DetCFG) (ρ ρ' : Imperative.Env Expression) : Prop :=
  EntryRel F pre q ρ ρ' ∧ CFGTyped ρ.factory ρ.store cfg

/-- The entry relation of the converse for a graph `cfg`: the entry relation for graphs, with
    the input's gate. The input reads the variables of the goals the rewrite replaced, which
    the gate of the rewrite says nothing about. -/
@[expose] def EntryRelCFGRev (F : Lambda.Factory CoreLParams) (pre : List Decl)
    (q : Procedure) (params : InitEnvWFParams) (cfg : DetCFG)
    (ρ ρ' : Imperative.Env Expression) : Prop :=
  EntryRelCFG F pre q cfg ρ ρ' ∧ CFGInitEnvWF params cfg ρ

/-- **A statement list the theorems cover**, for the function table `F`: the expressions the
    walk reads are well formed for `F`, and the list makes no call. The phase requires
    `noCalls`, which gives the second part in the pipeline. The walk handles calls, but the
    phase rewrites the callees' bodies too, so a theorem about lists with calls would read the
    runs of the two under procedure tables that relate each callee to its rewrite. -/
structure StructuredOk (F : Lambda.Factory CoreLParams) (ss : Statements) : Prop where
  /-- The expressions the walk reads are well formed for `F`. -/
  exprsOk : StmtsExprsOk (WalkExprOk F) ss
  /-- The list makes no call. -/
  noCalls : Statements.noCalls ss = true

/-- The expressions of the graph `cfg` that the driver reads are well formed for `F`. -/
@[expose] def CFGOk (F : Lambda.Factory CoreLParams) (cfg : DetCFG) : Prop :=
  CFGExprsOk (WalkExprOk F) cfg

/-- Every occurrence of the assertion `aid` that a run of the statement list `ss` from `ρ`
    reaches with the assumptions before it holding has a goal with a value. This is
    `GoalRewrite.GoalsDefined` over Core's semantics, for one assertion and where the
    assumptions before it hold; `GoalsDefined` asks it of every assertion and cover that a
    big-step reach ends with. It follows from the gate when the list makes no call and its
    goals are typed (`goalsHaveValues_of_typed`). -/
@[expose] def GoalsHaveValues (π : String → Option Procedure) (ss : Statements)
    (ρ : Imperative.Env Expression) (aid : AssertId Expression) : Prop :=
  ∀ cfg tr, CoreStepStarE π (.stmts ss ρ) tr cfg → AssertHasValues aid tr

/-- Every occurrence of the assertion `aid` that a run of the graph `cfg` from `ρ` reaches
    with the assumptions before it holding has a goal with a value. -/
@[expose] def CFGGoalsHaveValues (π : String → Option Procedure) (cfg : DetCFG)
    (ρ : Imperative.Env Expression) (aid : AssertId Expression) : Prop :=
  ∀ c tr, StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr c →
    AssertHasValues aid tr

/-- The entry relation that carries validity back, for the statement list `ss`: the entry
    relation, at an entry from which every assertion a run of `ss` reaches has a value. -/
@[expose] def EntryRelValued (F : Lambda.Factory CoreLParams) (pre : List Decl)
    (q : Procedure) (π : String → Option Procedure) (ss : Statements)
    (ρ ρ' : Imperative.Env Expression) : Prop :=
  EntryRel F pre q ρ ρ' ∧ ∀ aid, GoalsHaveValues π ss ρ aid

/-- The entry relation that carries validity back, for the graph `cfg`: the entry relation for
    graphs, at an entry from which every assertion a run of `cfg` reaches has a value. -/
@[expose] def EntryRelCFGValued (F : Lambda.Factory CoreLParams) (pre : List Decl)
    (q : Procedure) (π : String → Option Procedure) (cfg : DetCFG)
    (ρ ρ' : Imperative.Env Expression) : Prop :=
  EntryRelCFG F pre q cfg ρ ρ' ∧ ∀ aid, CFGGoalsHaveValues π cfg ρ aid

/-! ## The facts a body starts from -/

/-- The environment of the phase is sound in a model of `F`. -/
private theorem env_sound {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {M : Expression.Factory} (hM : ModelOf F M) :
    (Env.ofFactory F (programDatatypes program)).Sound M.model.tcInterp M.model.opInterp := by
  rw [programDatatypes_eq]
  exact Env.ofFactory_sound hM hF.builtinsKept hF.datatypeFuncs

/-- The facts after the declarations `ds`, from facts that hold in `σ`, hold there when the
    ground axioms of `ds` hold there with agreeing annotations; and they are well formed. -/
private theorem foldl_rewriteDecl_holds {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression} :
    ∀ (ds : List Decl) (fs : Facts), fs.Holds M σ → fs.WF env.functions →
      AxiomsOk env.functions ds → AxiomsHold M ds σ → AxiomsAnnotated σ ds →
      (ds.foldl (fun fs d => ((rewriteDecl env fs d).run {}).1.2) fs).Holds M σ ∧
        (ds.foldl (fun fs d => ((rewriteDecl env fs d).run {}).1.2) fs).WF env.functions
  | [], _, hfs, hwf, _, _, _ => ⟨hfs, hwf⟩
  | d :: ds, fs, hfs, hwf, hok, hah, hag => by
    simp only [List.foldl_cons]
    have tail := fun {a md} (h : Decl.ax a md ∈ ds) => List.mem_cons_of_mem d h
    refine foldl_rewriteDecl_holds hE ds _ ?_ ?_ (fun a md h => hok a md (tail h))
      (fun a md h => hah a md (tail h)) (fun a md h => hag a md (tail h))
    all_goals
    cases d with
    | ax a md =>
      simp only [rewriteDecl]
      split
      · first | exact hfs | exact hwf
      · rename_i hb
        have hb' : a.e.hasBVar = false := by simpa using hb
        have hv := hah a md (List.mem_cons_self ..) hb'
        have hd : fs.isDead = false := hfs.live
        have hassume := Facts.assume_sound hE hfs hwf
          (termOk_of_eval (hok a md (List.mem_cons_self ..) hb')
            (hag a md (List.mem_cons_self ..) hb') hv) hv
        simp only [assumeFact, hd]
        first | exact hassume.1 | exact hassume.2
    | _ => first | exact hfs | exact hwf

/-- **The facts of the ground axioms of `pre` hold** in a model of `F`, in every store where
    those axioms hold with agreeing annotations. -/
private theorem declFacts_holds {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre)
    {M : Expression.Factory} (hM : ModelOf F M) {σ : SemanticStore Expression}
    (hah : AxiomsHold M pre σ) (hag : AxiomsAnnotated σ pre) :
    let env := Env.ofFactory F (programDatatypes program)
    (declFacts env pre).Holds M σ ∧ (declFacts env pre).WF env.functions :=
  foldl_rewriteDecl_holds (env_sound hF hM) pre _ (Facts.holds_empty M σ)
    (Facts.wf_empty _) hax hah hag

/-- **The facts a body starts from hold at an entry where the phase is sound**, and are well
    formed: the facts of the ground axioms of `pre` hold in the store where the axioms hold,
    and those left after forgetting `q`'s parameters and the variables its body declares in
    the entry store, which agrees with it elsewhere. -/
private theorem procFacts_holds {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) {q : Procedure}
    {ρ : Imperative.Env Expression} (hE : EntryOK F pre q ρ) :
    let env := Env.ofFactory F (programDatatypes program)
    (procFacts env pre q).Holds ρ.factory ρ.store ∧ (procFacts env pre q).WF env.functions := by
  obtain ⟨hM, σ₀, hah, hag, hσ⟩ := hE
  obtain ⟨hh, hw⟩ := declFacts_holds hF hax hM hah hag
  exact ⟨Facts.forget_sound hh _ fun x hx => (hσ x hx).symm, Facts.forget_wf hw _⟩

/-- **At an entry where the phase is sound, its environment is sound** in the entry's model. -/
private theorem env_sound_of_entry {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} {q : Procedure}
    {ρ : Imperative.Env Expression} (hE : EntryOK F pre q ρ) :
    (Env.ofFactory F (programDatatypes program)).Sound ρ.factory.model.tcInterp
      ρ.factory.model.opInterp :=
  env_sound hF hE.1

/-! ## Trace over-approximation -/

/-- **The rewrite of a statement list over-approximates its traces.** For a procedure `q`
    declared after `pre` in `program`, whose function table `F` has the facts the phase rests
    on and whose ground axioms the walk may assume, the statement lists whose expressions are
    well formed have, from every entry where the phase is sound and that satisfies the gate
    `BlockInitEnvWF`, each finite trace, each run to the end and each run to an exit matched by
    one of the rewrite, ending the same way in the same environment, with traces corresponding
    up to the first assumption that fails; and the rewrite satisfies the gate there too. -/
theorem rewriteStructured_overapproximates (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure) :
    let env := Env.ofFactory F (programDatatypes program)
    OverapproximatesTracesUptoWhen (UpToFailedAssume EvRel) (EntryRel F pre q) (· = ·)
      (EventLang.coreBlock π) (EventLang.coreBlock π)
      (fun ss => some (walkStmts env (procFacts env pre q) ss)) (StructuredOk F) params
      params := by
  intro env ss out hT hss ρ₀ _ ⟨rfl, hE⟩ hwf
  obtain rfl := Option.some.inj hT
  obtain ⟨hfs, hwf'⟩ := procFacts_holds hF hax hE
  have hc := stepStmts_correspond (env_sound_of_entry hF hE) π rfl hwf.bool hfs hwf' hss.noCalls
    hss.exprsOk hwf.fvarTypesOk
  refine ⟨hc.fwd, fun ρ' tr h => ?_, fun l ρ' tr h => ?_,
    blockInitEnvWF_of_goalsReplaced (stepStmts_goalsReplaced _ _ ss none false {}) hwf⟩
  · obtain ⟨tr', h', hu⟩ := hc.fwdTerminal ρ' tr h
    exact ⟨ρ', tr', h', rfl, hu⟩
  · obtain ⟨tr', h', hu⟩ := hc.fwdExiting l ρ' tr h
    exact ⟨ρ', tr', h', rfl, hu⟩

/-- **The rewrite of a statement list adds no traces**, up to the first assumption that fails:
    from every entry where the phase is sound and that satisfies the gate of the original `ss`,
    each finite trace, each run to the end and each run to an exit of the rewrite is matched by
    one of `ss`. -/
theorem rewriteStructured_overapproximates_rev (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure)
    {ss : Statements} (hss : StructuredOk F ss) :
    let env := Env.ofFactory F (programDatatypes program)
    OverapproximatesTracesUptoWhen (UpToFailedAssume (fun e' e => EvRel e e'))
      (EntryRelRev F pre q params ss) (· = ·)
      (EventLang.coreBlock π) (EventLang.coreBlock π) (fun _ => some ss)
      (· = walkStmts env (procFacts env pre q) ss) params params := by
  intro env out ss' hT hpre ρ₀ _ ⟨⟨rfl, hE⟩, hwf⟩ _
  obtain rfl := Option.some.inj hT
  subst hpre
  obtain ⟨hfs, hwf'⟩ := procFacts_holds hF hax hE
  have hc := stepStmts_correspond (env_sound_of_entry hF hE) π rfl hwf.bool hfs hwf' hss.noCalls
    hss.exprsOk hwf.fvarTypesOk
  refine ⟨hc.bwd, fun ρ' tr h => ?_, fun l ρ' tr h => ?_, hwf⟩
  · obtain ⟨tr', h', hu⟩ := hc.bwdTerminal ρ' tr h
    exact ⟨ρ', tr', h', rfl, hu⟩
  · obtain ⟨tr', h', hu⟩ := hc.bwdExiting l ρ' tr h
    exact ⟨ρ', tr', h', rfl, hu⟩

/-- **The rewrite of a control-flow graph over-approximates its traces**, from every entry where
    the phase is sound, whose store types the graph's annotations, and that satisfies the gate
    `CFGInitEnvWF`; and the rewrite satisfies the gate there too. -/
theorem rewriteCFG_overapproximates (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure)
    (cfg : DetCFG) (hcfg : CFGOk F cfg) :
    let env := Env.ofFactory F (programDatatypes program)
    OverapproximatesTracesUptoWhen (UpToFailedAssume EvRel) (EntryRelCFG F pre q cfg)
      (· = ·) (EventLang.coreCFG π) (EventLang.coreCFG π)
      (fun g => some (walkCFG env (procFacts env pre q) g)) (· = cfg) params params := by
  intro env g out hT hpre ρ₀ _ ⟨⟨rfl, hE⟩, hty⟩ hwf
  obtain rfl := Option.some.inj hT
  subst hpre
  obtain ⟨hfs, hwf'⟩ := procFacts_holds hF hax hE
  have hc := rewriteCFG_correspond (env_sound_of_entry hF hE) π rfl hfs hwf' hcfg hty
  refine ⟨hc.fwd, fun ρ' tr h => ?_, fun l ρ' tr h => ?_,
    cfgInitEnvWF_of_goalsReplaced (rewriteCFG_goalsReplaced _ _ g {}) hwf⟩ <;>
  · obtain ⟨tr', h', hu⟩ := hc.fwdTerminal ρ' tr h
    exact ⟨ρ', tr', h', rfl, hu⟩

/-- **The rewrite of a control-flow graph adds no traces**, up to the first assumption that
    fails: from every entry where the phase is sound, whose store types the graph's
    annotations, and that satisfies the gate of the original `cfg`. -/
theorem rewriteCFG_overapproximates_rev (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure)
    (cfg : DetCFG) (hcfg : CFGOk F cfg) :
    let env := Env.ofFactory F (programDatatypes program)
    OverapproximatesTracesUptoWhen (UpToFailedAssume (fun e' e => EvRel e e'))
      (EntryRelCFGRev F pre q params cfg) (· = ·) (EventLang.coreCFG π)
      (EventLang.coreCFG π) (fun _ => some cfg) (· = walkCFG env (procFacts env pre q) cfg)
      params params := by
  intro env out g hT hpre ρ₀ _ ⟨⟨⟨rfl, hE⟩, hty⟩, hwf⟩ _
  obtain rfl := Option.some.inj hT
  subst hpre
  obtain ⟨hfs, hwf'⟩ := procFacts_holds hF hax hE
  have hc := rewriteCFG_correspond (env_sound_of_entry hF hE) π rfl hfs hwf' hcfg hty
  refine ⟨hc.bwd, fun ρ' tr h => ?_, fun l ρ' tr h => ?_, hwf⟩ <;>
  · obtain ⟨tr', h', hu⟩ := hc.bwdTerminal ρ' tr h
    exact ⟨ρ', tr', h', rfl, hu⟩

/-- **The phase over-approximates the traces of each procedure body, and conversely.** Let a run
    of `contextualRewritePhase` on `program` succeed with `out`, and `q` be a procedure of
    `program`. The run computes the program's function table `F`; `q` is declared after some
    declarations `pre`; and `out` has `q` with the body the walk writes. When `F` has the facts
    the phase rests on and the walk may assume the ground axioms of `pre`, the rewritten body
    over-approximates the traces of `q`'s body and conversely, from every entry where the phase
    is sound (for a graph, whose store also types its annotations), for a structured body whose
    expressions are well formed and for a graph whose expressions are well formed; the converse
    from entries that also satisfy the original's gate. -/
theorem contextualRewritePhase_overapproximates {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression}
    (hq : Decl.proc q md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        let fs := procFacts env pre q
        Decl.proc { q with body := rewriteBody env fs q.body } md ∈ out.decls ∧
        (FactoryFacts F program → AxiomsOk F pre →
          ∀ (π : String → Option Procedure) (params : InitEnvWFParams),
          (∀ ss o, q.body = .structured ss o → StructuredOk F ss →
            OverapproximatesTracesUptoWhen (UpToFailedAssume EvRel) (EntryRel F pre q)
              (· = ·) (EventLang.coreBlock π) (EventLang.coreBlock π)
              (fun ss => some (walkStmts env fs ss)) (StructuredOk F) params params ∧
            OverapproximatesTracesUptoWhen (UpToFailedAssume (fun e' e => EvRel e e'))
              (EntryRelRev F pre q params ss) (· = ·)
              (EventLang.coreBlock π) (EventLang.coreBlock π) (fun _ => some ss)
              (· = walkStmts env fs ss) params params) ∧
          (∀ cfg o, q.body = .cfg cfg o → CFGOk F cfg →
            OverapproximatesTracesUptoWhen (UpToFailedAssume EvRel)
              (EntryRelCFG F pre q cfg) (· = ·) (EventLang.coreCFG π)
              (EventLang.coreCFG π) (fun g => some (walkCFG env fs g)) (· = cfg) params params ∧
            OverapproximatesTracesUptoWhen (UpToFailedAssume (fun e' e => EvRel e e'))
              (EntryRelCFGRev F pre q params cfg) (· = ·) (EventLang.coreCFG π)
              (EventLang.coreCFG π) (fun _ => some cfg) (· = walkCFG env fs cfg) params
              params)) := by
  obtain ⟨F, s1, hF, pre, hpre, hmem⟩ := contextualRewritePhase_body h hq
  refine ⟨F, s1, hF, pre, hpre, ?_⟩
  intro env fs
  exact ⟨hmem, fun hFF hax π params =>
    ⟨fun ss _ _ hss => ⟨rewriteStructured_overapproximates π params hFF hax q,
        rewriteStructured_overapproximates_rev π params hFF hax q hss⟩,
      fun cfg _ _ hcfg => ⟨rewriteCFG_overapproximates π params hFF hax q cfg hcfg,
        rewriteCFG_overapproximates_rev π params hFF hax q cfg hcfg⟩⟩⟩

/-! ## Assertion validity -/

/-- Core's event language for statement lists whose entries satisfy `W` as well as the gate
    `BlockInitEnvWF`. Its runs are those of `EventLang.coreBlock`. -/
@[expose] def coreBlockWhen (π : String → Option Procedure)
    (W : Statements → Imperative.Env Expression → Prop) :
    Strata.Logic.EventLang Expression (Event Expression) :=
  { EventLang.coreBlock π with
    initEnvWF := fun params ss ρ => BlockInitEnvWF params ss ρ ∧ W ss ρ }

/-- Core's event language for control-flow graphs whose entries satisfy `W` as well as the
    gate `CFGInitEnvWF`. Its runs are those of `EventLang.coreCFG`. -/
@[expose] def coreCFGWhen (π : String → Option Procedure)
    (W : DetCFG → Imperative.Env Expression → Prop) :
    Strata.Logic.EventLang Expression (Event Expression) :=
  { EventLang.coreCFG π with
    initEnvWF := fun params g ρ => CFGInitEnvWF params g ρ ∧ W g ρ }

/-- **The phase keeps assertions valid.** Under the hypotheses of
    `contextualRewritePhase_overapproximates`, and for any predicate `Pre` on entries, the
    phase preserves assertion validity (`AssertValidityPreservedWhen`) from the rewritten
    body back to `q`'s body: an assertion valid on every trace of the rewritten body from
    every entry that satisfies its gate and `Pre` is valid on every trace of `q`'s body from
    every entry that satisfies the original's gate and `Pre`, where the phase is sound, and
    from which the original's goals have values (for a graph, whose store also types the
    graph's annotations).

    `Pre` restricts the entries to those the verifier considers, such as those whose model
    satisfies the program's axioms and whose store satisfies the preconditions: the rewritten
    body need not be valid elsewhere. The goals need values because the phase may replace a
    goal that has none by `true`: the engine proves a goal only where any value it has is
    `true`. The theorem is a corollary of the trace over-approximations
    (`rewriteStructured_overapproximates`, `rewriteCFG_overapproximates`). -/
theorem contextualRewritePhase_assertValid {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression}
    (hq : Decl.proc q md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        let fs := procFacts env pre q
        Decl.proc { q with body := rewriteBody env fs q.body } md ∈ out.decls ∧
        (FactoryFacts F program → AxiomsOk F pre →
          ∀ (π : String → Option Procedure) (params : InitEnvWFParams)
            (Pre : Imperative.Env Expression → Prop),
          (∀ ss o, q.body = .structured ss o →
            AssertValidityPreservedWhen evalInterp
              (coreBlockWhen π fun ss ρ =>
                Pre ρ ∧ EntryOK F pre q ρ ∧ ∀ aid, GoalsHaveValues π ss ρ aid)
              (coreBlockWhen π fun _ ρ => Pre ρ)
              (fun (s : Statements) => if s = ss then some (walkStmts env fs ss) else none)
              (StructuredOk F) params params) ∧
          (∀ cfg o, q.body = .cfg cfg o →
            AssertValidityPreservedWhen evalInterp
              (coreCFGWhen π fun g ρ => Pre ρ ∧ EntryOK F pre q ρ ∧
                CFGTyped ρ.factory ρ.store g ∧ ∀ aid, CFGGoalsHaveValues π g ρ aid)
              (coreCFGWhen π fun _ ρ => Pre ρ)
              (fun (g : DetCFG) => if g = cfg then some (walkCFG env fs cfg) else none)
              (CFGOk F) params params)) := by
  obtain ⟨F, s1, hF, pre, hpre, hmem⟩ := contextualRewritePhase_body h hq
  refine ⟨F, s1, hF, pre, hpre, ?_⟩
  intro env fs
  refine ⟨hmem, fun hFF hax π params Pre => ⟨fun ss _ _ => ?_, fun cfg _ _ => ?_⟩⟩
  · refine assertValidityPreservedWhen_single evalInterp fun hss aid hvalid => ?_
    intro ρ c tr ⟨hwf, hP, hE, hgv⟩ htr
    obtain ⟨hfwd, -, -, hwf'⟩ :=
      rewriteStructured_overapproximates π params hFF hax q ss _ rfl hss ρ ρ ⟨rfl, hE⟩ hwf
    obtain ⟨c', tr', htr', hu⟩ := hfwd c tr htr
    exact upToFailedAssume_assertionValid hu (hgv aid c tr htr)
      (hvalid ρ c' tr' ⟨hwf', hP⟩ htr')
  · refine assertValidityPreservedWhen_single evalInterp fun hcfg aid hvalid => ?_
    intro ρ c tr ⟨hwf, hP, hE, hty, hgv⟩ htr
    obtain ⟨hfwd, -, -, hwf'⟩ :=
      rewriteCFG_overapproximates π params hFF hax q cfg hcfg cfg _ rfl rfl ρ ρ
        ⟨⟨rfl, hE⟩, hty⟩ hwf
    obtain ⟨c', tr', htr', hu⟩ := hfwd c tr htr
    exact upToFailedAssume_assertionValid hu (hgv aid c tr htr)
      (hvalid ρ c' tr' ⟨hwf', hP⟩ htr')

/-! ## Composing with a verifier -/

/-- **The rewrite of a statement list over-approximates its traces by a relation that carries
    validity back** (`UpToFailedAssumeValued EvRel`), from every entry where the phase is
    sound, from which the assertions of `ss` have values, and that satisfies the gate. -/
theorem rewriteStructured_overapproximates_valued (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure)
    (ss : Statements) :
    let env := Env.ofFactory F (programDatatypes program)
    OverapproximatesTracesUptoWhen (UpToFailedAssumeValued EvRel)
      (EntryRelValued F pre q π ss) (· = ·)
      (EventLang.coreBlock π) (EventLang.coreBlock π)
      (fun ss => some (walkStmts env (procFacts env pre q) ss))
      (fun s => s = ss ∧ StructuredOk F s) params params := by
  intro env s out hT ⟨rfl, hss⟩ ρ₀ ρ₀' ⟨hrel, hgv⟩ hwf
  obtain ⟨hfwd, hterm, hexit, hwf'⟩ :=
    rewriteStructured_overapproximates π params hF hax q s out hT hss ρ₀ ρ₀' hrel hwf
  obtain rfl := hrel.1
  refine ⟨fun c tr h => ?_, fun ρ' tr h => ?_, fun l ρ' tr h => ?_, hwf'⟩
  · obtain ⟨c', tr', h', hu⟩ := hfwd c tr h
    exact ⟨c', tr', h', hu, fun aid => hgv aid c tr h⟩
  · obtain ⟨ρ'', tr', h', hρ, hu⟩ := hterm ρ' tr h
    exact ⟨ρ'', tr', h', hρ, hu, fun aid => hgv aid _ tr h⟩
  · obtain ⟨ρ'', tr', h', hρ, hu⟩ := hexit l ρ' tr h
    exact ⟨ρ'', tr', h', hρ, hu, fun aid => hgv aid _ tr h⟩

/-- **The rewrite of a control-flow graph over-approximates its traces by a relation that
    carries validity back**, from every entry where the phase is sound, whose store types the
    graph's annotations, from which the assertions of `cfg` have values, and that satisfies
    the gate. -/
theorem rewriteCFG_overapproximates_valued (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure)
    (cfg : DetCFG) (hcfg : CFGOk F cfg) :
    let env := Env.ofFactory F (programDatatypes program)
    OverapproximatesTracesUptoWhen (UpToFailedAssumeValued EvRel)
      (EntryRelCFGValued F pre q π cfg) (· = ·) (EventLang.coreCFG π)
      (EventLang.coreCFG π) (fun g => some (walkCFG env (procFacts env pre q) g)) (· = cfg)
      params params := by
  intro env g out hT hg ρ₀ ρ₀' ⟨hrel, hgv⟩ hwf
  obtain ⟨hfwd, hterm, hexit, hwf'⟩ :=
    rewriteCFG_overapproximates π params hF hax q cfg hcfg g out hT hg ρ₀ ρ₀' hrel hwf
  subst hg
  obtain rfl := hrel.1.1
  refine ⟨fun c tr h => ?_, fun ρ' tr h => ?_, fun l ρ' tr h => ?_, hwf'⟩
  · obtain ⟨c', tr', h', hu⟩ := hfwd c tr h
    exact ⟨c', tr', h', hu, fun aid => hgv aid c tr h⟩
  · obtain ⟨ρ'', tr', h', hρ, hu⟩ := hterm ρ' tr h
    exact ⟨ρ'', tr', h', hρ, hu, fun aid => hgv aid _ tr h⟩
  · obtain ⟨ρ'', tr', h', hρ, hu⟩ := hexit l ρ' tr h
    exact ⟨ρ'', tr', h', hρ, hu, fun aid => hgv aid _ tr h⟩

/-- **A verifier run after the rewrite of a statement list is sound for the list**: if
    `analyze` passes only statement lists whose traces have every assertion valid from the
    gated entries, then passing the rewrite of `ss` makes every assertion of `ss` valid on its
    traces from every gated entry where the phase is sound and from which the assertions of
    `ss` have values. -/
private theorem rewriteStructured_validOnTracesVerifier (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure)
    (ss : Statements) {analyze : Statements → Bool}
    (hsound : Analysis.ValidOnTracesVerifier (EventLang.coreBlock π) evalInterp
      (BlockInitEnvWF params) analyze) :
    let env := Env.ofFactory F (programDatatypes program)
    Analysis.ValidOnTracesVerifier (EventLang.coreBlock π) evalInterp
      (fun s ρ => (s = ss ∧ StructuredOk F s) ∧ BlockInitEnvWF params s ρ ∧
        ∃ ρ', EntryRelValued F pre q π ss ρ ρ')
      (Analysis.thenVerify (L₁ := EventLang.coreBlock π) (L₂ := EventLang.coreBlock π)
        (fun ss => some (walkStmts env (procFacts env pre q) ss)) analyze) :=
  Analysis.ValidOnTracesVerifier.of_overapproximatesTracesUptoWhen
    (fun _ _ h hv => upToFailedAssumeValued_assertionsValid h hv)
    (rewriteStructured_overapproximates_valued π params hF hax q ss) hsound

/-- **A verifier run after the rewrite of a control-flow graph is sound for the graph**, from
    every gated entry where the phase is sound, whose store types the graph's annotations, and
    from which the assertions of `cfg` have values. -/
private theorem rewriteCFG_validOnTracesVerifier (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure)
    (cfg : DetCFG) (hcfg : CFGOk F cfg) {analyze : DetCFG → Bool}
    (hsound : Analysis.ValidOnTracesVerifier (EventLang.coreCFG π) evalInterp
      (CFGInitEnvWF params) analyze) :
    let env := Env.ofFactory F (programDatatypes program)
    Analysis.ValidOnTracesVerifier (EventLang.coreCFG π) evalInterp
      (fun g ρ => g = cfg ∧ CFGInitEnvWF params g ρ ∧
        ∃ ρ', EntryRelCFGValued F pre q π cfg ρ ρ')
      (Analysis.thenVerify (L₁ := EventLang.coreCFG π) (L₂ := EventLang.coreCFG π)
        (fun g => some (walkCFG env (procFacts env pre q) g)) analyze) :=
  Analysis.ValidOnTracesVerifier.of_overapproximatesTracesUptoWhen
    (fun _ _ h hv => upToFailedAssumeValued_assertionsValid h hv)
    (rewriteCFG_overapproximates_valued π params hF hax q cfg hcfg) hsound

/-- **A verifier run after the phase is sound for each procedure body.** Let a run of
    `contextualRewritePhase` on `program` succeed with `out`, and `q` be a procedure of
    `program`, declared after `pre`, whose body `out` replaces by the one the walk writes, as
    in `contextualRewritePhase_overapproximates`. When `F` has the facts the phase rests on and
    the walk may assume the ground axioms of `pre`, a verifier sound on the gated entries that
    passes the rewritten body makes every assertion of `q`'s body valid on its traces, from
    every gated entry where the phase is sound and from which the body's assertions have
    values (for a graph, whose store also types its annotations). -/
theorem contextualRewritePhase_validOnTracesVerifier {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression}
    (hq : Decl.proc q md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        let fs := procFacts env pre q
        Decl.proc { q with body := rewriteBody env fs q.body } md ∈ out.decls ∧
        (FactoryFacts F program → AxiomsOk F pre →
          ∀ (π : String → Option Procedure) (params : InitEnvWFParams),
          (∀ ss o, q.body = .structured ss o → StructuredOk F ss →
            ∀ analyze : Statements → Bool,
            Analysis.ValidOnTracesVerifier (EventLang.coreBlock π) evalInterp
              (BlockInitEnvWF params) analyze →
            analyze (walkStmts env fs ss) = true →
            AllAssertsValidOnTracesWhen (EventLang.coreBlock π) evalInterp
              (fun ρ => BlockInitEnvWF params ss ρ ∧ EntryOK F pre q ρ ∧
                ∀ aid, GoalsHaveValues π ss ρ aid) ss) ∧
          (∀ cfg o, q.body = .cfg cfg o → CFGOk F cfg →
            ∀ analyze : DetCFG → Bool,
            Analysis.ValidOnTracesVerifier (EventLang.coreCFG π) evalInterp
              (CFGInitEnvWF params) analyze →
            analyze (walkCFG env fs cfg) = true →
            AllAssertsValidOnTracesWhen (EventLang.coreCFG π) evalInterp
              (fun ρ => CFGInitEnvWF params cfg ρ ∧ EntryOK F pre q ρ ∧
                CFGTyped ρ.factory ρ.store cfg ∧ ∀ aid, CFGGoalsHaveValues π cfg ρ aid) cfg)) := by
  obtain ⟨F, s1, hF, pre, hpre, hmem⟩ := contextualRewritePhase_body h hq
  refine ⟨F, s1, hF, pre, hpre, ?_⟩
  intro env fs
  refine ⟨hmem, fun hFF hax π params => ⟨fun ss _ _ hss analyze hsound hpass => ?_,
    fun cfg _ _ hcfg analyze hsound hpass => ?_⟩⟩
  · intro ρ c tr ⟨hwf, hE, hgv⟩ htr
    exact rewriteStructured_validOnTracesVerifier π params hFF hax q ss hsound ss hpass ρ c tr
      ⟨⟨rfl, hss⟩, hwf, ρ, ⟨rfl, hE⟩, hgv⟩ htr
  · intro ρ c tr ⟨hwf, hE, hty, hgv⟩ htr
    exact rewriteCFG_validOnTracesVerifier π params hFF hax q cfg hcfg hsound cfg hpass ρ c tr
      ⟨rfl, hwf, ρ, ⟨⟨rfl, hE⟩, hty⟩, hgv⟩ htr

/-! ## Hoare triples -/

/-- On conditions captured under runtime factories over `F₀`, the assumptions of a trace hold
    under `DenoteBasedInterp F₀`, in any world, exactly when they evaluate to `true`. -/
private theorem assumptionsHold_denote_iff {F₀ : Lambda.Factory CoreLParams}
    {t : List (Event Expression)} (ht : ∀ ev ∈ t, ev.condition.factory.factory = F₀)
    (w : (DenoteBasedInterp F₀).World) :
    Trace.AssumptionsHold Expression (DenoteBasedInterp F₀) w t ↔ AssumeOk t :=
  ⟨fun h c hc => (evalInterp_holds_iff_denoteBasedInterp w c (ht (.assume c) hc)).2 (h c hc),
    fun h c hc => (evalInterp_holds_iff_denoteBasedInterp w c (ht (.assume c) hc)).1 (h c hc)⟩

/-- Traces that correspond by `EvRel` up to a failed assumption, the first with its
    assumptions holding, correspond event for event, so the second's assumptions hold too. -/
private theorem assumeOk_of_upTo {t t' : List (Event Expression)}
    (hu : UpToFailedAssume EvRel t t') (hA : AssumeOk t) : AssumeOk t' := by
  have hr := hu (t.length + t'.length) (by rwa [List.take_of_length_le (by omega)])
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hr
  have key : ∀ {a b : List (Event Expression)}, List.Rel₂ EvRel a b → AssumeOk a →
      AssumeOk b := by
    intro a b hr
    induction hr with
    | nil => intro _ c hc; cases hc
    | @cons x y xs ys hxy _ ih =>
      intro hA c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · cases x with
        | assume a => cases hxy; exact hA _ List.mem_cons_self
        | assert _ | check _ | cover _ => simp only [EvRel] at hxy
      · exact ih (fun c h => hA c (List.mem_cons_of_mem _ h)) c hc
  exact key hr hA

/-- **A Core triple carries back through the walk.** For a procedure `q` declared after `pre`
    in `program`, under the hypotheses of `rewriteStructured_overapproximates` on its
    structured body `ss`: a triple `{Pre} walkStmts env fs ss {Post}` read by
    `DenoteBasedInterp F₀` gives `{Pre} ss {Post}`, when every entry that satisfies `Pre` has
    a runtime factory over `F₀` and, with the gate of `ss`, is one where the phase is sound
    (`EntryOK`) and from which the goals of `ss` have values (`GoalsHaveValues`).

    This is how a proof about the rewritten body is a proof about the original: a contract
    proved with the Hoare rules on the body the phase writes holds of the body it was given.
    The postcondition carries over as it is, since both bodies end in the same environments. -/
theorem contextualRewrite_triple (π : String → Option Procedure) (params : InitEnvWFParams)
    {F : Lambda.Factory CoreLParams} {program : Program} (hF : FactoryFacts F program)
    {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure) {ss : Statements}
    (hss : StructuredOk F ss) {F₀ : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop}
    (hpin : ∀ ρ₀, Pre ρ₀ → ρ₀.factory.factory = F₀)
    (hentry : ∀ ρ₀, Pre ρ₀ → BlockInitEnvWF params ss ρ₀ → EntryOK F pre q ρ₀)
    (hvalues : ∀ ρ₀, Pre ρ₀ → BlockInitEnvWF params ss ρ₀ → ∀ aid, GoalsHaveValues π ss ρ₀ aid) :
    let env := Env.ofFactory F (programDatatypes program)
    Hoare.Triple π params Pre (walkStmts env (procFacts env pre q) ss) Post F₀ →
    Hoare.Triple π params Pre ss Post F₀ := by
  intro env h
  have hnc' : Statements.noCalls (walkStmts env (procFacts env pre q) ss) = true :=
    (stepStmts_goalsReplaced _ _ ss none false {}).noCalls.trans hss.noCalls
  have hF₀ : ∀ {s : Statements} (_ : Statements.noCalls s = true) {ρ₀ : Imperative.Env Expression}
      {cfg tr}, Pre ρ₀ →
      (EventLang.coreBlock π).traceStar ((EventLang.coreBlock π).stmtCfg s ρ₀) tr cfg →
      ∀ ev ∈ tr, ev.condition.factory.factory = F₀ := fun hnc _ _ _ hp hrun ev hev => by
    rw [coreBlock_events_factory hnc hrun ev hev]
    exact hpin _ hp
  refine overapproximatesTraces2UptoWhen_triple_of_sourceRuns (EventLang.coreBlock π)
    (EventLang.coreBlock π) (DenoteBasedInterp F₀) _ _ _
    (fun ss => some (walkStmts env (procFacts env pre q) ss)) _ params params ss _ rfl
    (rewriteStructured_overapproximates_valued π params hF hax q ss) h ⟨rfl, hss⟩
    (fun tr => ∀ ev ∈ tr, ev.condition.factory.factory = F₀)
    (fun tr => ∀ ev ∈ tr, ev.condition.factory.factory = F₀)
    (fun _ _ _ hp _ hrun => hF₀ hss.noCalls hp hrun)
    (fun _ _ _ _ hp hrel _ hrun => hF₀ hnc' (hrel.1.1 ▸ hp) hrun)
    (fun ρ₀ hp hg => ⟨ρ₀, ⟨⟨rfl, hentry ρ₀ hp hg⟩, hvalues ρ₀ hp hg⟩, hp⟩) ?_ ?_
    (fun _ _ _ _ _ _ _ hR hp => hR ▸ hp)
  · intro s t hs ht hrel hv
    exact (Core.Logic.assertionsValid_denote_iff hs).2 (upToFailedAssumeValued_assertionsValid hrel
      ((Core.Logic.assertionsValid_denote_iff ht).1 hv))
  · intro s t hs ht hrel _ ⟨w, hw⟩
    exact ⟨w, (assumptionsHold_denote_iff ht w).2
      (assumeOk_of_upTo hrel.1 ((assumptionsHold_denote_iff hs w).1 hw))⟩

/-! ## Bug finding -/

/-- **The rewrite of a statement list keeps the failures of an assertion, and adds no failure
    or satisfying run where the goals have values.** From an entry where the phase is sound and
    that satisfies the gate of `ss`:
    * an occurrence of `aid` that fails on a trace of `ss`, after assumptions that hold, has
      one on a trace of the rewrite that fails;
    * where the occurrences of `aid` that the runs of `ss` reach have values, an occurrence on a
      trace of the rewrite that fails, or that holds, after assumptions that hold, has one on a
      trace of `ss` that does.
    The second part makes satisfiability carry back from the rewrite to `ss`, as bug finding
    reads its results (`AssertSatisfiableOnTracesWhen`). -/
theorem rewriteStructured_bugFinding (π : String → Option Procedure) (params : InitEnvWFParams)
    {F : Lambda.Factory CoreLParams} {program : Program} (hF : FactoryFacts F program)
    {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure) {ss : Statements}
    (hss : StructuredOk F ss) {ρ : Imperative.Env Expression} (hwf : BlockInitEnvWF params ss ρ)
    (hE : EntryOK F pre q ρ) (aid : AssertId Expression) :
    let env := Env.ofFactory F (programDatatypes program)
    let ss' := walkStmts env (procFacts env pre q) ss
    (∀ c tr, CoreStepStarE π (.stmts ss ρ) tr c → AssertFails aid tr →
      ∃ c' tr', CoreStepStarE π (.stmts ss' ρ) tr' c' ∧ AssertFails aid tr') ∧
    (GoalsHaveValues π ss ρ aid → ∀ c' tr', CoreStepStarE π (.stmts ss' ρ) tr' c' →
      (AssertFails aid tr' → ∃ c tr, CoreStepStarE π (.stmts ss ρ) tr c ∧ AssertFails aid tr) ∧
      (Trace.AssertionSatisfiable Expression evalInterp aid tr' →
        ∃ c tr, CoreStepStarE π (.stmts ss ρ) tr c ∧
          Trace.AssertionSatisfiable Expression evalInterp aid tr)) := by
  intro env ss'
  have hwf' : BlockInitEnvWF params ss' ρ :=
    blockInitEnvWF_of_goalsReplaced (stepStmts_goalsReplaced _ _ ss none false {}) hwf
  refine ⟨fun c tr h hf => ?_, fun hgv c' tr' h' => ?_⟩
  · obtain ⟨hfwd, -⟩ :=
      rewriteStructured_overapproximates π params hF hax q ss _ rfl hss ρ ρ ⟨rfl, hE⟩ hwf
    obtain ⟨c', tr', h', hu⟩ := hfwd c tr h
    exact ⟨c', tr', h', upToFailedAssume_assertFails hu hf⟩
  · obtain ⟨hbwd, -⟩ := rewriteStructured_overapproximates_rev π params hF hax q hss ss' ss rfl
      rfl ρ ρ ⟨⟨rfl, hE⟩, hwf⟩ hwf'
    obtain ⟨c, tr, h, hu⟩ := hbwd c' tr' h'
    exact ⟨fun hf => ⟨c, tr, h, upToFailedAssume_assertFails_rev hu (hgv c tr h) hf⟩,
      fun hs => ⟨c, tr, h, upToFailedAssume_assertionSatisfiable hu (hgv c tr h) hs⟩⟩

/-- **The rewrite of a control-flow graph keeps the failures of an assertion, and adds no
    failure or satisfying run where the goals have values**, from an entry where the phase is
    sound, whose store types the graph's annotations, and that satisfies the gate of `cfg`. -/
theorem rewriteCFG_bugFinding (π : String → Option Procedure) (params : InitEnvWFParams)
    {F : Lambda.Factory CoreLParams} {program : Program} (hF : FactoryFacts F program)
    {pre : List Decl} (hax : AxiomsOk F pre) (q : Procedure) {cfg : DetCFG} (hcfg : CFGOk F cfg)
    {ρ : Imperative.Env Expression} (hwf : CFGInitEnvWF params cfg ρ)
    (hE : EntryOK F pre q ρ) (hty : CFGTyped ρ.factory ρ.store cfg)
    (aid : AssertId Expression) :
    let env := Env.ofFactory F (programDatatypes program)
    let cfg' := walkCFG env (procFacts env pre q) cfg
    (∀ c tr, StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr c →
      AssertFails aid tr → ∃ c' tr',
        StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg' cfg'.entry ρ) tr' c' ∧
        AssertFails aid tr') ∧
    (CFGGoalsHaveValues π cfg ρ aid → ∀ c' tr',
      StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg' cfg'.entry ρ) tr' c' →
      (AssertFails aid tr' → ∃ c tr,
        StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr c ∧
        AssertFails aid tr) ∧
      (Trace.AssertionSatisfiable Expression evalInterp aid tr' → ∃ c tr,
        StepCFGStarE Expression (EvalCommandE π) (.atBlock cfg cfg.entry ρ) tr c ∧
        Trace.AssertionSatisfiable Expression evalInterp aid tr)) := by
  intro env cfg'
  have hwf' : CFGInitEnvWF params cfg' ρ :=
    cfgInitEnvWF_of_goalsReplaced (rewriteCFG_goalsReplaced _ _ cfg {}) hwf
  refine ⟨fun c tr h hf => ?_, fun hgv c' tr' h' => ?_⟩
  · obtain ⟨hfwd, -⟩ := rewriteCFG_overapproximates π params hF hax q cfg hcfg cfg _ rfl rfl ρ ρ
      ⟨⟨rfl, hE⟩, hty⟩ hwf
    obtain ⟨c', tr', h', hu⟩ := hfwd c tr h
    exact ⟨c', tr', h', upToFailedAssume_assertFails hu hf⟩
  · obtain ⟨hbwd, -⟩ := rewriteCFG_overapproximates_rev π params hF hax q cfg hcfg cfg' cfg rfl
      rfl ρ ρ ⟨⟨⟨rfl, hE⟩, hty⟩, hwf⟩ hwf'
    obtain ⟨c, tr, h, hu⟩ := hbwd c' tr' h'
    exact ⟨fun hf => ⟨c, tr, h, upToFailedAssume_assertFails_rev hu (hgv c tr h) hf⟩,
      fun hs => ⟨c, tr, h, upToFailedAssume_assertionSatisfiable hu (hgv c tr h) hs⟩⟩

/-- **Bug finding after the phase is sound for each procedure body.** Under the hypotheses of
    `contextualRewritePhase_overapproximates`, and for any predicate `Pre` on entries, an
    assertion satisfiable on the traces of the rewritten body, from the entries that satisfy
    the original's gate and `Pre`, where the phase is sound and the original's occurrences of
    it have values (for a graph, whose store also types its annotations), is satisfiable on
    the traces of `q`'s body from those entries. Bug finding reports an assertion as possibly
    holding when it is satisfiable, so a report about the rewritten body is one about the
    original. -/
theorem contextualRewritePhase_assertSatisfiable {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression}
    (hq : Decl.proc q md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        let fs := procFacts env pre q
        Decl.proc { q with body := rewriteBody env fs q.body } md ∈ out.decls ∧
        (FactoryFacts F program → AxiomsOk F pre →
          ∀ (π : String → Option Procedure) (params : InitEnvWFParams)
            (Pre : Imperative.Env Expression → Prop) (aid : AssertId Expression),
          (∀ ss o, q.body = .structured ss o → StructuredOk F ss →
            let E := fun ρ => BlockInitEnvWF params ss ρ ∧ Pre ρ ∧ EntryOK F pre q ρ ∧
              GoalsHaveValues π ss ρ aid
            AssertSatisfiableOnTracesWhen (EventLang.coreBlock π) evalInterp E
              (walkStmts env fs ss) aid →
            AssertSatisfiableOnTracesWhen (EventLang.coreBlock π) evalInterp E ss aid) ∧
          (∀ cfg o, q.body = .cfg cfg o → CFGOk F cfg →
            let E := fun ρ => CFGInitEnvWF params cfg ρ ∧ Pre ρ ∧ EntryOK F pre q ρ ∧
              CFGTyped ρ.factory ρ.store cfg ∧ CFGGoalsHaveValues π cfg ρ aid
            AssertSatisfiableOnTracesWhen (EventLang.coreCFG π) evalInterp E
              (walkCFG env fs cfg) aid →
            AssertSatisfiableOnTracesWhen (EventLang.coreCFG π) evalInterp E cfg aid)) := by
  obtain ⟨F, s1, hF, pre, hpre, hmem⟩ := contextualRewritePhase_body h hq
  refine ⟨F, s1, hF, pre, hpre, ?_⟩
  intro env fs
  refine ⟨hmem, fun hFF hax π params Pre aid => ⟨fun ss _ _ hss hsat => ?_,
    fun cfg _ _ hcfg hsat => ?_⟩⟩
  · obtain ⟨ρ, c', tr', hρ, h', hs⟩ := hsat
    have ⟨hwf, _, hE, hgv⟩ := hρ
    obtain ⟨c, tr, h, hs'⟩ :=
      ((rewriteStructured_bugFinding π params hFF hax q hss hwf hE aid).2 hgv c' tr' h').2 hs
    exact ⟨ρ, c, tr, hρ, h, hs'⟩
  · obtain ⟨ρ, c', tr', hρ, h', hs⟩ := hsat
    have ⟨hwf, _, hE, hty, hgv⟩ := hρ
    obtain ⟨c, tr, h, hs'⟩ :=
      ((rewriteCFG_bugFinding π params hFF hax q hcfg hwf hE hty aid).2 hgv c' tr' h').2 hs
    exact ⟨ρ, c, tr, hρ, h, hs'⟩

/-! ## Lemmas -/

/-- **A goal the phase writes keeps the goal's value** where the facts hold: it is the goal, or
    `true` when the goal closes, which the goal then is. -/
private theorem replaceGoal_sound {env : Env Theories} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions) {e : Expression.Expr}
    (he : TermOk env.functions σ e) {v : Expression.Val} (hv : Expression.eval M σ e = some v)
    (c : Counts) : Expression.eval M σ ((replaceGoal env fs e).run c).1 = some v := by
  have htrue : Expression.eval M σ (.true valueLoc) = some (HasBool.ttVal M) :=
    LExpr.denoteEval_boolConst
  simp only [replaceGoal]
  split
  · exact hv
  · split
    · rename_i hd
      exact absurd hd (by simp [Facts.isDead, hfs.live])
    · split
      · rename_i hr
        have hc : closes env fs e = true := by simp [closes, hr]
        rw [closes_sound hE hfs hwf he hc hv]
        exact htrue
      · exact hv


/-- **The phase keeps the value of each lemma**: a run replaces the goal of a lemma `l`,
    declared after `pre`, by `true` only when it holds wherever the facts of the ground axioms
    of `pre` do. So in every model of the table and every store where those axioms hold, with
    annotations agreeing with it, the new goal has the value of the old one wherever the old
    one has one. -/
theorem contextualRewritePhase_lemma {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {l : Lemma} {md : Imperative.MetaData Expression} (hl : Decl.lemma l md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.lemma l md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        let e' := ((replaceGoal env (declFacts env pre) l.e).run {}).1
        Decl.lemma { l with e := e' } md ∈ out.decls ∧
        (FactoryFacts F program → AxiomsOk F pre → WalkExprOk F l.e →
          ∀ (M : Expression.Factory) (σ : SemanticStore Expression),
          ModelOf F M → AxiomsHold M pre σ → AxiomsAnnotated σ pre →
          AnnotationsAgree σ l.e → ∀ v, Expression.eval M σ l.e = some v →
            Expression.eval M σ e' = some v) := by
  obtain ⟨F, s1, hF, pre, hpre, hmem⟩ := contextualRewritePhase_decl h hl
  refine ⟨F, s1, hF, pre, hpre, ?_⟩
  intro env e'
  simp only [rewriteDecl] at hmem
  rw [run_bind_pure_fst] at hmem
  refine ⟨hmem, fun hFF hax hle M σ hM hah hag hagl v hv => ?_⟩
  obtain ⟨hh, hw⟩ := declFacts_holds hFF hax hM hah hag
  exact replaceGoal_sound (env_sound hFF hM) hh hw (termOk_of_eval hle hagl hv) hv {}

/-! ## From the verifier's entries

The verifier checks a procedure's body from the entries of `ProcEntryEnv`, and a contract
triple (`Procedure.contractTriple`) from those of its precondition. Both fix the entry's
function table to the one the procedure sees (`Program.factoryBeforeProcedure`) and make the
axioms and `distinct` declarations before it hold (`AxiomsBeforeProcedureDecl`): the parts the
phase reads (`VerifierEntry`). Such an entry is one where the phase is sound
(`entryOK_of_verifierEntry`) when the ground axioms before the procedure are closed
(`AxiomsClosed`) and the entry's model interprets the functions of the phase's table that the
entry's table lacks, or holds otherwise, as their definitions say (`ExtrasModeled`). And the
goals of a call-free list whose goals are typed have values (`goalsHaveValues_of_typed`). So
the theorems of this section take these facts in place of `EntryOK` and `GoalsHaveValues`. -/

/-- The ground axioms of `pre` have no free variables. Type checking checks an axiom with no
    variable in scope, and `declFormulasTyped` checks it of a declaration
    (`axiomsClosed_of_formulasTyped`). -/
@[expose] def AxiomsClosed (pre : List Decl) : Prop :=
  ∀ a md, Decl.ax a md ∈ pre → a.e.hasBVar = false → LExpr.freeVars a.e = []

/-- Declarations whose formulas are closed Boolean expressions have closed axioms. -/
private theorem axiomsClosed_of_formulasTyped {pre : List Decl}
    (h : ∀ d ∈ pre, Specification.Analysis.declFormulasTyped d = true) : AxiomsClosed pre := by
  intro a md ha _
  have hty := h _ ha
  simp only [Specification.Analysis.declFormulasTyped, Specification.Analysis.declFormulas,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.isEmpty_iff] at hty
  exact hty.1

/-- **Closed ground axioms that hold at an entry make it one where the phase is sound**, in a
    model of `F`: a closed axiom has no annotation to disagree with the store, and the entry's
    own store is one where the axioms hold. -/
private theorem entryOK_of_axiomsHold {F : Lambda.Factory CoreLParams} {pre : List Decl}
    {q : Procedure} {ρ : Imperative.Env Expression} (hM : ModelOf F ρ.factory)
    (hcl : AxiomsClosed pre) (hax : AxiomsHold ρ.factory pre ρ.store) : EntryOK F pre q ρ := by
  refine ⟨hM, ρ.store, hax, fun a md h hb y ty v hy _ => ?_, fun _ _ => rfl⟩
  rw [hcl a md h hb] at hy
  cases hy

/-- **The verifier's entry** for the body of `q` in `p`: its function table is the one `q` sees
    (`Program.factoryBeforeProcedure`), and the axioms and `distinct` declarations before `q`
    hold (`AxiomsBeforeProcedureDecl`). These are the parts of `ProcEntryEnv`
    (`VerifierEntry.of_procEntryEnv`), and of the precondition of `Procedure.contractTriple`,
    that the phase reads. -/
@[expose] def VerifierEntry (p : Program) (q : Procedure) (ρ : Imperative.Env Expression) :
    Prop :=
  ρ.factory.factory = p.factoryBeforeProcedure q.header.name.name ∧
    Specification.AxiomsBeforeProcedureDecl q.header.name.name p ρ

/-- An entry of `ProcEntryEnv` is a verifier's entry. -/
private theorem VerifierEntry.of_procEntryEnv {params : InitEnvWFParams} {p : Program}
    {q : Procedure} {ρ : Imperative.Env Expression}
    (h : Specification.ProcEntryEnv params q.header.name.name p q ρ) : VerifierEntry p q ρ :=
  ⟨h.2.2, h.2.1⟩

/-- The model `M` interprets the function `f` of the table `F` as its definition says: as its
    body and as its evaluator on the expressions `ctorsIn` in `F`, and satisfying its axioms. -/
@[expose] def FuncModeled (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (f : Lambda.LFunc CoreLParams) : Prop :=
  (∀ body, f.body = some body →
    LFuncG.InterpConsistentBody M.model.tcInterp M.model.opInterp f body) ∧
  (∀ ceval, f.concreteEval = some ceval →
    LFuncG.InterpConsistentEval M.model.tcInterp M.model.opInterp F f ceval) ∧
  (∀ ax ∈ f.axioms, ∀ (vt : TyVarVal) (fvarVal : FreeVarVal CoreLParams M.model.tcInterp)
    (h : LExpr.HasTypeA [] ax .bool),
    (LExpr.denote M.model.tcInterp M.model.opInterp fvarVal vt .nil ax .bool h : Bool) = true)

/-- **The functions of the table `F` beyond the table `E`** are modeled in `M`: each function
    `F` holds under a name where `E` holds another function, or none, is one `M` interprets as
    its definition says, `M`'s constructors are consistent with `F`'s, and every evaluator of
    `F` is consistent with `M` on the expressions `ctorsIn` in `F`. With `M` a model of `E`, `M`
    is then a model of `F` (`modelOf_of_extrasModeled`). It holds when `F` is `E`
    (`extrasModeled_self`); its second part follows from `M`'s table when `F` and `E` have the
    same constructors (`constrConsistent_of_sameConstrs`). -/
structure ExtrasModeled (F E : Lambda.Factory CoreLParams) (M : Expression.Factory) : Prop where
  /-- The functions of `F` that `E` does not hold under their names are modeled. -/
  funcs : ∀ n (hn : n ∈ F), E[n]? ≠ some F[n] → FuncModeled F M F[n]
  /-- The constructors of `F` are consistent. -/
  constrs : ConstrInterpConsistent M.model.tcInterp M.model.opInterp F
  /-- Every concrete evaluator of `F` is consistent with `M` on the expressions `ctorsIn` in `F`
      (`LFuncG.InterpConsistentEval` at `F`). -/
  evals : ∀ n (hn : n ∈ F), ∀ ceval, F[n].concreteEval = some ceval →
    LFuncG.InterpConsistentEval M.model.tcInterp M.model.opInterp F F[n] ceval

/-- The functions of a model's own table beyond it are modeled. -/
theorem extrasModeled_self {E : Lambda.Factory CoreLParams} {M : Expression.Factory}
    (hM : M.factory = E) : ExtrasModeled E E M := by
  subst hM
  exact ⟨fun _ hn h => absurd (Lambda.FactoryG.getElem?_of_mem hn) h, M.model.constrConsistent,
    M.model.interpConsistent.2⟩

/-- Constructors consistent with a table are consistent with every table that has the same
    constructors. -/
private theorem constrConsistent_of_sameConstrs {tc : TyConstrInterp} {op : OpInterp tc}
    {F E : Lambda.Factory CoreLParams}
    (h : ∀ f : Lambda.LFunc CoreLParams, f.isConstr = true → (f ∈ F.toArray ↔ f ∈ E.toArray))
    (hE : ConstrInterpConsistent tc op E) : ConstrInterpConsistent tc op F := by
  have hds : F.IsDatatypeSort = E.IsDatatypeSort := funext fun s => propext
    ⟨fun ⟨f, hf, hc, hs⟩ => ⟨f, (h f hc).1 hf, hc, hs⟩,
      fun ⟨f, hf, hc, hs⟩ => ⟨f, (h f hc).2 hf, hc, hs⟩⟩
  refine ⟨fun f1 f2 h1 h2 c1 c2 => hE.constr_disjoint f1 f2 ((h f1 c1).1 h1) ((h f2 c2).1 h2) c1 c2,
    fun f hf hc => hE.constr_injective f ((h f hc).1 hf) hc, fun P hP => ?_⟩
  rw [hds]
  exact hE.constr_induction P fun f hf hc vt args ha => hP f ((h f hc).2 hf) hc vt args
    (hds ▸ ha)

/-- **A model of a table `E` is a model of `F`** when the functions of `F` beyond `E` are
    modeled in it. -/
theorem modelOf_of_extrasModeled {F E : Lambda.Factory CoreLParams} {M : Expression.Factory}
    (hM : M.factory = E) (hx : ExtrasModeled F E M) : ModelOf F M := by
  subst hM
  refine ⟨⟨fun n hn body hb => ?_, fun n hn ce hc => ?_⟩, hx.constrs, fun n hn ax hax => ?_⟩
  · by_cases h : M.factory[n]? = some F[n]
    · have heq := Lambda.FactoryG.getElem?_some_getElem h
      have := M.model.interpConsistent.1 n (Lambda.FactoryG.getElem?_some_implies_mem h) body
        (by rw [heq]; exact hb)
      rwa [heq] at this
    · exact (hx.funcs n hn h).1 body hb
  · exact hx.evals n hn ce hc
  · by_cases h : M.factory[n]? = some F[n]
    · have heq := Lambda.FactoryG.getElem?_some_getElem h
      exact M.model.axiomsSatisfied n (Lambda.FactoryG.getElem?_some_implies_mem h) ax
        (by rw [heq]; exact hax)
    · exact (hx.funcs n hn h).2.2 ax hax

/-- **A verifier's entry is one where the phase is sound**, for the body of `q`, declared after
    `pre` in `p` with no earlier procedure of its name, when the ground axioms of `pre` are
    closed and the entry's model interprets the functions of `F` beyond the entry's table as
    their definitions say. -/
theorem entryOK_of_verifierEntry {F : Lambda.Factory CoreLParams} {p : Program}
    {pre post : List Decl} {q : Procedure} {md : Imperative.MetaData Expression}
    (hd : p.decls = pre ++ Decl.proc q md :: post)
    (hfirst : ∀ q' md', Decl.proc q' md' ∈ pre → q'.header.name.name ≠ q.header.name.name)
    (hcl : AxiomsClosed pre) {ρ : Imperative.Env Expression} (hV : VerifierEntry p q ρ)
    (hx : ExtrasModeled F (p.factoryBeforeProcedure q.header.name.name) ρ.factory) :
    EntryOK F pre q ρ :=
  entryOK_of_axiomsHold (modelOf_of_extrasModeled hV.1 hx) hcl
    (FoldAxioms.axiomsHold_of_entry hd hfirst hV.2)

/-- **Typed goals have values**: from an entry that satisfies the gate of a call-free list
    whose goals are typed (`GoalsTyped`), every assertion a run of the list reaches has a goal
    with a value. -/
theorem goalsHaveValues_of_typed (π : String → Option Procedure) {params : InitEnvWFParams}
    {ss : Statements} (hnc : Statements.noCalls ss = true) (hty : GoalsTyped ss)
    {ρ : Imperative.Env Expression} (hwf : BlockInitEnvWF params ss ρ)
    (aid : AssertId Expression) : GoalsHaveValues π ss ρ aid :=
  fun _ _ h => assertHasValues_of_typed π hnc hty hwf.fvarTypesOk aid h

/-- **The phase keeps assertions valid, from the verifier's entries.** Under the hypotheses of
    `contextualRewritePhase_overapproximates`, for a procedure `q` declared with no earlier
    procedure of its name and whose ground axioms before it are closed, the phase preserves
    assertion validity from the rewritten structured body back to the body `ss`, when `ss` has
    typed goals: an assertion valid on every trace of the rewritten body from every gated
    entry that satisfies `Pre` is valid on every trace of `ss` from every gated entry that
    satisfies `Pre` and is a verifier's entry whose model interprets the functions of the
    phase's table beyond the entry's as their definitions say. This is
    `contextualRewritePhase_assertValid` with `EntryOK` and `GoalsHaveValues` derived. -/
theorem contextualRewritePhase_assertValid_fromEntry {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression}
    (hq : Decl.proc q md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        let fs := procFacts env pre q
        Decl.proc { q with body := rewriteBody env fs q.body } md ∈ out.decls ∧
        (FactoryFacts F program → AxiomsOk F pre → AxiomsClosed pre →
          (∀ q' md', Decl.proc q' md' ∈ pre → q'.header.name.name ≠ q.header.name.name) →
          ∀ (π : String → Option Procedure) (params : InitEnvWFParams)
            (Pre : Imperative.Env Expression → Prop),
          (∀ ss o, q.body = .structured ss o →
            AssertValidityPreservedWhen evalInterp
              (coreBlockWhen π fun _ ρ => Pre ρ ∧ VerifierEntry program q ρ ∧
                ExtrasModeled F (program.factoryBeforeProcedure q.header.name.name) ρ.factory)
              (coreBlockWhen π fun _ ρ => Pre ρ)
              (fun (s : Statements) => if s = ss then some (walkStmts env fs ss) else none)
              (fun ss => StructuredOk F ss ∧ GoalsTyped ss) params params)) := by
  obtain ⟨F, s1, hF, pre, ⟨post, hpp⟩, hmem⟩ := contextualRewritePhase_body h hq
  refine ⟨F, s1, hF, pre, ⟨post, hpp⟩, ?_⟩
  intro env fs
  refine ⟨hmem, fun hFF hax hcl hfirst π params Pre ss _ _ => ?_⟩
  refine assertValidityPreservedWhen_single evalInterp fun ⟨hss, hty⟩ aid hvalid => ?_
  intro ρ c tr ⟨hwf, hP, hV, hx⟩ htr
  obtain ⟨hfwd, -, -, hwf'⟩ := rewriteStructured_overapproximates π params hFF hax q ss _ rfl hss
    ρ ρ ⟨rfl, entryOK_of_verifierEntry hpp hfirst hcl hV hx⟩ hwf
  obtain ⟨c', tr', htr', hu⟩ := hfwd c tr htr
  exact upToFailedAssume_assertionValid hu
    (goalsHaveValues_of_typed π hss.noCalls hty hwf aid c tr htr) (hvalid ρ c' tr' ⟨hwf', hP⟩ htr')

/-- **A verifier run after the phase is sound for each structured body, from the verifier's
    entries.** Under the hypotheses of `contextualRewritePhase_assertValid_fromEntry`, a
    verifier sound on the gated entries that passes the rewritten body makes every assertion
    of `ss` valid on its traces from every gated verifier's entry whose model interprets the
    functions of the phase's table beyond the entry's as their definitions say. This is
    `contextualRewritePhase_validOnTracesVerifier` with `EntryOK` and `GoalsHaveValues`
    derived. -/
theorem contextualRewritePhase_validOnTracesVerifier_fromEntry {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : (Core.contextualRewritePhase.transform program).run s = (.ok (b, out), s'))
    {q : Procedure} {md : Imperative.MetaData Expression}
    (hq : Decl.proc q md ∈ program.decls) :
    ∃ F s1, (Simplify.programFactory (withoutCopyMarks program)).run s = (.ok F, s1) ∧
      ∃ pre, (∃ post, program.decls = pre ++ Decl.proc q md :: post) ∧
        let env := Env.ofFactory F (programDatatypes program)
        let fs := procFacts env pre q
        Decl.proc { q with body := rewriteBody env fs q.body } md ∈ out.decls ∧
        (FactoryFacts F program → AxiomsOk F pre → AxiomsClosed pre →
          (∀ q' md', Decl.proc q' md' ∈ pre → q'.header.name.name ≠ q.header.name.name) →
          ∀ (π : String → Option Procedure) (params : InitEnvWFParams) (ss : Statements) o,
          q.body = .structured ss o → StructuredOk F ss → GoalsTyped ss →
          ∀ analyze : Statements → Bool,
          Analysis.ValidOnTracesVerifier (EventLang.coreBlock π) evalInterp
            (BlockInitEnvWF params) analyze →
          analyze (walkStmts env fs ss) = true →
          AllAssertsValidOnTracesWhen (EventLang.coreBlock π) evalInterp
            (fun ρ => BlockInitEnvWF params ss ρ ∧ VerifierEntry program q ρ ∧
              ExtrasModeled F (program.factoryBeforeProcedure q.header.name.name) ρ.factory)
            ss) := by
  obtain ⟨F, s1, hF, pre, ⟨post, hpp⟩, hmem⟩ := contextualRewritePhase_body h hq
  refine ⟨F, s1, hF, pre, ⟨post, hpp⟩, ?_⟩
  intro env fs
  refine ⟨hmem, fun hFF hax hcl hfirst π params ss _ _ hss hty analyze hsound hpass => ?_⟩
  intro ρ c tr ⟨hwf, hV, hx⟩ htr
  exact rewriteStructured_validOnTracesVerifier π params hFF hax q ss hsound ss hpass ρ c tr
    ⟨⟨rfl, hss⟩, hwf, ρ, ⟨rfl, entryOK_of_verifierEntry hpp hfirst hcl hV hx⟩,
      fun aid => goalsHaveValues_of_typed π hss.noCalls hty hwf aid⟩ htr

/-- **A Core triple carries back through the walk, from the verifier's entries.** For a
    procedure `q` declared after `pre` in `program` with no earlier procedure of its name,
    under the hypotheses of `contextualRewrite_triple` on its structured body `ss`, with the
    ground axioms of `pre` closed and the goals of `ss` typed: a triple on the walk's output
    over the table `q` sees gives the triple on `ss`, when every entry that satisfies `Pre` is
    a verifier's entry whose model interprets the functions of `F` beyond the entry's table as
    their definitions say. The precondition of `Procedure.contractTriple` gives the
    verifier's entry. It assumes neither `EntryOK` nor `GoalsHaveValues`: the verifier's entry
    gives the first, and the typed goals the second. -/
theorem contextualRewrite_triple_fromEntry (π : String → Option Procedure)
    (params : InitEnvWFParams) {F : Lambda.Factory CoreLParams} {program : Program}
    (hF : FactoryFacts F program) {pre post : List Decl} (hax : AxiomsOk F pre)
    (hcl : AxiomsClosed pre) {q : Procedure} {md : Imperative.MetaData Expression}
    (hd : program.decls = pre ++ Decl.proc q md :: post)
    (hfirst : ∀ q' md', Decl.proc q' md' ∈ pre → q'.header.name.name ≠ q.header.name.name)
    {ss : Statements} (hss : StructuredOk F ss) (hty : GoalsTyped ss)
    {Pre Post : Imperative.Env Expression → Prop}
    (hentry : ∀ ρ₀, Pre ρ₀ → VerifierEntry program q ρ₀ ∧
      ExtrasModeled F (program.factoryBeforeProcedure q.header.name.name) ρ₀.factory) :
    let env := Env.ofFactory F (programDatatypes program)
    Hoare.Triple π params Pre (walkStmts env (procFacts env pre q) ss) Post
      (program.factoryBeforeProcedure q.header.name.name) →
    Hoare.Triple π params Pre ss Post (program.factoryBeforeProcedure q.header.name.name) :=
  contextualRewrite_triple π params hF hax q hss (fun ρ₀ hp => (hentry ρ₀ hp).1.1)
    (fun ρ₀ hp _ => entryOK_of_verifierEntry hd hfirst hcl (hentry ρ₀ hp).1 (hentry ρ₀ hp).2)
    (fun _ _ hg aid => goalsHaveValues_of_typed π hss.noCalls hty hg aid)

end -- public section

end Core.ContextualRewrite
