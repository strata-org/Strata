/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.DL.Imperative.BigStep.DesugarAsserts
public import Strata.Transform.FuncsUnchanged
import Strata.Languages.Core.ProgramFactProps
import Strata.DL.Imperative.BigStep.DesugarAssertsProps
import Strata.Transform.CoreTransformProps
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.PipelinePhase

/-! # The Core pass that desugars every `assert` into a `check` and an `assume`

An `assert l e md` is checked, then assumed by what follows it: its step emits the check of `e`
and then its assumption. `Program.desugarAsserts` rewrites each `assert` of every procedure body
into `check l e md` followed by `assume l e md`, which emit the same two events in two steps: a
structured body by `Imperative.Block.desugarAsserts`, which keeps every run with its events
(`Imperative.BigStep.brun_desugarAsserts_iff`, `Imperative.BigStep.star_of_desugarAsserts`), and
the commands of each block of a CFG body alike.

The verifier runs the pass as `desugarAssertsPipelinePhase` right after type checking, so no
`assert` reaches a later phase: its output has none (`Program.noAsserts_desugarAsserts`), which
the phase establishes as the fact `noAssertOnlyCheckAssume`, with its proof, and the phases after
it create none (`noAssertsKept`, in
`Strata/Languages/Core/Analysis/WPPipelineSoundness/NoAssertsKept.lean`).

Key definitions: `Program.desugarAsserts`, `desugarAssertsTransform`,
`desugarAssertsPipelinePhase`.

Key theorems: `desugarAssertsTransform_run`, `Program.noAsserts_desugarAsserts`. -/

namespace Core

public section

/-- The commands a command of a CFG block desugars into: an `assert` becomes the `check` and
    then the `assume` of its condition, with its label and metadata; every other command is
    kept. -/
@[expose] def Command.desugarAssert : Command → List Command
  | .cmd (.assert l e md) => [.cmd (.check l e md), .cmd (.assume l e md)]
  | c => [c]

/-- A procedure body with each `assert` desugared into a `check` and an `assume`: every depth of
    a structured body (`Imperative.Block.desugarAsserts`), every block of a CFG body
    (`Command.desugarAssert`). -/
@[expose] def Body.desugarAsserts :
    Imperative.Body Expression Command → Imperative.Body Expression Command
  | .structured ss opq => .structured (Imperative.Block.desugarAsserts ss) opq
  | .cfg g opq => .cfg { g with blocks := g.blocks.map fun (l, b) =>
      (l, { b with cmds := b.cmds.flatMap Command.desugarAssert }) } opq
  | .abstract => .abstract

/-- The program with each `assert` of every procedure body desugared into a `check` and then
    an `assume` of its condition (`Body.desugarAsserts`). -/
@[expose] def Program.desugarAsserts (p : Program) : Program :=
  { p with decls := p.decls.map fun d => match d with
    | .proc q md => .proc { q with body := Body.desugarAsserts q.body } md
    | d => d }

/-- The transform of `desugarAssertsPipelinePhase`: the program unchanged when it has no
    `assert`, and `Program.desugarAsserts` of it otherwise. -/
@[expose] def desugarAssertsTransform (prog : Program) :
    Transform.CoreTransformM (Bool × Program) := do
  if prog.allStatements Imperative.Block.noAsserts then return (false, prog)
  return (true, prog.desugarAsserts)

/-- A successful run of `desugarAssertsTransform` returns its input or its desugaring. -/
theorem desugarAssertsTransform_run {p p' : Program} {s s' : Transform.CoreTransformState}
    {b : Bool} (h : (desugarAssertsTransform p).run s = (.ok (b, p'), s')) :
    p' = p ∨ p' = p.desugarAsserts := by
  unfold desugarAssertsTransform at h
  split at h
  · exact .inl (Prod.mk.inj (Transform.ok_pair_inj h).1).2.symm
  · exact .inr (Prod.mk.inj (Transform.ok_pair_inj h).1).2.symm

/-- The commands of a CFG block, desugared, have no `assert`. -/
private theorem noAsserts_desugarCmds (cs : List Command) :
    Imperative.Block.noAsserts ((cs.flatMap Command.desugarAssert).map .cmd) = true := by
  induction cs with
  | nil => simp [Imperative.Block.noAsserts, Imperative.Block.allCmds]
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append]
    refine Imperative.Block.allCmds_append_true ?_ ih
    rcases c with ((_ | _ | ⟨k, _, _, _⟩) | _) <;> (try cases k) <;>
      simp [Command.desugarAssert, Imperative.Block.allCmds, Imperative.Stmt.allCmds,
        Imperative.CmdExt.isNotAssert]

/-- **The desugared program has no `assert`** (`Program.noAsserts`), in any procedure body. -/
theorem Program.noAsserts_desugarAsserts (p : Program) : p.desugarAsserts.noAsserts := by
  simp only [Program.noAsserts, Program.desugarAsserts, Program.allStatements, List.all_map,
    List.all_eq_true, Function.comp_apply]
  intro d _
  cases d with
  | proc q md =>
    simp only [Decl.allStatements, Imperative.Body.allStatements]
    rcases q.body with ⟨ss, opq⟩ | ⟨g, opq⟩ | _
    · exact Imperative.Block.noAsserts_desugarAsserts ss
    · simp only [Body.desugarAsserts, Imperative.Body.statements, List.flatMap_map]
      induction g.blocks with
      | nil => simp [Imperative.Block.noAsserts, Imperative.Block.allCmds]
      | cons b bs ih =>
        rw [List.flatMap_cons]
        exact Imperative.Block.allCmds_append_true (noAsserts_desugarCmds b.2.cmds) ih
    · simp [Body.desugarAsserts, Imperative.Body.statements, Imperative.Block.noAsserts,
        Imperative.Block.allCmds]
  | _ => simp [Decl.allStatements, Imperative.Block.noAsserts, Imperative.Block.allCmds]

/-- The desugaring keeps the program's functions: it rewrites procedure bodies only. -/
private theorem desugarAsserts_funcs (p : Program) :
    ∀ d' ∈ p.desugarAsserts.decls, ∀ g ∈ d'.funcs, ∃ d ∈ p.decls, g ∈ d.funcs := by
  simp only [Program.desugarAsserts, List.mem_map]
  rintro _ ⟨d, hd, rfl⟩ g hg
  cases d <;> first | exact ⟨_, hd, hg⟩ | simp [Decl.funcs] at hg

/-- The pipeline phase desugaring every `assert` into a `check` and an `assume`
    (`Program.desugarAsserts`). A program without `assert` is returned unchanged.

    It establishes `noAssertOnlyCheckAssume`, proved: its output is its input only when that has
    no `assert`, and the desugaring otherwise (`Program.noAsserts_desugarAsserts`).

    It keeps every name, so it keeps the record of the claimed name prefixes, and it keeps every
    fact: it changes only the commands of procedure bodies, each `assert l e md` becoming
    `check l e md` and `assume l e md`, both with the expression `e`. So every statement, block,
    `ite`, `loop`, `exit`, call, `init` and `set` stays where it was, with the same guards,
    invariants and measures, every CFG block keeps its label and transfer, and the expressions,
    annotations and types of the program are those of the input (`e` is duplicated). The
    statement-shape facts accept a `check` and an `assume` wherever they accept an `assert`
    (`Statement.isObligationForm`, `Statement.isTreeForm`), an arm that held an `assert` holds
    its `check` (`Imperative.Stmt.hasCheck`, so `armsHaveObligations` is kept), an `ite *`
    last in its list stays last (`treeForm`), and the `check` adds `e` to the assertions later
    calls' preconditions are found among, as the `assert` did, before the `assume`, whose calls
    are those of `e` (`precondObligationsEmitted`). -/
def desugarAssertsPipelinePhase : PipelinePhase :=
  { modelPreservingPipelinePhase "desugarAsserts" (maintainsIdentPrefixes := true)
    desugarAssertsTransform
    (establishes := factSet![.noAssertOnlyCheckAssume])
    (preserves := factSet![.wellFormedCalls, .noCFGBodies, .noCalls, .noLoops,
                         .noLoopInvariants, .noLoopMeasures, .uniqueInits, .loopBodyNoInits,
                         .staticSingleAssignment, .noBetaRedexes, .noLambdas,
                         .noPrecondsFromFuncs, .precondObligationsEmitted, .noNondetGuards,
                         .hasObligationForm, .noProcedureContracts, .noPolymorphicProcedures,
                         .noPolymorphicLemmas, .noPolymorphicFunctions, .typeAnnotated,
                         .noInits, .treeForm, .exitsCovered, .armsHaveObligations,
                         .noCFGCycles, .varsNotFunctions, .onlySmtStrings, .opsResolved,
                         .closedFunctionBodies, .groundFunctionBodies, .typesWellKinded,
                         .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                         .triggerOpsInTriggers])
  with
  -- `noAssertOnlyCheckAssume`, established, and `closedFunctionBodies`,
  -- `groundFunctionBodies`, preserved, are proved: the output has no `assert`
  -- (`Program.noAsserts_desugarAsserts`), and the phase rewrites only procedure bodies
  -- (`desugarAsserts_funcs`). The other facts are not proved; each is believed true for the
  -- reason the docstring gives.
  -- Restated so that the proofs below see the transform.
  transform := desugarAssertsTransform
  unproved := ProgramFactSet.ofList
    (ProgramFact.all.filter fun f => !f.readsOnlyFunctions && f != .noAssertOnlyCheckAssume)
  establishes_ok := by
    intro p _ _ p' _ _ hrun f hf _
    obtain rfl : f = .noAssertOnlyCheckAssume := by revert hf; cases f <;> decide
    simp only [desugarAssertsTransform] at hrun
    split at hrun
    · cases hrun; assumption
    · cases hrun; exact Program.noAsserts_desugarAsserts p
  preserves_ok := by
    intro f hf hu p s _ hp b p' s' hrun
    have hr : f.readsOnlyFunctions = true := by
      by_cases hx : f = .noAssertOnlyCheckAssume
      · subst hx; exact absurd hf (by decide)
      · simpa [ProgramFactSet.mem_ofList, ProgramFact.all_complete, hx] using hu
    refine ProgramFact.holds_of_funcs_subset hr ?_ hp
    rcases desugarAssertsTransform_run hrun with rfl | rfl
    · exact fun d hd g hg => ⟨d, hd, hg⟩
    · exact desugarAsserts_funcs p }

end -- public section

end Core
