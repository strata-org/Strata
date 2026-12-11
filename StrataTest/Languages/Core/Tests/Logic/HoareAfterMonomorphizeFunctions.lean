/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Transform.CoreSpecificationProps
import Strata.Transform.MonomorphizeFunctionsCorrect
import Strata.Languages.Core.Typing.Soundness.Core

/-! # Contracts proved on bodies with polymorphic functions replaced by their copies

The procedure `P` assumes and then asserts `pick(true, n, 0) == n`, where `pick` is a polymorphic
function. The pipeline phase `Core.monomorphizeFunctionsPipelinePhase` replaces `pick` by its
copy at `int`, which it declares, and renames the operator in the body of `P`. The output's `P`
meets its contract over every base factory (`pOut_contract`): the assertion is the condition the
body assumed.
`Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesContractTriple` carries
that contract back to the original `P` (`p_triple`), over the parameters of the output that
declare the copies as well (`Core.MonomorphizeFunctions.declareCopies`). A second program has
the same body as a control-flow graph, in the procedure `Q` (`q_triple`).

Each program is the one the type checker returns, which is well typed: the first by
`HoareUtils.programWellTyped_of_typeCheck`, the second by `Core.typeCheck_sound_output` when the
checker's graph analyses are correct for it. The facts about the programs, the run, and the body
of the output use `native_decide`: the kernel does not reduce the translation, the type checker
or the pass.
-/

open Imperative
open StrataDDM (Program)

namespace Strata.HoareAfterMonomorphizeFunctionsTest

open HoareUtils

/-- The program. -/
private def pickPgm : Program :=
#strata
program Core;

function pick<a>(b : bool, x : a, y : a) : a { if b then x else y }

procedure P(n : int)
{
  assume [h]: pick(true, n, 0) == n;
  assert [g]: pick(true, n, 0) == n;
};
#end

/-- The program the type checker returns. -/
private def pickTyped : Core.Program := typeCheckedAST pickPgm

/-- A run of the pipeline phase on `p`, from the state whose factory is `Core.Factory`. -/
private def phaseRun (p : Core.Program) :=
  (Core.monomorphizeFunctionsPipelinePhase.transform p).run
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }

/-- The program a run of the phase on `p` returns (`default` when the run fails). -/
private def phaseOut (p : Core.Program) : Core.Program := match (phaseRun p).1 with
  | .ok r => r.2
  | .error _ => default

/-- A run of the phase on `p` that succeeds returns `phaseOut p`. -/
private theorem phaseRun_ok (p : Core.Program)
    (h : (match (phaseRun p).1 with | .ok _ => true | .error _ => false) = true) :
    ∃ c σ', phaseRun p = (.ok (c, phaseOut p), σ') := by
  unfold phaseOut
  revert h
  generalize phaseRun p = r
  obtain ⟨_ | ⟨c, q⟩, σ'⟩ := r
  · intro h; cases h
  · intro _; exact ⟨c, σ', rfl⟩

/-- The program the phase returns on `pickTyped`. -/
private def pickOut : Core.Program := phaseOut pickTyped

/-- The run of the phase on `pickTyped` succeeds, returning `pickOut`. -/
private theorem pick_run : ∃ c σ', phaseRun pickTyped = (.ok (c, pickOut), σ') :=
  phaseRun_ok pickTyped (by native_decide)

/-- The pass replaces `pick` by its copy at `int`. -/
example : (pickOut.decls.flatMap Core.Decl.funcs).map (·.name.name) = ["$__mono#pick#int"] := by
  native_decide

/-! ## The contract of the output -/

private abbrev πo : String → Option Core.Procedure := pickOut.findProcByString?

/-- The procedure `P` of the output. -/
private def pOutProc : Core.Procedure := (πo "P").get!

/-- The condition and the metadata of the two statements of a body shaped like `P`'s. -/
private def shapeOf : Core.Procedure.Body →
    Core.Expression.Expr × MetaData Core.Expression × MetaData Core.Expression
  | .structured [.cmd (.cmd (.assume _ e m₀)), .cmd (.cmd (.assert _ _ m₁))] _ => (e, m₀, m₁)
  | _ => default

/-- The condition the output's `P` assumes, with the copy of `pick`. -/
private def pOutCond : Core.Expression.Expr := (shapeOf pOutProc.body).1

/-- The output's `P` assumes `pOutCond`, then asserts it. -/
private theorem pOut_body : pOutProc.body = .structured
    [Core.Statement.assume "h" pOutCond (shapeOf pOutProc.body).2.1,
      Core.Statement.assert "g" pOutCond (shapeOf pOutProc.body).2.2] false := by
  native_decide

/-- The output's `P` calls the copy of `pick`. -/
example : pOutCond.getOps.map (·.name) = ["$__mono#pick#int"] := by native_decide

/-- **The output's `P` meets its contract**, over every base factory: it asserts what it has
    assumed. -/
private theorem pOut_contract (base : Lambda.Factory Core.CoreLParams) :
    Core.Logic.Hoare.Procedure.contractTriple pickOut
      (Core.MonomorphizeFunctions.declareCopies testParams) "P" base := by
  rw [Core.Logic.Hoare.Procedure.contractTriple]
  generalize hF : pickOut.factoryBeforeProcedure "P" base = F
  refine ⟨pOutProc, by native_decide,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide) ⟨by native_decide, ?_⟩⟩
  rw [pOut_body]
  have hpost : (pOutProc.spec.postconditions.toList).isEmpty = true := by native_decide
  refine Core.Logic.Hoare.block πo _ ?_
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by decide +kernel))
  let Mid : Env Core.Expression → Prop := fun ρ => ρ.factory.factory = F ∧
    Core.Expression.eval ρ.factory ρ.store pOutCond = some (HasBool.ttVal ρ.factory)
  refine Core.Logic.Hoare.consequence πo _ (Pre := fun ρ => ρ.factory.factory = F) (Post := Mid)
    ?_ (fun _ h => h.1.2.1) (fun _ _ l c hm _ => by simp [List.isEmpty_iff.mp hpost] at hm)
  refine Core.Logic.Hoare.seq πo _ (Mid := Mid)
    (Core.Logic.Hoare.assume πo _ _ _ _ _ _ fun ρ hpin ⟨w, hw⟩ =>
      ⟨hpin, (Core.Logic.denoteBasedInterp_holds_iff_of_factory hpin w).1 hw⟩)
    (Core.Logic.Hoare.assert_eval πo _ _ _ _ _ (fun _ h => h.1) (fun _ h => h.2)) (by covered)

/-! ## Back to the procedure with the polymorphic function -/

/-- **The original procedure meets its contract**, from the contract of the procedure the
    pipeline phase returns
    (`Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesContractTriple`). -/
theorem p_triple : Core.Logic.Hoare.Procedure.contractTriple pickTyped testParams "P" := by
  obtain ⟨c, σ', hrun⟩ := pick_run
  have hwt : Core.TypeSpec.ProgramWellTyped Core.initTyContext
      (Lambda.TEnv.default (IDMeta := Unit)).context.types pickTyped :=
    programWellTyped_of_typeCheck _ (cstToAST pickPgm) (by native_decide) (by native_decide)
  have hnc : Core.ProgramFact.noCalls.holds pickTyped := by
    show Core.Program.allStatements Core.Statements.noCalls pickTyped = true
    native_decide
  have hpp : Core.ProgramFact.noPolymorphicProcedures.holds pickTyped := by
    show Core.Program.noPolymorphicProcedures pickTyped = true
    native_decide
  have hpl : Core.ProgramFact.noPolymorphicLemmas.holds pickTyped := by
    show Core.Program.noPolymorphicLemmas pickTyped = true
    native_decide
  exact Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesContractTriple
    testParams _ _ _ _ _ "P" Core.CoreGenState.wf_emp Core.Specification.StateFactoryWF.core rfl
    (Lambda.KnownTypesExtends.refl _) ⟨hnc, hpp, hpl⟩ hwt ⟨c, hrun⟩ (pOut_contract _)

/-! ## A procedure with a control-flow graph body

The procedure `Q` of a second program has the body of `P` as a control-flow graph of one block.
The theorem covers it the same way. The soundness of the type checker on control-flow graphs
assumes that the checker's graph analyses are correct for the program
(`Core.Program.CFGAnalysesCorrect`), which `q_triple` takes as a hypothesis.
-/

/-- The program with a control-flow graph body. -/
private def cfgPgm : Program :=
#strata
program Core;

function pick<a>(b : bool, x : a, y : a) : a { if b then x else y }

procedure Q(n : int)
cfg entry {
  entry: {
    assume [h]: pick(true, n, 0) == n;
    assert [g]: pick(true, n, 0) == n;
    return;
  }
};
#end

/-- The program the type checker returns. -/
private def cfgTyped : Core.Program := typeCheckedAST cfgPgm

/-- The program the phase returns on `cfgTyped`. -/
private def cfgOut : Core.Program := phaseOut cfgTyped

/-- The run of the phase on `cfgTyped` succeeds, returning `cfgOut`. -/
private theorem cfg_run : ∃ c σ', phaseRun cfgTyped = (.ok (c, cfgOut), σ') :=
  phaseRun_ok cfgTyped (by native_decide)

/-- The procedure `Q` of the output. -/
private def qOutProc : Core.Procedure := (cfgOut.findProcByString? "Q").get!

/-- The control-flow graph of the output's `Q`. -/
private def qOutG : Core.DetCFG := match qOutProc.body with
  | .cfg g _ => g
  | _ => default

/-- The one block of the output's `Q`. -/
private def qBlk : Imperative.BasicBlock String Core.Command Core.Expression :=
  (qOutG.blocks.head?.map (·.2)).getD default

/-- The conditions and the metadata of the commands and the transfer of a block shaped like
    `Q`'s. -/
private def blkShape (b : Imperative.BasicBlock String Core.Command Core.Expression) :
    Core.Expression.Expr × Core.Expression.Expr × MetaData Core.Expression ×
      MetaData Core.Expression × MetaData Core.Expression :=
  match b.cmds, b.transfer with
  | [.cmd (.assume _ e m₀), .cmd (.assert _ e' m₁)], .finish md => (e, e', m₀, m₁, md)
  | _, _ => default

/-- The output's `Q` has a CFG body. -/
private theorem qOut_body : qOutProc.body = .cfg qOutG false := by native_decide

/-- The output's `Q` has the one block `qBlk`. -/
private theorem qOut_blocks : qOutG.blocks = [(qOutG.entry, qBlk)] := by native_decide

/-- The output's `Q` calls the copy of `pick`. -/
example : (blkShape qBlk).1.getOps.map (·.name) = ["$__mono#pick#int"] := by native_decide

/-- The block of the output's `Q` assumes a condition, then asserts it. -/
private theorem qBlk_cmds : qBlk.cmds =
    [.cmd (.assume "h" (blkShape qBlk).1 (blkShape qBlk).2.2.1),
      .cmd (.assert "g" (blkShape qBlk).2.1 (blkShape qBlk).2.2.2.1)] := by native_decide

/-- The block of the output's `Q` finishes. -/
private theorem qBlk_transfer : qBlk.transfer = .finish (blkShape qBlk).2.2.2.2 := by
  native_decide

/-- The asserted condition is the assumed one up to source locations. -/
private theorem qBlk_conds :
    Core.eraseLocs (blkShape qBlk).2.1 = Core.eraseLocs (blkShape qBlk).1 := by native_decide

/-- **The output's `Q` meets its contract**, over every base factory: its block asserts what it
    has assumed. -/
private theorem qOut_contract (base : Lambda.Factory Core.CoreLParams) :
    Core.Logic.Hoare.Procedure.contractTriple cfgOut
      (Core.MonomorphizeFunctions.declareCopies testParams) "Q" base := by
  rw [Core.Logic.Hoare.Procedure.contractTriple]
  generalize cfgOut.factoryBeforeProcedure "Q" base = F
  refine ⟨qOutProc, by native_decide,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide)
      ⟨by native_decide, ?_⟩⟩
  rw [qOut_body]
  have hpost : (qOutProc.spec.postconditions.toList).isEmpty = true := by native_decide
  intro ρE
  refine Core.Logic.Hoare.TripleUnstructured.of_blocks _ _
    (fun _ (ρ : Env Core.Expression) => ρ.factory.factory = F)
    (fun ρ h _ => h.1.1.2.1) fun l b hl => ?_
  rw [qOut_blocks] at hl
  have hb : b = qBlk := by
    simp only [List.lookup_cons, List.lookup_nil] at hl
    split at hl <;> simp_all
  subst hb
  rw [qBlk_cmds, qBlk_transfer]
  refine Imperative.Logic.Hoare.BlockTriple.cons
    (Mid := fun ρ : Env Core.Expression => ρ.factory.factory = F ∧
      Core.Expression.eval ρ.factory ρ.store (blkShape qBlk).1 =
        some (HasBool.ttVal ρ.factory))
    (Core.Logic.Hoare.CmdTriple.assume_eval _ _ _ _ (fun _ h => h)
      fun _ h he => ⟨h, he⟩) ?_
  refine Imperative.Logic.Hoare.BlockTriple.cons
    (Core.Logic.Hoare.CmdTriple.assert _ _ _ _ (fun _ h => h.1) fun ρ h => ?_) ?_
  · rw [← Core.Expression.eval_eraseLocs, qBlk_conds,
      Core.Expression.eval_eraseLocs]
    exact h.2
  exact Imperative.Logic.Hoare.BlockTriple.nil fun _ _ l c hm _ => by
    simp [List.isEmpty_iff.mp hpost] at hm

/-- **The original `Q` meets its contract**, from the contract of the output's `Q`, whose body is
    a control-flow graph
    (`Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesContractTriple`),
    when the checker's graph analyses are correct for the program. -/
theorem q_triple (hdom : (cstToAST cfgPgm).CFGAnalysesCorrect) :
    Core.Logic.Hoare.Procedure.contractTriple cfgTyped testParams "Q" := by
  obtain ⟨c, σ', hrun⟩ := cfg_run
  have hwt : Core.TypeSpec.ProgramWellTyped Core.initTyContext
      (Lambda.TEnv.default (IDMeta := Unit)).context.types cfgTyped := by
    have htc : (Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
        (cstToAST cfgPgm)).toBool = true := by native_decide
    unfold cfgTyped typeCheckedAST
    split
    · rename_i q hq
      exact (Core.typeCheck_sound_output _ _ q hq hdom).1
    · rename_i e he
      rw [he] at htc
      cases htc
  have hnc : Core.ProgramFact.noCalls.holds cfgTyped := by
    show Core.Program.allStatements Core.Statements.noCalls cfgTyped = true
    native_decide
  have hpp : Core.ProgramFact.noPolymorphicProcedures.holds cfgTyped := by
    show Core.Program.noPolymorphicProcedures cfgTyped = true
    native_decide
  have hpl : Core.ProgramFact.noPolymorphicLemmas.holds cfgTyped := by
    show Core.Program.noPolymorphicLemmas cfgTyped = true
    native_decide
  exact Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesContractTriple
    testParams _ _ _ _ _ "Q" Core.CoreGenState.wf_emp
    Core.Specification.StateFactoryWF.core rfl (Lambda.KnownTypesExtends.refl _)
    ⟨hnc, hpp, hpl⟩ hwt ⟨c, hrun⟩ (qOut_contract _)

end Strata.HoareAfterMonomorphizeFunctionsTest
