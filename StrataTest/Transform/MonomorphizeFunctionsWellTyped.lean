/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Transform.CoreSpecificationProps
import Strata.Transform.MonomorphizeFunctionsCorrect
import Strata.Languages.Core.Typing.Soundness.Core

/-! # `MonomorphizeFunctions` keeps a program with map operations well typed

The program reads and updates a map of integers to booleans in a function, an axiom and a
procedure, so the pass replaces each `select` and `update` by its copy at `int` and `bool`, which it
adds to the factory. It also declares a polymorphic function `pick` and uses it at `bool`, so the
pass drops `pick` and declares its copy at `bool` after it. The program the type checker returns is
well typed (`HoareUtils.programWellTyped_of_typeCheck`), and so is the program the pass returns
from it (`Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesWellTyped`), with
the functions of the context replaced by the factory the run leaves, which holds `Core.Factory`
and the new copies. The theorem's condition that `Core.Factory` is a well-formed factory of a
pipeline state is `Core.Specification.StateFactoryWF.core`; its conditions on the program are
checked by `native_decide`: the kernel does not reduce the type checker or the translation.

A second program uses `pick` in a procedure with a control-flow graph body, which the pass rewrites
too. Its output is well typed under the condition that the checker's graph analyses are correct for
the program (`Core.Program.CFGAnalysesCorrect`), which the soundness of the type checker on
control-flow graphs assumes.
-/

open Imperative
open StrataDDM (Program)

namespace Strata.MonomorphizeFunctionsWellTypedTest

open HoareUtils

/-- The program. -/
private def mapPgm : Program :=
#strata
program Core;

function get(m : Map int bool, k : int) : bool { m[k] }

function pick<a>(b : bool, x : a, y : a) : a { if b then x else y }

axiom [getZero]: forall m : Map int bool :: get(m, 0) == m[0];

procedure P(m : Map int bool, out r : Map int bool)
spec {
  ensures r[1] == true;
}
{
  r := m[1 := pick(true, true, m[2])];
};
#end

/-- The program the type checker returns. -/
private def mapTyped : Core.Program := typeCheckedAST mapPgm

/-- A run of the pipeline phase on the typed program. -/
private def mapRun := (Core.monomorphizeFunctionsPipelinePhase.transform mapTyped).run
  { Core.Transform.CoreTransformState.emp with factory := Core.Factory }

/-- The program the run returns. -/
private def mapOut : Core.Program := match mapRun.1 with
  | .ok r => r.2
  | .error _ => default

/-- The run of the phase succeeds, returning `mapOut`. -/
private theorem map_run : ∃ c σ', mapRun = (.ok (c, mapOut), σ') := by
  have h : (match mapRun.1 with | .ok _ => true | .error _ => false) = true := by
    native_decide
  unfold mapOut
  revert h
  generalize mapRun = r
  obtain ⟨_ | ⟨c, q⟩, σ'⟩ := r
  · intro h; cases h
  · intro _; exact ⟨c, σ', rfl⟩

/-- The pass replaces the polymorphic `pick` by its copy at `bool` and keeps `get`. -/
example : (mapOut.decls.flatMap Core.Decl.funcs).map (·.name.name) =
    ["get", "$__mono#pick#bool"] := by native_decide

/-- **The output of the phase is well typed**, in the scopes the type checker uses and its
    context with the functions replaced by a factory holding `Core.Factory`. -/
theorem mapOut_wellTyped : ∃ F, Core.TypeSpec.ProgramWellTyped
    { Core.initTyContext with functions := F }
    (Lambda.TEnv.default (IDMeta := Unit)).context.types mapOut ∧
    ∀ (nm : String) (f : Lambda.LFunc Core.CoreLParams), Core.Factory[nm]? = some f →
      F[nm]? = some f := by
  obtain ⟨c, σ', hrun⟩ := map_run
  have hwt : Core.TypeSpec.ProgramWellTyped Core.initTyContext
      (Lambda.TEnv.default (IDMeta := Unit)).context.types mapTyped :=
    programWellTyped_of_typeCheck _ (cstToAST mapPgm) (by native_decide) (by native_decide)
  have hnc : Core.ProgramFact.noCalls.holds mapTyped := by
    show Core.Program.allStatements Core.Statements.noCalls mapTyped = true
    native_decide
  have hpp : Core.ProgramFact.noPolymorphicProcedures.holds mapTyped := by
    show Core.Program.noPolymorphicProcedures mapTyped = true
    native_decide
  have hpl : Core.ProgramFact.noPolymorphicLemmas.holds mapTyped := by
    show Core.Program.noPolymorphicLemmas mapTyped = true
    native_decide
  obtain ⟨h, -, hF⟩ :=
    Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesWellTyped
      _ _ _ _ _ Core.CoreGenState.wf_emp Core.Specification.StateFactoryWF.core rfl
      (Lambda.KnownTypesExtends.refl _) ⟨hnc, hpp, hpl⟩
      hwt ⟨c, hrun⟩
  exact ⟨_, h, hF.holdsCore⟩

/-! ## A procedure with a control-flow graph body -/

/-- The program. -/
private def cfgPgm : Program :=
#strata
program Core;

function pick<a>(b : bool, x : a, y : a) : a { if b then x else y }

procedure Q(m : Map int bool, out b : bool)
cfg entry {
  entry: {
    b := pick(false, m[3], true);
    return;
  }
};
#end

/-- The program the type checker returns. -/
private def cfgTyped : Core.Program := typeCheckedAST cfgPgm

/-- A run of the pipeline phase on the typed program. -/
private def cfgRun := (Core.monomorphizeFunctionsPipelinePhase.transform cfgTyped).run
  { Core.Transform.CoreTransformState.emp with factory := Core.Factory }

/-- The program the run returns. -/
private def cfgOut : Core.Program := match cfgRun.1 with
  | .ok r => r.2
  | .error _ => default

/-- The run of the phase succeeds, returning `cfgOut`. -/
private theorem cfg_run : ∃ c σ', cfgRun = (.ok (c, cfgOut), σ') := by
  have h : (match cfgRun.1 with | .ok _ => true | .error _ => false) = true := by
    native_decide
  unfold cfgOut
  revert h
  generalize cfgRun = r
  obtain ⟨_ | ⟨c, q⟩, σ'⟩ := r
  · intro h; cases h
  · intro _; exact ⟨c, σ', rfl⟩

/-- The pass replaces `pick` by its copy at `bool`, in the control-flow graph body too. -/
example : (cfgOut.decls.flatMap Core.Decl.funcs).map (·.name.name) = ["$__mono#pick#bool"] ∧
    (cfgOut.decls.flatMap fun d => match d with
      | .proc q _ => match q.body with
        | .cfg g _ => g.blocks.flatMap fun (_, b) => b.cmds.flatMap fun c =>
            (Core.Statement.collectExprs (.cmd c)).flatMap fun e => e.getOps.map (·.name)
        | _ => []
      | _ => []).contains "$__mono#pick#bool" := by native_decide

/-- **The output of the phase is well typed**, when the checker's graph analyses are correct for
    the program. -/
theorem cfgOut_wellTyped (hdom : (cstToAST cfgPgm).CFGAnalysesCorrect) :
    ∃ F, Core.TypeSpec.ProgramWellTyped { Core.initTyContext with functions := F }
      (Lambda.TEnv.default (IDMeta := Unit)).context.types cfgOut ∧
    ∀ (nm : String) (f : Lambda.LFunc Core.CoreLParams), Core.Factory[nm]? = some f →
      F[nm]? = some f := by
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
  obtain ⟨h, -, hF⟩ :=
    Core.MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesWellTyped
      _ _ _ _ _ Core.CoreGenState.wf_emp Core.Specification.StateFactoryWF.core rfl
      (Lambda.KnownTypesExtends.refl _) ⟨hnc, hpp, hpl⟩
      hwt ⟨c, hrun⟩
  exact ⟨_, h, hF.holdsCore⟩

end Strata.MonomorphizeFunctionsWellTypedTest
