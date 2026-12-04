/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Soundness
public import Strata.Languages.Core.Typing.Preservation.ProgressForever
import all Strata.Util.HMaps
import all Strata.DL.Lambda.LExprTypeEnv

/-! ## Progress for type-checked programs

`Core.typeCheck_progress`: every run of every procedure of a program `Core.typeCheck` accepts, at
ground type arguments, from a store that conforms to the scopes its body is typed in and binds no
other variable, reaches only configurations that are finished, step, or run next a call whose
callee runs on without finishing. This holds for structured and control-flow graph bodies alike,
against a procedure table that contains the checked program's procedures. It assumes, as the
output typing theorems do, that the checker's graph analyses are correct for the input's
control-flow graph bodies (`Program.CFGAnalysesCorrect`).
-/

namespace Core

open Lambda Imperative TypeSpec

public section

/-- Progress for a type-checked program: every configuration a run of a procedure of the
    checked program reaches is finished, steps, or runs a call whose callee runs on without
    finishing, for structured and control-flow graph bodies. It assumes that the checker's graph
    analyses are correct for the input's control-flow graph bodies, and that `π` contains the
    checked program's procedures; the run starts at ground type arguments from a store that
    conforms to the body scopes and binds nothing else. -/
theorem typeCheck_progress {options : VerifyOptions} {program program' : Program}
    (h : Core.typeCheck options program = .ok program') (hana : program.CFGAnalysesCorrect)
    {proc : Procedure} {md : MetaData Expression} (hmem : Decl.proc proc md ∈ program'.decls)
    {π : String → Option Procedure}
    (hπ : ∀ (n : String) p, Program.Procedure.find? program' n = some p → π n = some p)
    {tys : List Expression.Ty} (htys : ∀ ty ∈ tys, LTy.GroundMono ty) {inst : Procedure}
    (hinst : proc.instantiateTypes tys = some inst) {ρ : Imperative.Env Expression}
    (hρ : StoreHasTyping ρ.factory ρ.store
      (procBodyScopes Lambda.TEnv.default.context.types inst).find?)
    (hfresh : StoreFresh ρ.store (procBodyScopes Lambda.TEnv.default.context.types inst).find?) :
    (∀ ss opq, inst.body = .structured ss opq → ∀ evs cfg,
      CoreStepStarE π (.stmt (Stmt.block "" ss #[]) ρ) evs cfg →
        (∃ ρ', cfg = .terminal ρ') ∨
          (∃ evs' cfg', CoreStepE π cfg evs' cfg') ∨
          CallRunsForever π cfg) ∧
    (∀ g opq, inst.body = .cfg g opq → ∀ evs c,
      StepCFGStarE Expression (EvalCommandE π)
        (.atBlock g g.entry ρ) evs c →
        (∃ ρ', c = .terminal ρ') ∨
          (∃ evs' c', StepCFGE Expression (EvalCommandE π)
            c evs' c') ∨
          CFGCallRunsForever π c) := by
  obtain ⟨hP, -⟩ := typeCheck_sound_output options program program' h hana
  exact ⟨fun _ _ hI => reachable_configs_progress_forever hP (fun _ => rfl) hmem hπ htys hinst hI
      hρ hfresh,
    fun _ _ hI => cfg_reachable_configs_progress_forever hP (fun _ => rfl) hmem hπ htys hinst hI
      hρ hfresh⟩

end -- public section

end Core
